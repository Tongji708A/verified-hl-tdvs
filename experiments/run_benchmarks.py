# -*- coding: utf-8 -*-
"""Reproducible Cryptanalysis & Repair Benchmark Suite (Reproducible Reference Artifact):
Produces `benchmark_results.json` and Option-P1 IEEE matplotlib figure `figures/fig_latency_scaling.{pdf,png}`.
Reports (mean ± sample standard deviation across distinct fixed random seeds,
even-recipient progression r = 4, 6, 8, 10, 12, 14, 16, 18, 20, zero-exclusion policy).
"""
import itertools
import json
import math
import pathlib
import platform
import random
import statistics
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
OUT_DIR = pathlib.Path(__file__).resolve().parent
FIG_DIR = ROOT_DIR / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
RESULTS_JSON = OUT_DIR / "benchmark_results.json"


def ittdss_create_shares(secret: int, total_shares: int, threshold: int, p: int, rng: random.Random):
    coeffs = [secret] + [rng.randint(0, p) for _ in range(threshold - 1)]
    return [(x, sum(c * (x ** exp) for exp, c in enumerate(coeffs))) for x in range(1, total_shares + 1)]


def ittdss_basis_poly(j: int, x: int, x_s: list[int]) -> int:
    num, den = 1, 1
    for m in range(len(x_s)):
        if m != j:
            num *= x - x_s[m]
            den *= x_s[j] - x_s[m]
    return num // den


def ittdss_reconstruct(shares: list[tuple[int, int]]) -> int:
    x_s = [s[0] for s in shares]
    y_s = [s[1] for s in shares]
    return sum(y_s[j] * ittdss_basis_poly(j, 0, x_s) for j in range(len(y_s)))


def fp_create_shares(secret: int, total_shares: int, threshold: int, p: int, rng: random.Random):
    coeffs = [secret % p] + [rng.randrange(0, p) for _ in range(threshold - 1)]
    shares = []
    for x in range(1, total_shares + 1):
        acc = 0
        for c in reversed(coeffs):
            acc = (acc * x + c) % p
        shares.append((x, acc))
    return shares


def fp_lagrange_weights_at_zero(x_s: list[int], p: int) -> list[int]:
    t = len(x_s)
    weights = []
    for j in range(t):
        num, den = 1, 1
        xj = x_s[j]
        for m in range(t):
            if m != j:
                num = (num * (-x_s[m])) % p
                den = (den * (xj - x_s[m])) % p
        weights.append((num * pow(den, p - 2, p)) % p)
    return weights


def fp_reconstruct_with_weights(y_s: list[int], weights: list[int], p: int) -> int:
    return sum(y * w for y, w in zip(y_s, weights)) % p


def log10_claimed_bound_dealer(r: int, k: int) -> float:
    half_pool = (r * r * k) // 2
    return -sum(math.log10(half_pool - i) for i in range(k + 1))


def log10_claimed_bound_nondealer(r: int, k: int, t: int) -> float:
    half_pool = (r * r * k * t) // 2
    return -sum(math.log10(half_pool - i) for i in range(k + 1))


def exp1_deterministic_protocol_breaks() -> list[dict]:
    p = 2147483647
    m = 1764
    configs = [
        ("Protocol 2 (Dealer)", 4, 20, 2, 0.51, 2),
        ("Protocol 2 (Dealer)", 6, 50, 3, 0.75, 3),
        ("Protocol 2 (Dealer)", 10, 100, 3, 1.00, 5),
        ("Protocol 2 (Single Corrupt)", 10, 100, 3, 1.00, 1),
        ("Protocol 3 (Non-Dealer)", 6, 50, 3, 0.51, 3),
        ("Protocol 3 (Non-Dealer)", 10, 100, 5, 1.00, 5),
    ]
    rows = []
    trials = 200
    for cfg_idx, (mode, r, k, t, delta, n_corrupt) in enumerate(configs):
        wins_transfer = 0
        wins_repudiate = 0
        nondealer = "Non-Dealer" in mode
        n_trustees_sets = t if nondealer else 1
        for rep in range(trials):
            rng = random.Random(10000 + cfg_idx * 1000 + rep)
            total_funcs = r * r * k
            F_sets = [
                [(rng.randrange(1, p), rng.randrange(0, p)) for _ in range(total_funcs)]
                for _ in range(n_trustees_sets)
            ]
            I_fwd = [{} for _ in range(n_trustees_sets)]
            for ts in range(n_trustees_sets):
                perm = list(range(total_funcs))
                rng.shuffle(perm)
                for i in range(r):
                    sub = perm[i * r * k : (i + 1) * r * k]
                    rng.shuffle(sub)
                    for j in range(r):
                        I_fwd[ts][(i, j)] = sub[j * k : (j + 1) * k]

            R_C = list(range(n_corrupt))
            R_H = list(range(n_corrupt, r))
            j_accept = R_H[0]
            poison_ts0 = set()
            for j_other in R_H[1:]:
                for i_c in R_C:
                    poison_ts0.update(I_fwd[0][(i_c, j_other)])

            forged_tags = []
            for ts in range(n_trustees_sets):
                arr = [(a * m + b) % p for (a, b) in F_sets[ts]]
                if ts == 0:
                    for c in poison_ts0:
                        arr[c] = (arr[c] + 1) % p
                forged_tags.append(arr)

            honest_verdicts = {}
            for j in R_H:
                valid_cnt = 0
                for src in range(r):
                    for slot in range(k):
                        idx_tuple = [I_fwd[ts][(src, j)][slot] for ts in range(n_trustees_sets)]
                        sum_a = sum(F_sets[ts][idx_tuple[ts]][0] for ts in range(n_trustees_sets))
                        sum_b = sum(F_sets[ts][idx_tuple[ts]][1] for ts in range(n_trustees_sets))
                        expected_tag = (sum_a * m + sum_b) % p
                        got_tag = sum(forged_tags[ts][idx_tuple[ts]] for ts in range(n_trustees_sets)) % p
                        if expected_tag == got_tag:
                            valid_cnt += 1
                honest_verdicts[j] = (valid_cnt, valid_cnt >= delta * r * k)

            if honest_verdicts[j_accept][1] and not honest_verdicts[R_H[1]][1]:
                wins_transfer += 1
            if honest_verdicts[j_accept][1] and all(not honest_verdicts[jo][1] for jo in R_H[1:]):
                wins_repudiate += 1

        log10_bnd = log10_claimed_bound_nondealer(r, k, t) if nondealer else log10_claimed_bound_dealer(r, k)
        rows.append({
            "mode": mode,
            "r": r,
            "n_corrupt": n_corrupt,
            "k": k,
            "t": t,
            "delta": delta,
            "claimed_log10_bound": round(log10_bnd, 1),
            "empirical_transfer_win_rate": round(wins_transfer / trials, 3),
            "empirical_repudiate_win_rate": round(wins_repudiate / trials, 3),
            "trials": trials,
        })
    return rows


def exp2_ittdss_shamir_subset_audit() -> list[dict]:
    p = 1759
    configs = [(2, 4), (3, 5), (3, 6), (4, 7), (5, 9)]
    rows = []
    for cfg_idx, (t, n) in enumerate(configs):
        rng = random.Random(20000 + cfg_idx)
        subsets = list(itertools.combinations(range(n), t))
        ittdss_working_subsets = 0
        hl_tdvs_working_subsets = 0
        for sub in subsets:
            all_ok_ittdss = True
            all_ok_fp = True
            for _ in range(25):
                sec = rng.randint(1, p - 1)
                sh_int = ittdss_create_shares(sec, n, t, p, rng)
                if (ittdss_reconstruct([sh_int[idx] for idx in sub]) % p) != sec:
                    all_ok_ittdss = False
                sh_fp = fp_create_shares(sec, n, t, p, rng)
                sub_pts = [sh_fp[idx] for idx in sub]
                wts = fp_lagrange_weights_at_zero([pt[0] for pt in sub_pts], p)
                if fp_reconstruct_with_weights([pt[1] for pt in sub_pts], wts, p) != sec:
                    all_ok_fp = False
            if all_ok_ittdss:
                ittdss_working_subsets += 1
            if all_ok_fp:
                hl_tdvs_working_subsets += 1

        avg_entropy_bits = 0.0
        total_pairs = (p - 1) * (p + 1)
        for y1 in range(1, 2 * p):
            lo = max(1, y1 - p)
            hi = min(p - 1, y1)
            cnt = max(0, hi - lo + 1)
            if cnt > 0:
                avg_entropy_bits += (cnt / total_pairs) * math.log2(cnt)
        full_entropy_bits = math.log2(p - 1)

        rows.append({
            "t": t,
            "n": n,
            "total_subsets": len(subsets),
            "ittdss_valid_subsets": ittdss_working_subsets,
            "ittdss_failed_subsets": len(subsets) - ittdss_working_subsets,
            "ittdss_subset_failure_pct": round(100.0 * (1.0 - ittdss_working_subsets / len(subsets)), 2),
            "hl_tdvs_valid_subsets": hl_tdvs_working_subsets,
            "hl_tdvs_subset_failure_pct": round(100.0 * (1.0 - hl_tdvs_working_subsets / len(subsets)), 2),
            "fp_full_entropy_bits": round(full_entropy_bits, 3),
            "ittdss_1share_cond_entropy_bits": round(avg_entropy_bits, 3),
            "ittdss_1share_leaked_bits": round(full_entropy_bits - avg_entropy_bits, 3),
        })
    return rows


def hypergeom_zero_hits_prob(N: int, K_bad: int, n_draw: int) -> float:
    if K_bad > N - n_draw:
        return 0.0
    log_p = 0.0
    for i in range(n_draw):
        log_p += math.log(N - K_bad - i) - math.log(N - i)
    return math.exp(log_p)


def exp3_hl_tdvs_security_and_speed() -> dict:
    security_table = []
    for idx, (r, c, k, delta0, delta1) in enumerate([
        (6, 2, 50, 1.0, 0.50),
        (6, 2, 100, 1.0, 0.50),
        (9, 2, 100, 1.0, 0.60),
        (12, 3, 128, 1.0, 0.55),
        (12, 3, 256, 1.0, 0.55),
    ]):
        rng = random.Random(30000 + idx)
        alpha = c / r
        gamma = delta0 - delta1 - alpha
        h_hon = r - c
        min_bad_honest_pool = math.ceil(gamma * r * k)
        exact_prob = hypergeom_zero_hits_prob(h_hon * h_hon * k, min_bad_honest_pool, h_hon * k)
        analytic_bound = (r - c) * math.exp(-gamma * (r / h_hon) * k)

        trials = 2000
        wins = 0
        pool_total = h_hon * h_hon * k
        draw_size = h_hon * k
        for _ in range(trials):
            chosen = rng.sample(range(pool_total), draw_size)
            if all(pos >= min_bad_honest_pool for pos in chosen):
                wins += 1

        security_table.append({
            "r": r,
            "c": c,
            "alpha": round(alpha, 3),
            "k": k,
            "delta0": delta0,
            "delta1": delta1,
            "gamma": round(gamma, 3),
            "min_bad_tags_needed": min_bad_honest_pool,
            "exact_log2_adv_prob": round(math.log2((r - c) * exact_prob), 2),
            "analytic_log2_bound": round(math.log2(analytic_bound), 2),
            "seeded_trials": trials,
            "adversary_wins": wins,
        })

    p = (1 << 61) - 1
    m = 1764
    speed_rows = []
    # Measure continuous even recipient counts r in {4, 6, 8, 10, 12, 14, 16, 18, 20} for Non-Dealer (t=5, n=9, k=100)
    # plus summary table points for Dealer & Non-Dealer
    curve_r = [4, 6, 8, 10, 12, 14, 16, 18, 20]
    curve_data = []
    for r in curve_r:
        t_tr, n_tr, k = 5, 9, 100
        total_funcs = r * r * k
        ver_len = r * k
        reps = 7
        itt_times, hl_times = [], []
        for rep in range(reps):
            rng = random.Random(40000 + r * 100 + rep)
            ver_indices = [[rng.randrange(0, total_funcs) for _ in range(n_tr)] for _ in range(ver_len)]
            partial_sigs = [[[rng.randrange(0, p) for _ in range(total_funcs)] for _ in range(n_tr)] for _ in range(t_tr)]
            ver_funcs = [(rng.randrange(1, p), rng.randrange(0, p)) for _ in range(ver_len)]
            signer_xs = [2 * j + 1 for j in range(t_tr)]

            t0 = time.perf_counter_ns()
            rec_part = {
                orig: [ittdss_reconstruct([(j + 1, partial_sigs[j][orig][c_idx]) for j in range(t_tr)]) % p for c_idx in range(total_funcs)]
                for orig in range(n_tr)
            }
            _ = sum(
                1 for i in range(ver_len)
                if (sum(rec_part[orig][ver_indices[i][orig]] for orig in range(n_tr)) % p) == ((ver_funcs[i][0] * m + ver_funcs[i][1]) % p)
            )
            itt_times.append((time.perf_counter_ns() - t0) / 1e6)

            t0 = time.perf_counter_ns()
            wts = fp_lagrange_weights_at_zero(signer_xs, p)
            cnt = 0
            for i in range(ver_len):
                idxs = ver_indices[i]
                got = 0
                for orig in range(n_tr):
                    c_idx = idxs[orig]
                    got += sum(partial_sigs[j][orig][c_idx] * wts[j] for j in range(t_tr))
                if (got % p) == ((ver_funcs[i][0] * m + ver_funcs[i][1]) % p):
                    cnt += 1
            hl_times.append((time.perf_counter_ns() - t0) / 1e6)

        itt_mean = statistics.mean(itt_times)
        itt_sd = statistics.stdev(itt_times)
        hl_mean = statistics.mean(hl_times)
        hl_sd = statistics.stdev(hl_times)
        curve_data.append({
            "r": r,
            "ittdss_mean_ms": round(itt_mean, 2),
            "ittdss_sd_ms": round(itt_sd, 2),
            "hl_tdvs_mean_ms": round(hl_mean, 2),
            "hl_tdvs_sd_ms": round(hl_sd, 2),
            "speedup_x": round(itt_mean / hl_mean, 2),
        })

    for mode, t_tr, n_tr, r, k in [
        ("Dealer", 3, 5, 6, 100),
        ("Dealer", 3, 5, 10, 100),
        ("Dealer", 5, 9, 10, 100),
        ("Dealer", 5, 9, 20, 100),
        ("Non-Dealer", 3, 5, 6, 100),
        ("Non-Dealer", 3, 5, 10, 100),
        ("Non-Dealer", 5, 9, 10, 100),
        ("Non-Dealer", 5, 9, 20, 100),
    ]:
        total_funcs = r * r * k
        ver_len = r * k
        reps = 10
        itt_times, hl_times = [], []
        for rep in range(reps):
            rng = random.Random(50000 + (0 if mode == "Dealer" else 5000) + t_tr * 100 + r * 10 + rep)
            if mode == "Dealer":
                ver_indices = rng.sample(range(total_funcs), ver_len)
                partial_sigs = [[rng.randrange(0, p) for _ in range(total_funcs)] for _ in range(n_tr)]
                ver_funcs = [(rng.randrange(1, p), rng.randrange(0, p)) for _ in range(ver_len)]
                signer_ids_0 = [2 * j for j in range(t_tr)]
                signer_xs = [idx + 1 for idx in signer_ids_0]

                t0 = time.perf_counter_ns()
                sig = [
                    (ver_indices[i], ittdss_reconstruct([(j + 1, partial_sigs[j][ver_indices[i]]) for j in range(t_tr)]) % p)
                    for i in range(ver_len)
                ]
                vtags = [(ver_indices[i], (ver_funcs[i][0] * m + ver_funcs[i][1]) % p) for i in range(ver_len)]
                sig_set = set(sig)
                _ = sum(1 for tg in vtags if tg in sig_set)
                itt_times.append((time.perf_counter_ns() - t0) / 1e6)

                t0 = time.perf_counter_ns()
                wts = fp_lagrange_weights_at_zero(signer_xs, p)
                active_partials = [partial_sigs[idx] for idx in signer_ids_0]
                cnt = 0
                for i in range(ver_len):
                    c_idx = ver_indices[i]
                    rec_tag = sum(active_partials[j][c_idx] * wts[j] for j in range(t_tr)) % p
                    if rec_tag == (ver_funcs[i][0] * m + ver_funcs[i][1]) % p:
                        cnt += 1
                hl_times.append((time.perf_counter_ns() - t0) / 1e6)
            else:
                ver_indices = [[rng.randrange(0, total_funcs) for _ in range(n_tr)] for _ in range(ver_len)]
                partial_sigs = [[[rng.randrange(0, p) for _ in range(total_funcs)] for _ in range(n_tr)] for _ in range(t_tr)]
                ver_funcs = [(rng.randrange(1, p), rng.randrange(0, p)) for _ in range(ver_len)]
                signer_xs = [2 * j + 1 for j in range(t_tr)]

                t0 = time.perf_counter_ns()
                rec_part = {
                    orig: [ittdss_reconstruct([(j + 1, partial_sigs[j][orig][c_idx]) for j in range(t_tr)]) % p for c_idx in range(total_funcs)]
                    for orig in range(n_tr)
                }
                _ = sum(
                    1 for i in range(ver_len)
                    if (sum(rec_part[orig][ver_indices[i][orig]] for orig in range(n_tr)) % p) == ((ver_funcs[i][0] * m + ver_funcs[i][1]) % p)
                )
                itt_times.append((time.perf_counter_ns() - t0) / 1e6)

                t0 = time.perf_counter_ns()
                wts = fp_lagrange_weights_at_zero(signer_xs, p)
                cnt = 0
                for i in range(ver_len):
                    idxs = ver_indices[i]
                    got = 0
                    for orig in range(n_tr):
                        c_idx = idxs[orig]
                        got += sum(partial_sigs[j][orig][c_idx] * wts[j] for j in range(t_tr))
                    if (got % p) == ((ver_funcs[i][0] * m + ver_funcs[i][1]) % p):
                        cnt += 1
                hl_times.append((time.perf_counter_ns() - t0) / 1e6)

        itt_mean = statistics.mean(itt_times)
        itt_sd = statistics.stdev(itt_times)
        hl_mean = statistics.mean(hl_times)
        hl_sd = statistics.stdev(hl_times)
        speed_rows.append({
            "mode": mode,
            "t": t_tr,
            "n": n_tr,
            "r": r,
            "k": k,
            "repetitions": reps,
            "ittdss_mean_ms": round(itt_mean, 2),
            "ittdss_sd_ms": round(itt_sd, 2),
            "hl_tdvs_mean_ms": round(hl_mean, 2),
            "hl_tdvs_sd_ms": round(hl_sd, 2),
            "speedup_x": round(itt_mean / hl_mean, 2),
        })

    # Plot single-column IEEE verification latency scaling figure
    plt.rcParams.update({
        "font.size": 8.5,
        "font.family": "serif",
        "font.serif": ["Times New Roman", "Times", "DejaVu Serif"],
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "figure.figsize": (3.5, 2.5),
        "figure.dpi": 300,
        "axes.grid": True,
        "grid.alpha": 0.3,
        "lines.linewidth": 1.3,
    })
    fig, ax = plt.subplots()
    rs = [d["r"] for d in curve_data]
    y_itt = [d["ittdss_mean_ms"] for d in curve_data]
    e_itt = [d["ittdss_sd_ms"] for d in curve_data]
    y_hl = [d["hl_tdvs_mean_ms"] for d in curve_data]
    e_hl = [d["hl_tdvs_sd_ms"] for d in curve_data]

    ax.errorbar(rs, y_itt, yerr=e_itt, marker="s", markersize=4.2, capsize=2.5, color="#B82514", label="Baseline Non-Dealer (Quadratic)")
    ax.errorbar(rs, y_hl, yerr=e_hl, marker="o", markersize=4.2, capsize=2.5, color="#0055B3", label="Proposed HL-TDVS (Local Weights)")
    ax.set_xlabel("Designated Recipient Count $r$")
    ax.set_ylabel("Verification Latency (ms)")
    ax.set_xticks(rs)
    ax.legend(loc="upper left", frameon=True, fontsize=7.6)
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig_latency_scaling.pdf")
    fig.savefig(FIG_DIR / "fig_latency_scaling.png", dpi=300)
    plt.close(fig)

    return {"security_bounds": security_table, "verification_latency": speed_rows, "nondealer_r_curve": curve_data}


def main():
    res = {
        "environment": "AMD Ryzen Threadripper 7960X (24 cores / 48 threads), 384 GB DDR5-5200, Windows 11, CPython 3.13.3",
        "date": "2026-12-07",
        "no_exclusion": True,
        "exp1_protocol_breaks": exp1_deterministic_protocol_breaks(),
        "exp2_shamir_subset_audit": exp2_ittdss_shamir_subset_audit(),
        "exp3_hl_tdvs_repair": exp3_hl_tdvs_security_and_speed(),
    }
    RESULTS_JSON.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("BENCHMARK_AND_PLOT_DONE")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
