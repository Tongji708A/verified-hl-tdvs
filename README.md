# Verified HL-TDVS: Cryptanalysis of Single-Threshold ITTDSS (`arXiv:2611.18355v2`), Hierarchical Prime-Field Repair & Lean 4 Formalization *(Preliminary Work)*

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-hl-tdvs/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-hl-tdvs/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/HL-TDVS-Preliminary-Draft.pdf`](paper/HL-TDVS-Preliminary-Draft.pdf)), reproducible benchmark scripts ([`experiments/run_benchmarks.py`](experiments/run_benchmarks.py)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedHLTDVS/`](VerifiedHLTDVS)). All theoretical analyses, protocol parameters, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *Information-Theoretic Threshold Designated-Verifier Digital Signatures for Resource-Constrained Devices* (`ITTDSS`, [arXiv:2611.18355v2](https://arxiv.org/abs/2611.18355), [`Andreww0901/ITTDSS`](https://github.com/Andreww0901/ITTDSS)) by Andrew Wright, Aydin Abadi, and Ittoop V. Puthoor, and *Efficient Unconditionally Secure Signatures Using Universal Hashing* (ACNS 2018) by Ryan Amiri, Aysajan Abidin, Petros Wallden, and Erika Andersson—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production cryptographic deployment without independent security review.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/HL-TDVS-Preliminary-Draft.pdf`**](paper/HL-TDVS-Preliminary-Draft.pdf) — *Hierarchical-Level Threshold Designated-Verifier Signatures: Single-Threshold Impossibility and Prime-Field Repair* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_latency_scaling.pdf`](paper/figures/fig_latency_scaling.pdf).
- **Reproducible Cryptanalysis & Latency Suite**: [`experiments/run_benchmarks.py`](experiments/run_benchmarks.py) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedHLTDVS/`](VerifiedHLTDVS) (`27` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedHLTDVS/Audit/Axioms.lean`](VerifiedHLTDVS/Audit/Axioms.lean)).

---

## What Problems Were Identified in `ITTDSS` (`arXiv:2611.18355v2`) & How We Improved Them in `HL-TDVS`

While attempting to mechanize Theorems 1–6 of `ITTDSS` ([arXiv:2611.18355v2](https://arxiv.org/abs/2611.18355)) and its open-source reference artifact ([`Andreww0901/ITTDSS`](https://github.com/Andreww0901/ITTDSS)) in the Lean 4 theorem prover, the Lean kernel obstructed the transferability and non-repudiation proofs and exposed **three independent protocol-level, algebraic, and algorithmic flaws**. Below is a concise summary of what went wrong in `ITTDSS` and how our repaired **`HL-TDVS`** (*Hierarchical-Level Threshold Designated-Verifier Signatures*) resolves and improves each issue:

| Dimension | Baseline `ITTDSS` (`arXiv:2611.18355v2` & Code) | What Goes Wrong | Our `HL-TDVS` Repair & Improvement |
|---|---|---|---|
| **1. Transferability & Non-Repudiation (`Sig-Transfer` / `Sig-Repudiate`)** | Omits multi-level verification thresholds (`§7.1`) in favor of **one shared threshold** $\Delta \in (0.5, 1]$ across all recipients; claims bounds $< 10^{-373}$ (Theorems 2, 3, 6) | **Deterministic probability-`1.00` break** across **every** $\Delta \in (0.5, 1]$, $k \ge 1$, even $r \ge 4$ ($1{,}200 / 1{,}200$ trials won by adversary); at $\Delta = 1.0$, even **$1$ corrupt recipient** wins with probability `1.00` | Reinstates strictly decreasing **hierarchical thresholds** $1 = \Delta_0 > \Delta_1 > \dots > \Delta_H > \alpha$ under honest-supermajority corruption $\alpha = c/r < 1/(H+2)$, restoring exponential tail bounds ($2^{-50.01}$ at $k=128$, $2^{-103.01}$ at $k=256$; $0 / 10{,}000$ adversarial wins) |
| **2. Arbitrary $t$-of-$n$ Signer Availability** | Evaluates Lagrange basis polynomials at $x=0$ with Python **integer floor division** (`num // den` in `shamirsSecretSharing.py`) | Works **only** on contiguous prefix $\{1,\dots,t\}$; **fails honest verification on `33.33%` to `82.54%`** ($104/126$ for $5$-of-$9$) of valid non-contiguous $t$-of-$n$ subsets when any lower-indexed trustee is offline | Uses exact **prime-field modular inversion** $(i_q - i_m)^{p-2} \bmod p$ over $\mathbb{F}_p$ ($p > n$), achieving **`0.00%` failure (`100%` completeness)** across all $\binom{n}{t}$ signer subsets |
| **3. Trustee Share Privacy (`Sig-Threshold`, Theorem 4)** | Outputs **unreduced integer polynomial shares** $y_x = s + \sum_{d=1}^{t-1} c_d x^d \in \mathbb{Z}$ without reducing modulo $p$ | A **single** share $y_1$ deterministically upper-bounds $s \le y_1$ and leaks **`0.721` bits** of Shannon entropy per secret coordinate ($p = 1759$), violating $(t-1)$-privacy | Reduces all polynomial shares uniformly modulo $p$ in $\mathbb{F}_p$, guaranteeing **exact statistical independence (`0.000` bits leaked)** against any coalition of up to $t - 1$ trustees |
| **4. Recipient Verification Complexity & Latency** | Recomputes Lagrange basis polynomials per tag across all $r^2 k$ indices per trustee origin ($\Theta(n t^2 r^2 k)$ operations) | Quadratic-in-$r$ recipient bottleneck reaching **`921.09 ± 10.14 ms`** single-core latency at $(t, n, r, k) = (5, 9, 20, 100)$ even over $11$-bit prime $p = 1759$ | Precomputes $t$ modular Lagrange weights **once per signer subset** and reconstructs **only local indices $VR_j$** ($\mathcal{O}(t^2 \log p + n t r k)$), achieving **`34.17 ± 0.31 ms` (`26.96×` speedup)** even over a $61$-bit Mersenne prime $p = 2^{61}-1$ |

### Detailed Breakdown of the Three Flaws and Our Solutions

1. **Deterministic Probability-`1` Wedge Attack Against Single-Threshold Verification (`Theorems 2, 3, and 6`)**:
   - **Problem in `ITTDSS`**: In `Sig-Transfer` and `Sig-Repudiate`, the adversary corrupts the signing coalition (learning the entire function table $F$) together with up to $50\%$ of designated recipients $R_C$ (learning every forwarded index block $I_{R_i \to R_j}$ sent from $R_C$ to honest recipients $R_H$). Although the adversary does not know how honest senders $R_h \in R_H$ split their blocks, the adversary **never needs to guess them**: keeping all honest-sender tags valid ($\sigma'_u = f_u(m)$) while shifting only the known corrupt-to-other-honest blocks $\bigsqcup_{R_{j'} \in R_H \setminus \{R_{j^*}\}} \bigsqcup_{R_i \in R_C} I_{R_i \to R_{j'}}$ by $+1 \bmod p$ gives target honest verifier $R_{j^*}$ exact match fraction $1.00 \ge \Delta$ (`Accept`) and every other honest verifier $R_{j'}$ exact match fraction $0.50 < \Delta$ (`Reject`) with **probability `1`**! Furthermore, at the benchmarked setting $\Delta = 1.0$, corrupting just **one** recipient ($|R_C| = 1$) gives $R_{j^*}$ score $rk$ and every $R_{j'} \ne R_{j^*}$ score $(r-1)k < rk$.
   - **Improvement in `HL-TDVS`**: We reinstate strictly decreasing verification levels $\Delta_0 = 1$ and $\Delta_\ell = 1 - \ell(\alpha + \gamma)$ ($\ell = 1, \dots, H$) under honest-supermajority corruption $\alpha = c/r < 1/(H+2)$. Because the inter-level threshold step $\Delta_\ell - \Delta_{\ell+1} = \alpha + \gamma$ strictly exceeds the maximum tag fraction $\alpha$ controlled by corrupt senders $R_C$, any signature accepted at Level $\ell$ forces the adversary to inject at least $\lceil \gamma r k \rceil$ errors into unknown honest-to-honest pools—which are caught with probability at least $1 - (r-c)\exp(-\frac{\gamma r}{r-c}k)$ at Level $0 \to 1$ and bounded via Hoeffding's sampling-without-replacement inequality across general hops.

2. **Non-Contiguous $t$-of-$n$ Reconstruction Breakdown from Integer Floor Division (`shamirsSecretSharing.py`)**:
   - **Problem in `ITTDSS`**: `basis_polynomial` computes `num // den` over $\mathbb{Z}$. In `BasicTimings.py` and `NonDealerTimings.py`, the bug stayed hidden only because the benchmark loop hardcoded the contiguous signer prefix $\{1, 2, \dots, t\}$, where $(-1)^j \binom{t}{j+1} \in \mathbb{Z}$ happens to divide evenly. On non-contiguous subsets such as $S = \{1, 2, 4\}$ ($t = 3$), $\lfloor 2 / 6 \rfloor = 0$ annihilates share $x = 4$ completely and returns $(-5 s) \bmod p \ne s$ even for constant polynomials! Exhaustive enumeration shows `82.54%` ($104/126$) subset failure at $(t, n) = (5, 9)$.
   - **Improvement in `HL-TDVS`**: Replacing integer floor division with Fermat/Euclidean modular inversion in $\mathbb{F}_p$ ($p > n$) restores `100%` completeness across all $\binom{n}{t}$ honest signer subsets (`0.00%` failure).

3. **Unreduced Integer Share Leakage & Quadratic Verification Bottleneck**:
   - **Problem in `ITTDSS`**: Generating polynomial shares over $\mathbb{Z}$ without `mod p` reduction leaks $0.721$ bits of secret entropy from one share at $p = 1759$ (e.g., observing $y_1 = 1$ uniquely determines $s = 1$). Meanwhile, `NonDealerTimings.py` re-evaluates Lagrange basis products across all $r^2 k$ indices per trustee origin ($\Theta(n t^2 r^2 k)$).
   - **Improvement in `HL-TDVS`**: Reducing shares modulo $p$ restores exact $(t-1)$-privacy via Vandermonde bijection (`0.000` leaked bits), while precomputing $\lambda_1, \dots, \lambda_t$ once per active signer set ($\mathcal{O}(t^2 \log p)$) and reconstructing only the $rk$ local tuples in $VR_j$ ($\mathcal{O}(n t r k)$) eliminates a multiplicative factor of $\Theta(t r)$—cutting non-dealer verification latency at $r = 20$ from `921.09 ± 10.14 ms` down to `34.17 ± 0.31 ms` (**`26.96×` faster**).

![Single-Core Non-Dealer Verification Latency Scaling](paper/figures/fig_latency_scaling.png)

---

## Mechanized Lean 4.31.0 Formalization (`27` Zero-`sorry` Declarations)

Both our negative counterexamples/impossibility theorems and the positive completeness, privacy, graded-threshold security, and verification-complexity theorems of `HL-TDVS` are machine-checked in **Lean 4.31.0** (`mathlib v4.31.0`, `0` `sorry`, kernel trust level `0`):

| Result / Cryptographic Invariant | Lean Declarations | Module |
|---|---|---|
| Deterministic probability-`1` refutation of single-threshold `Sig-Transfer` & `Sig-Repudiate` (Theorems 2, 3, and 6 of `arXiv:2611.18355v2`) + single-corrupt break at $\Delta = 1$ | `tagsPerHonest_eq`, `corruptHonestSplit`, `selectiveMatches_target`, `selectiveMatches_other`, `wedge_inhabited`, `dealer_selective_poison_target_accepts`, `dealer_selective_poison_others_reject`, `dealer_wedge_simultaneous_break`, `singleCorruptMatches_target`, `singleCorruptMatches_other`, `single_corrupt_breaks_delta_one`, `nondealer_sum_shift_breaks_tag` | [`SingleLevelImpossibility.lean`](VerifiedHLTDVS/SingleLevelImpossibility.lean) |
| Counterexamples to integer floor-division Lagrange reconstruction (`{1, 2, 4}`) and unreduced $\mathbb{Z}$ share magnitude leakage | `ittdss_floor_div_share4_zero`, `ittdss_subset_124_weights_sum_not_one`, `ittdss_subset_124_constant_secret_fails`, `unreduced_int_share_upper_bounds_secret`, `unreduced_int_share_one_uniquely_leaks_secret` | [`IntegerShamirPitfalls.lean`](VerifiedHLTDVS/IntegerShamirPitfalls.lean) |
| Exact $\mathbb{F}_p$ Lagrange interpolation for arbitrary non-contiguous $t$-subsets, Carter-Wegman homomorphism, and $(t-1)$-privacy bijection | `lagrange2_at_zero_exact`, `lagrange3_at_zero_exact`, `carter_wegman_lagrange_homomorphism`, `one_share_privacy_bijection`, `two_share_privacy_bijection` | [`FiniteFieldLagrangeThreshold.lean`](VerifiedHLTDVS/FiniteFieldLagrangeThreshold.lean) |
| Repaired `HL-TDVS` graded-level completeness, transferability gap guarantee, unforgeability margin, and $\mathcal{O}(t^2 + n t r k)$ vs. $\Theta(n t^2 r^2 k)$ speedup | `hl_tdvs_honest_all_levels_accept`, `hl_tdvs_level0_to_level1_deterministic_guard`, `hl_tdvs_multihop_gap_chain`, `hl_tdvs_supermajority_leaves_positive_forge_gap`, `hl_tdvs_nondealer_verification_speedup` | [`HierarchicalLevelTDVS.lean`](VerifiedHLTDVS/HierarchicalLevelTDVS.lean) |

[`VerifiedHLTDVS/Audit/Axioms.lean`](VerifiedHLTDVS/Audit/Axioms.lean) audits the transitive axioms of all `27` public declarations, confirming dependence solely on Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Reproducing the Proofs & Benchmarks

### 1. Verify Lean 4 Proofs

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedHLTDVS/Audit/Axioms.lean
```

### 2. Reproduce Empirical Attack, Subset Audit & Latency Benchmarks

```bash
python experiments/run_benchmarks.py
```

---

## Citation (Preliminary Work)

If you reference this preliminary research or its Lean 4 formalization in academic work, please cite both the external baseline papers and this preliminary working draft:

```bibtex
@misc{xu2026hltdvs_preliminary,
  author       = {Xu, Hao},
  title        = {Hierarchical-Level Threshold Designated-Verifier Signatures: Single-Threshold Impossibility and Prime-Field Repair (Preliminary Working Draft)},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-hl-tdvs}},
  note         = {College of Electronic and Information Engineering, Tongji University. Preliminary unrefereed working manuscript and Lean 4.31.0 formal verification artifact}
}
```

---

## Attribution, Disclaimer & License

- **Preliminary Manuscript, Benchmark Scripts & Lean 4 Proof Scripts**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE) strictly **"AS IS"** without warranty of any kind.
- **External Baseline Works & Rights Notice**: All intellectual property, authorship credit, and rights in external schemes analyzed herein—including Wright, Abadi, and Puthoor ([arXiv:2611.18355v2](https://arxiv.org/abs/2611.18355), [`Andreww0901/ITTDSS`](https://github.com/Andreww0901/ITTDSS)) and Amiri et al. (ACNS 2018)—belong exclusively to their respective original authors and rightsholders.
