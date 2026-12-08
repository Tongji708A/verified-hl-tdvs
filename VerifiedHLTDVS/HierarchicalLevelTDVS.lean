import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hierarchical-level tag designated verifier signatures

Positive completeness, graded-level transfer, the unforgeability margin, and
the non-dealer verification speedup for HL-TDVS.

`r` is the recipient count, `k` the security multiplicity, `c` the corrupt
fraction numerator in tag units, `H` the hop depth, and `t` the local tag
degree. Thresholds are tag counts.
-/

namespace VerifiedHLTDVS.HierarchicalLevelTDVS

/-- Honest recipients present `r * k` valid tags. Any level threshold at most
that count accepts. -/
theorem hl_tdvs_honest_all_levels_accept
    (validTags thresh_l r k : ℕ)
    (hvalid : validTags = r * k)
    (hthresh : thresh_l ≤ r * k) :
    thresh_l ≤ validTags := by
  omega

/-- Level-0 to level-1 transfer. Corrupt senders contribute at most `c * k`
tags and the honest pool contributes fewer than `gammaTags` poisoned tags.
A graded threshold that still clears the remaining honest tags accepts. -/
theorem hl_tdvs_level0_to_level1_deterministic_guard
    (validTags_j' totalTags corruptCap thresh1 r k c gammaTags mBad : ℕ)
    (htotal : totalTags = r * k)
    (hcorrupt : corruptCap = c * k)
    (hbad : mBad + 1 ≤ gammaTags)
    (hthresh : thresh1 + c * k + gammaTags ≤ r * k + 1)
    (hvalid : r * k - c * k - mBad ≤ validTags_j') :
    thresh1 ≤ validTags_j' := by
  have hpool : thresh1 + corruptCap + mBad ≤ totalTags := by
    omega
  omega

/-- Each hop drops the acceptance threshold by at least `step` tags, so after
`H` hops the level-`H` threshold plus `H * step` still sits under level 0. -/
theorem hl_tdvs_multihop_gap_chain
    (thresh : ℕ → ℕ) (step H : ℕ)
    (hstep : ∀ l, l < H → thresh (l + 1) + step ≤ thresh l) :
    thresh H + H * step ≤ thresh 0 := by
  induction H with
  | zero =>
    simp
  | succ H ih =>
    have ih' : thresh H + H * step ≤ thresh 0 :=
      ih (fun l hl => hstep l (Nat.lt_succ_of_lt hl))
    have hlast : thresh (H + 1) + step ≤ thresh H :=
      hstep H (Nat.lt_succ_self H)
    have hmul : Nat.succ H * step = H * step + step := Nat.succ_mul H step
    calc
      thresh (Nat.succ H) + Nat.succ H * step
          = thresh (H + 1) + (H * step + step) := by rw [hmul]
      _ = thresh (H + 1) + step + H * step := by
            rw [Nat.add_comm (H * step) step, Nat.add_assoc]
      _ ≤ thresh H + H * step := Nat.add_le_add_right hlast (H * step)
      _ ≤ thresh 0 := ih'

/-- Supermajority `(H + 2) * c < r` leaves a strictly positive gap between the
corrupt-sender budget `c * k` and the residual honest tags after `H + 1` hops. -/
theorem hl_tdvs_supermajority_leaves_positive_forge_gap
    (H c r k : ℕ)
    (hsuper : (H + 2) * c < r)
    (hk : 1 ≤ k) :
    c * k < r * k - (H + 1) * (c * k) := by
  have hmul : (H + 2) * c * k < r * k := by
    nlinarith
  have hsplit : (H + 2) * c * k = c * k + (H + 1) * (c * k) := by
    ring
  have hlt : c * k + (H + 1) * (c * k) < r * k := by
    omega
  exact Nat.lt_sub_of_add_lt hlt

/-- Non-dealer verification touches `O(t^2 + n t r k)` field operations against
the baseline `O(n t^2 r^2 k)`. For `r, t ≥ 2` and `n, k ≥ 1` the former is
strictly smaller. -/
theorem hl_tdvs_nondealer_verification_speedup
    (r t n k : ℕ)
    (hr : 2 ≤ r) (ht : 2 ≤ t) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    t * t + n * t * r * k < n * t * t * r * r * k := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : (0 : ℕ) < 1) hn
  have h_t_le : t ≤ n * t := by
    calc
      t = 1 * t := (Nat.one_mul t).symm
      _ ≤ n * t := Nat.mul_le_mul_right t hn
  have h_n_lt : n < n * t := by
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ < n * t := Nat.mul_lt_mul_of_pos_left ht hn0
  have hnt : n + t < n * t + n * t := Nat.add_lt_add_of_lt_of_le h_n_lt h_t_le
  have h2eq : n * t + n * t = 2 * (n * t) := (Nat.two_mul (n * t)).symm
  have hscale : 2 * (n * t) ≤ r * (n * t) := Nat.mul_le_mul_right (n * t) hr
  have hcomm : r * (n * t) = n * t * r := by ring
  have hcoef : n + t < n * t * r :=
    Nat.lt_of_lt_of_le (h2eq ▸ hnt) (hcomm ▸ hscale)
  have hrk : 1 ≤ r * k := by nlinarith
  have htt : t * t ≤ t * t * (r * k) := by
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (t * t) hrk
  have hblock : t * t * (r * k) = t * (t * r * k) := by ring
  have hsumEq : n * t * r * k = n * (t * r * k) := by ring
  have hsum : t * t + n * t * r * k ≤ t * (t * r * k) + n * (t * r * k) := by
    rw [hsumEq, ← hblock]
    exact Nat.add_le_add_right htt (n * (t * r * k))
  have hfac : t * (t * r * k) + n * (t * r * k) = (n + t) * (t * r * k) := by ring
  have hpos : 0 < t * r * k := by nlinarith
  have hstrict : (n + t) * (t * r * k) < (n * t * r) * (t * r * k) :=
    Nat.mul_lt_mul_of_pos_right hcoef hpos
  have hrhs : (n * t * r) * (t * r * k) = n * t * t * r * r * k := by ring
  have hmid : t * t + n * t * r * k ≤ (n + t) * (t * r * k) := hfac ▸ hsum
  have hlt : t * t + n * t * r * k < (n * t * r) * (t * r * k) :=
    Nat.lt_of_le_of_lt hmid hstrict
  exact hrhs ▸ hlt

end VerifiedHLTDVS.HierarchicalLevelTDVS
