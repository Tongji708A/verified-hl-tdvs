import Mathlib.Tactic.Ring

/-!
# Single-level selective poisoning

Counting arguments of Xu (2026) against the dealer transfer and repudiation
claims, and against the non-dealer tag-sum claim, of Wright, Abadi and Puthoor.

The recipient count is the even integer `r = 2 * h` with `h ≥ 2`: indices
`0 .. h - 1` are corrupt and `h .. 2 * h - 1` are honest. The security
multiplicity is `k ≥ 1`. Each honest recipient stores `r * k = 2 * h * k`
tags, of which `h * k` come from corrupt senders and `h * k` from honest senders.
-/

namespace VerifiedHLTDVS.SingleLevelImpossibility

/-- Number of recipients in the balanced corrupt/honest split. -/
def recipientCount (h : ℕ) : ℕ := 2 * h

/-- Tags stored for one honest recipient: `r * k`. -/
def tagsPerHonest (h k : ℕ) : ℕ := recipientCount h * k

theorem tagsPerHonest_eq (h k : ℕ) : tagsPerHonest h k = 2 * h * k := by
  unfold tagsPerHonest recipientCount
  ring

theorem corruptHonestSplit (h k : ℕ) : h * k + h * k = 2 * h * k := by
  ring

/-- Match count under dealer selective poisoning.
A target honest recipient keeps corrupt-sender and honest-sender tags (`2 * h * k`).
Every other honest recipient keeps only honest-sender tags (`h * k`). -/
def selectiveMatches (h k : ℕ) (isTarget : Bool) : ℕ :=
  if isTarget then 2 * h * k else h * k

theorem selectiveMatches_target (h k : ℕ) :
    selectiveMatches h k true = h * k + h * k := by
  simp only [selectiveMatches, ite_true]
  exact (corruptHonestSplit h k).symm

theorem selectiveMatches_other (h k : ℕ) : selectiveMatches h k false = h * k := by
  simp [selectiveMatches]

/-- The acceptance wedge `h * k < thresh ≤ 2 * h * k` contains both
`h * k + 1` and `2 * h * k` whenever `h ≥ 1` and `k ≥ 1`. -/
theorem wedge_inhabited (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    h * k < h * k + 1 ∧ h * k + 1 ≤ 2 * h * k ∧ h * k < 2 * h * k := by
  have hone : (1 : ℕ) ≤ h * k := by
    have h11 : 1 * 1 ≤ h * k := Nat.mul_le_mul hh hk
    simpa using h11
  have hlt : h * k < 2 * h * k := by
    have hstep : h * k < h * k + h * k := Nat.lt_add_of_pos_right hone
    have hsum : h * k + h * k = 2 * h * k := corruptHonestSplit h k
    exact hsum ▸ hstep
  refine ⟨Nat.lt_add_one (h * k), ?_, hlt⟩
  have hle : h * k + 1 ≤ h * k + h * k := Nat.add_le_add_left hone (h * k)
  exact hle.trans (Nat.le_of_eq (corruptHonestSplit h k))

/-- Any integer threshold at most the full tag count (in particular
`⌈Δ · r · k⌉` for every `Δ ∈ (1/2, 1]`) accepts the poisoned target. -/
theorem dealer_selective_poison_target_accepts
    (h k thresh : ℕ) (hh : 2 ≤ h) (hk : 1 ≤ k)
    (hthresh : thresh ≤ 2 * h * k) :
    thresh ≤ selectiveMatches h k true := by
  have hh' : h - 2 + 2 = h := Nat.sub_add_cancel hh
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [selectiveMatches_target, corruptHonestSplit]
  calc
    thresh ≤ 2 * h * k := hthresh
    _ = 2 * (h - 2 + 2) * (k - 1 + 1) := by conv_lhs => rw [← hh', ← hk']
    _ = 2 * h * k := by rw [hh', hk']

/-- A strict-majority threshold (`thresh > h * k`, i.e. `Δ > 1/2`) rejects
every non-target honest recipient. -/
theorem dealer_selective_poison_others_reject
    (h k thresh : ℕ) (hh : 2 ≤ h) (hk : 1 ≤ k)
    (hthresh : h * k < thresh) :
    selectiveMatches h k false < thresh := by
  have hh' : h - 2 + 2 = h := Nat.sub_add_cancel hh
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [selectiveMatches_other]
  calc
    h * k = (h - 2 + 2) * (k - 1 + 1) := by conv_lhs => rw [← hh', ← hk']
    _ = h * k := by rw [hh', hk']
    _ < thresh := hthresh

/-- Inside the non-empty wedge `h * k < thresh ≤ 2 * h * k`, the target accepts
and every other honest recipient rejects. -/
theorem dealer_wedge_simultaneous_break
    (h k thresh : ℕ) (hh : 2 ≤ h) (hk : 1 ≤ k)
    (hlo : h * k < thresh) (hhi : thresh ≤ 2 * h * k) :
    thresh ≤ selectiveMatches h k true ∧ selectiveMatches h k false < thresh :=
  ⟨dealer_selective_poison_target_accepts h k thresh hh hk hhi,
    dealer_selective_poison_others_reject h k thresh hh hk hlo⟩

/-- Match count when only one corrupt sender is poisoned.
The target keeps `r * k` tags; each other honest recipient keeps `(r - 1) * k`. -/
def singleCorruptMatches (r k : ℕ) (isTarget : Bool) : ℕ :=
  if isTarget then r * k else (r - 1) * k

theorem singleCorruptMatches_target (r k : ℕ) :
    singleCorruptMatches r k true = r * k := by
  simp [singleCorruptMatches]

theorem singleCorruptMatches_other (r k : ℕ) :
    singleCorruptMatches r k false = (r - 1) * k := by
  simp [singleCorruptMatches]

/-- At `Δ = 1` (`thresh = r * k`) with `r ≥ 3` and `k ≥ 1`, one poisoned
corrupt sender accepts the target and rejects every other honest recipient. -/
theorem single_corrupt_breaks_delta_one
    (r k thresh : ℕ) (hr : 3 ≤ r) (hk : 1 ≤ k)
    (hthresh : thresh = r * k) :
    r * k ≥ thresh ∧ (r - 1) * k < r * k := by
  have hr' : r - 3 + 3 = r := Nat.sub_add_cancel hr
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hr1 : 1 ≤ r := Nat.le_trans (by decide : 1 ≤ 3) hr
  refine ⟨?_, ?_⟩
  · have heq : thresh = r * k := by
      calc
        thresh = r * k := hthresh
        _ = (r - 3 + 3) * (k - 1 + 1) := by conv_lhs => rw [← hr', ← hk']
        _ = r * k := by rw [hr', hk']
    exact Nat.le_of_eq heq
  · have hk0 : 0 < k := hk
    calc
      (r - 1) * k < (r - 1) * k + k := Nat.lt_add_of_pos_right hk0
      _ = (r - 1) * k + 1 * k := by ring
      _ = ((r - 1) + 1) * k := by ring
      _ = r * k := by rw [Nat.sub_add_cancel hr1]

/-- Incrementing one trustee's summand by `1` moves the tag residue.
`S` is an arbitrary honest tag sum, for any positive number of trustees. -/
theorem nondealer_sum_shift_breaks_tag
    (p : ℕ) (S : ℤ) (hp : 2 ≤ p) :
    (S + 1) % (p : ℤ) ≠ S % (p : ℤ) := by
  intro hEq
  have hmod : ((S + 1) - S) % (p : ℤ) = 0 :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hEq
  have hsub : (S + 1) - S = (1 : ℤ) := by ring
  rw [hsub] at hmod
  have hdvd : (p : ℤ) ∣ (1 : ℤ) := (Int.dvd_iff_emod_eq_zero).mpr hmod
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := by omega
  have hp1 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one hp0 hdvd
  omega

end VerifiedHLTDVS.SingleLevelImpossibility
