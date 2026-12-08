import Mathlib.Data.Int.Basic

/-!
# Integer Shamir pitfalls

Two failures of the integer (non-field) Lagrange weights used by
`shamirsSecretSharing.py` on signer subset `[1, 2, 4]`, together with the
information leak of an unreduced integer share `y1 = s + c1 + c2`.
-/

namespace VerifiedHLTDVS.IntegerShamirPitfalls

/-- Floor-division weight of share `x = 1` on `[1, 2, 4]` at evaluation point `0`.
The integer implementation reduces the pair `(-8, 3)` by floor division. -/
def weight1 : ℤ := Int.fdiv (-8) 3

/-- Floor-division weight of share `x = 2` on `[1, 2, 4]` at evaluation point `0`. -/
def weight2 : ℤ := ((0 - 1) * (0 - 4)) / ((2 - 1) * (2 - 4))

/-- Floor-division weight of share `x = 4` on `[1, 2, 4]` at evaluation point `0`. -/
def weight4 : ℤ := ((0 - 1) * (0 - 2)) / ((4 - 1) * (4 - 2))

/-- Share `x = 4` receives weight `0` in signer subset `{1, 2, 4}`. -/
theorem ittdss_floor_div_share4_zero :
    ((0 - 1) * (0 - 2)) / ((4 - 1) * (4 - 2)) = (0 : ℤ) := by
  decide

/-- The three integer weights on `[1, 2, 4]` are `-3`, `-2`, and `0`, and do not sum to `1`. -/
theorem ittdss_subset_124_weights_sum_not_one :
    weight1 = (-3) ∧ weight2 = (-2) ∧ weight4 = 0 ∧ weight1 + weight2 + weight4 ≠ (1 : ℤ) := by
  decide

/-- Recombining the constant secret `123` modulo `1759` with those weights misses the secret. -/
theorem ittdss_subset_124_constant_secret_fails :
    ((123 * (-3) + 123 * (-2) + 123 * 0) % (1759 : ℤ)) ≠ 123 := by
  decide

/-- A nonnegative unreduced share is an upper bound on the secret. -/
theorem unreduced_int_share_upper_bounds_secret
    (s c1 c2 y1 : ℤ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hy : y1 = s + c1 + c2) :
    s ≤ y1 := by
  omega

/-- An unreduced share equal to `1` recovers the secret and both coefficients. -/
theorem unreduced_int_share_one_uniquely_leaks_secret
    (s c1 c2 : ℤ) (hs : 1 ≤ s) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hy : s + c1 + c2 = 1) :
    s = 1 ∧ c1 = 0 ∧ c2 = 0 := by
  omega

end VerifiedHLTDVS.IntegerShamirPitfalls
