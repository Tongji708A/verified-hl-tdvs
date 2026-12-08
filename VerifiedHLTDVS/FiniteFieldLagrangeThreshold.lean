import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Exact Lagrange reconstruction for threshold shares

Shamir reconstruction at `0` for degree-at-most-one and degree-at-most-two
polynomials over a commutative ring, using explicit inverses of the pairwise
evaluation-point differences. The same inverses give the privacy bijections
for one and two shares, and the Carter–Wegman masking map is a ring
homomorphism in the message.
-/

namespace VerifiedHLTDVS.FiniteFieldLagrangeThreshold

variable {R : Type*} [CommRing R]

/-- Degree-at-most-one sharing polynomial `s + c1 * x`. -/
def poly1 (s c1 x : R) : R :=
  s + c1 * x

/-- Degree-at-most-two sharing polynomial `s + c1 * x + c2 * x ^ 2`. -/
def poly2 (s c1 c2 x : R) : R :=
  s + c1 * x + c2 * x ^ 2

/-- Two shares determine the secret when the node difference is invertible. -/
theorem lagrange2_at_zero_exact
    (s c1 x1 x2 inv12 : R) (h12 : (x1 - x2) * inv12 = 1) :
    let lam1 := -x2 * inv12
    let lam2 := x1 * inv12
    lam1 * poly1 s c1 x1 + lam2 * poly1 s c1 x2 = s := by
  intro lam1 lam2
  have hsum : lam1 + lam2 = 1 := by
    calc
      lam1 + lam2 = (-x2 + x1) * inv12 := by ring
      _ = (x1 - x2) * inv12 := by ring
      _ = 1 := h12
  have hcross : lam1 * x1 + lam2 * x2 = 0 := by
    ring
  calc
    lam1 * poly1 s c1 x1 + lam2 * poly1 s c1 x2
        = lam1 * (s + c1 * x1) + lam2 * (s + c1 * x2) := by
          simp only [poly1]
    _ = (lam1 + lam2) * s + c1 * (lam1 * x1 + lam2 * x2) := by ring
    _ = 1 * s + c1 * 0 := by rw [hsum, hcross]
    _ = s := by ring

/-- Three shares determine the secret when every pairwise difference is invertible. -/
theorem lagrange3_at_zero_exact
    (s c1 c2 x1 x2 x3 inv12 inv13 inv23 : R)
    (h12 : (x1 - x2) * inv12 = 1)
    (h13 : (x1 - x3) * inv13 = 1)
    (h23 : (x2 - x3) * inv23 = 1) :
    let lam1 := (x2 * x3) * inv12 * inv13
    let lam2 := -(x1 * x3) * inv12 * inv23
    let lam3 := (x1 * x2) * inv13 * inv23
    lam1 * poly2 s c1 c2 x1 + lam2 * poly2 s c1 c2 x2 + lam3 * poly2 s c1 c2 x3 = s := by
  intro lam1 lam2 lam3
  let D : R := (x1 - x2) * (x1 - x3) * (x2 - x3)
  let invD : R := inv12 * inv13 * inv23
  have hDinv : D * invD = 1 := by
    calc
      D * invD
          = ((x1 - x2) * inv12) * ((x1 - x3) * inv13) * ((x2 - x3) * inv23) := by
            simp only [D, invD]
            ring
      _ = 1 * 1 * 1 := by rw [h12, h13, h23]
      _ = 1 := by ring
  have hlam1 : lam1 = x2 * x3 * (x2 - x3) * invD := by
    calc
      lam1 = x2 * x3 * ((x2 - x3) * inv23) * inv12 * inv13 := by
        simp only [lam1]
        rw [h23]
        ring
      _ = x2 * x3 * (x2 - x3) * invD := by
        simp only [invD]
        ring
  have hlam2 : lam2 = -x1 * x3 * (x1 - x3) * invD := by
    calc
      lam2 = -(x1 * x3) * ((x1 - x3) * inv13) * inv12 * inv23 := by
        simp only [lam2]
        rw [h13]
        ring
      _ = -x1 * x3 * (x1 - x3) * invD := by
        simp only [invD]
        ring
  have hlam3 : lam3 = x1 * x2 * (x1 - x2) * invD := by
    calc
      lam3 = x1 * x2 * ((x1 - x2) * inv12) * inv13 * inv23 := by
        simp only [lam3]
        rw [h12]
        ring
      _ = x1 * x2 * (x1 - x2) * invD := by
        simp only [invD]
        ring
  have hpoly :
      x2 * x3 * (x2 - x3) * poly2 s c1 c2 x1
        - x1 * x3 * (x1 - x3) * poly2 s c1 c2 x2
        + x1 * x2 * (x1 - x2) * poly2 s c1 c2 x3
        = s * D := by
    simp only [poly2, D]
    ring
  calc
    lam1 * poly2 s c1 c2 x1 + lam2 * poly2 s c1 c2 x2 + lam3 * poly2 s c1 c2 x3
        = (x2 * x3 * (x2 - x3) * invD) * poly2 s c1 c2 x1
          + (-x1 * x3 * (x1 - x3) * invD) * poly2 s c1 c2 x2
          + (x1 * x2 * (x1 - x2) * invD) * poly2 s c1 c2 x3 := by
            rw [hlam1, hlam2, hlam3]
    _ = (x2 * x3 * (x2 - x3) * poly2 s c1 c2 x1
          - x1 * x3 * (x1 - x3) * poly2 s c1 c2 x2
          + x1 * x2 * (x1 - x2) * poly2 s c1 c2 x3) * invD := by ring
    _ = (s * D) * invD := by rw [hpoly]
    _ = s * (D * invD) := by ring
    _ = s * 1 := by rw [hDinv]
    _ = s := by ring

/-- Lagrange combination is linear in a Carter–Wegman masked share `sa * m + sb`. -/
theorem carter_wegman_lagrange_homomorphism
    {t : ℕ} (lam sa sb : Fin t → R) (m : R) :
    ∑ q : Fin t, lam q * (sa q * m + sb q) =
      (∑ q : Fin t, lam q * sa q) * m + ∑ q : Fin t, lam q * sb q := by
  have hterm :
      ∀ q : Fin t, lam q * (sa q * m + sb q) = lam q * sa q * m + lam q * sb q := by
    intro q
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hmul (s : Finset (Fin t)) :
      (∑ q ∈ s, lam q * sa q) * m = ∑ q ∈ s, lam q * sa q * m := by
    induction s using Finset.induction with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, add_mul, ih]
  rw [hmul]

/-- One share hides the coefficient and hits every target share. -/
theorem one_share_privacy_bijection
    (s c1 x1 inv1 y1 : R) (h1 : x1 * inv1 = 1) :
    (s + c1 * x1 - s) * inv1 = c1 ∧
      s + ((y1 - s) * inv1) * x1 = y1 := by
  constructor
  · calc
      (s + c1 * x1 - s) * inv1 = (c1 * x1) * inv1 := by ring
      _ = c1 * (x1 * inv1) := by ring
      _ = c1 * 1 := by rw [h1]
      _ = c1 := by ring
  · calc
      s + ((y1 - s) * inv1) * x1 = s + (y1 - s) * (inv1 * x1) := by ring
      _ = s + (y1 - s) * (x1 * inv1) := by ring
      _ = s + (y1 - s) * 1 := by rw [h1]
      _ = y1 := by ring

/-- Below the degree-two threshold, every share pair has a unique coefficient pair. -/
theorem two_share_privacy_bijection
    (s x1 x2 inv12 inv1 inv2 y1 y2 : R)
    (h12 : (x1 - x2) * inv12 = 1)
    (h1 : x1 * inv1 = 1)
    (h2 : x2 * inv2 = 1) :
    ∃! p : R × R, poly2 s p.1 p.2 x1 = y1 ∧ poly2 s p.1 p.2 x2 = y2 := by
  let d1 : R := y1 - s
  let d2 : R := y2 - s
  let c2 : R := (d1 * inv1 - d2 * inv2) * inv12
  let c1 : R := d1 * inv1 - c2 * x1
  have recover (c1' c2' x inv z : R) (hx : x * inv = 1)
      (hz : c1' * x + c2' * x ^ 2 = z) :
      c1' + c2' * x = z * inv := by
    calc
      c1' + c2' * x
          = c1' * (x * inv) + c2' * x * (x * inv) := by rw [hx]; ring
      _ = (c1' * x + c2' * x ^ 2) * inv := by ring
      _ = z * inv := by rw [hz]
  refine ExistsUnique.intro (c1, c2) ?exists_share ?unique_coeff
  · constructor
    · have hshare :
          c1 * x1 + c2 * x1 ^ 2 = d1 := by
        calc
          c1 * x1 + c2 * x1 ^ 2
              = (d1 * inv1 - c2 * x1) * x1 + c2 * x1 ^ 2 := by
                simp only [c1]
          _ = d1 * (inv1 * x1) := by ring
          _ = d1 * (x1 * inv1) := by ring
          _ = d1 * 1 := by rw [h1]
          _ = d1 := by ring
      calc
        poly2 s c1 c2 x1 = s + (c1 * x1 + c2 * x1 ^ 2) := by simp only [poly2]; ring
        _ = s + d1 := by rw [hshare]
        _ = y1 := by simp only [d1]; ring
    · have hdiff : c2 * (x1 - x2) = d1 * inv1 - d2 * inv2 := by
        calc
          c2 * (x1 - x2) = ((d1 * inv1 - d2 * inv2) * inv12) * (x1 - x2) := by
            simp only [c2]
          _ = (d1 * inv1 - d2 * inv2) * ((x1 - x2) * inv12) := by ring
          _ = (d1 * inv1 - d2 * inv2) * 1 := by rw [h12]
          _ = d1 * inv1 - d2 * inv2 := by ring
      have hlin : c1 + c2 * x2 = d2 * inv2 := by
        calc
          c1 + c2 * x2 = d1 * inv1 - c2 * x1 + c2 * x2 := by simp only [c1]
          _ = d1 * inv1 - c2 * (x1 - x2) := by ring
          _ = d1 * inv1 - (d1 * inv1 - d2 * inv2) := by rw [hdiff]
          _ = d2 * inv2 := by ring
      have hshare : c1 * x2 + c2 * x2 ^ 2 = d2 := by
        calc
          c1 * x2 + c2 * x2 ^ 2 = (c1 + c2 * x2) * x2 := by ring
          _ = (d2 * inv2) * x2 := by rw [hlin]
          _ = d2 * (inv2 * x2) := by ring
          _ = d2 * (x2 * inv2) := by ring
          _ = d2 * 1 := by rw [h2]
          _ = d2 := by ring
      calc
        poly2 s c1 c2 x2 = s + (c1 * x2 + c2 * x2 ^ 2) := by simp only [poly2]; ring
        _ = s + d2 := by rw [hshare]
        _ = y2 := by simp only [d2]; ring
  · intro p hp
    have hshare1 : p.1 * x1 + p.2 * x1 ^ 2 = d1 := by
      have hpoly := hp.1
      calc
        p.1 * x1 + p.2 * x1 ^ 2 = poly2 s p.1 p.2 x1 - s := by simp only [poly2]; ring
        _ = y1 - s := by rw [hpoly]
        _ = d1 := by simp only [d1]
    have hshare2 : p.1 * x2 + p.2 * x2 ^ 2 = d2 := by
      have hpoly := hp.2
      calc
        p.1 * x2 + p.2 * x2 ^ 2 = poly2 s p.1 p.2 x2 - s := by simp only [poly2]; ring
        _ = y2 - s := by rw [hpoly]
        _ = d2 := by simp only [d2]
    have hlin1 : p.1 + p.2 * x1 = d1 * inv1 := recover p.1 p.2 x1 inv1 d1 h1 hshare1
    have hlin2 : p.1 + p.2 * x2 = d2 * inv2 := recover p.1 p.2 x2 inv2 d2 h2 hshare2
    have hc2 : p.2 = c2 := by
      have hsub : p.2 * (x1 - x2) = d1 * inv1 - d2 * inv2 := by
        calc
          p.2 * (x1 - x2) = (p.1 + p.2 * x1) - (p.1 + p.2 * x2) := by ring
          _ = d1 * inv1 - d2 * inv2 := by rw [hlin1, hlin2]
      calc
        p.2 = p.2 * ((x1 - x2) * inv12) := by rw [h12]; ring
        _ = (p.2 * (x1 - x2)) * inv12 := by ring
        _ = (d1 * inv1 - d2 * inv2) * inv12 := by rw [hsub]
        _ = c2 := by simp only [c2]
    have hc1 : p.1 = c1 := by
      calc
        p.1 = (p.1 + p.2 * x1) - p.2 * x1 := by ring
        _ = d1 * inv1 - c2 * x1 := by rw [hlin1, hc2]
        _ = c1 := by simp only [c1]
    exact Prod.ext hc1 hc2

end VerifiedHLTDVS.FiniteFieldLagrangeThreshold
