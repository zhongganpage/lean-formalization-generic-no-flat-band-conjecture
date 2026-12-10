import PeriodicAcoustic.Class60ShellLineForm

/-! Freezing the real axial product at the reference height preserves
its signed line gap at every larger imaginary height. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class66

open Class60

/-- The axial product after the real mass matching. -/
def matchedAxialProduct (p q θ₀ θ : ℝ) : ℂ :=
  ((p*q-θ₀^2 : ℝ) : ℂ) + ((θ*(p+q) : ℝ) : ℂ) * Complex.I

/-- Polarization by the fixed real momentum signs, divided by the height. -/
def matchedSignedFactor (s t p q θ₀ θ : ℝ) : ℂ :=
  ((s : ℂ)*matchedAxialProduct p q θ₀ θ -
    (t : ℂ)*conj (matchedAxialProduct p q θ₀ θ))/(2*Complex.I*(θ : ℂ))

theorem matchedSignedFactor_eq (s t p q θ₀ θ : ℝ) (hθ : θ ≠ 0) :
    matchedSignedFactor s t p q θ₀ θ =
      ((((s+t)/2*(p+q) : ℝ)) : ℂ) +
        Complex.I*((((t-s)/2*(p*q-θ₀^2)/θ : ℝ)) : ℂ) := by
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  unfold matchedSignedFactor matchedAxialProduct
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hθc)]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  field_simp [hθc]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem matchedSignedFactor_at_reference (s t p q θ₀ : ℝ) (hθ₀ : θ₀ ≠ 0) :
    matchedSignedFactor s t p q θ₀ θ₀ =
      Class48.signedRowFactor s t p q θ₀ / (θ₀ : ℂ) := by
  rw [matchedSignedFactor_eq s t p q θ₀ θ₀ hθ₀, Class48.signedRowFactor_eq]
  have hθc : (θ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₀
  push_cast
  field_simp [hθc]

def matchedReferenceSignedEntry (A : TrigTensor) (a θ₀ θ : ℝ) (n m : Index) : ℂ :=
  matchedSignedFactor (axialMomentumSign a (n 0)) (axialMomentumSign a (m 0))
    (axialMomentum a (n 0)) (axialMomentum a (m 0)) θ₀ θ * A.coefficient (n-m) 0 0

theorem matchedReferenceSignedEntry_at_reference (A : TrigTensor) (a θ₀ : ℝ) (hθ₀ : θ₀ ≠ 0)
    (n m : Index) :
    matchedReferenceSignedEntry A a θ₀ θ₀ n m = stationarySignedFourierEntry A a θ₀ n m := by
  rw [matchedReferenceSignedEntry, matchedSignedFactor_at_reference _ _ _ _ _ hθ₀]
  rfl

private theorem matchedSignedFactor_interpolate (s t p q θ₀ θ : ℝ)
    (hθ₀ : θ₀ ≠ 0) (hθ : θ ≠ 0) :
    matchedSignedFactor s t p q θ₀ θ =
      ((θ₀/θ : ℝ) : ℂ)*matchedSignedFactor s t p q θ₀ θ₀ +
        ((1-θ₀/θ : ℝ) : ℂ)*((((s+t)/2*(p+q) : ℝ)) : ℂ) := by
  rw [matchedSignedFactor_eq s t p q θ₀ θ hθ, matchedSignedFactor_eq s t p q θ₀ θ₀ hθ₀]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hθ₀, Complex.ofReal_ne_zero.mpr hθ]
  ring

def sameSignMask (a : ℝ) (v : Index → ℂ) (positive : Bool) (n : Index) : ℂ :=
  if decide (0 ≤ axialMomentum a (n 0)) = positive then v n else 0

private theorem matchedReferenceSigned_quadratic_entry (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : θ₀ ≠ 0) (hθ : θ ≠ 0) (v : Index → ℂ) (n m : Index) :
    let q (u : Index → ℂ) := (conj (u n)*stationarySignedFourierEntry A a θ₀ n m*u m).re
    (conj (v n)*matchedReferenceSignedEntry A a θ₀ θ n m*v m).re =
      (θ₀/θ)*q v + (1-θ₀/θ)*(q (sameSignMask a v true) + q (sameSignMask a v false)) := by
  let w := θ₀/θ
  let r := stationarySignedFourierEntry A a θ₀ n m
  let vp := sameSignMask a v true
  let vm := sameSignMask a v false
  have hEntry :
      conj (v n)*matchedReferenceSignedEntry A a θ₀ θ n m*v m =
        (w : ℂ)*(conj (v n)*r*v m) +
          ((1-w : ℝ) : ℂ)*(conj (vp n)*r*vp m + conj (vm n)*r*vm m) := by
    have href : matchedReferenceSignedEntry A a θ₀ θ₀ n m = r :=
      matchedReferenceSignedEntry_at_reference A a θ₀ hθ₀ n m
    rw [matchedReferenceSignedEntry] at href ⊢
    rw [matchedSignedFactor_interpolate _ _ _ _ _ _ hθ₀ hθ, add_mul,
      mul_assoc ((θ₀/θ : ℝ) : ℂ), href]
    by_cases hn : 0 ≤ axialMomentum a (n 0) <;>
      by_cases hm : 0 ≤ axialMomentum a (m 0)
    all_goals
      simp [w, vp, vm, sameSignMask, r, stationarySignedFourierEntry, axialMomentumSign, hn, hm,
        Class48.signedRowFactor_eq]
    all_goals
      have hθc : (θ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₀
      have hθ'c : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
      field_simp [hθc, hθ'c] <;> ring
  dsimp only
  have hRealMul (c : ℝ) (z : ℂ) : ((c : ℂ)*z).re = c*z.re := by simp [Complex.mul_re]
  rw [hEntry, Complex.add_re, hRealMul, hRealMul, Complex.add_re]

def matchedReferenceSignedFiniteForm (A : TrigTensor) (a θ₀ θ : ℝ) (F : Finset Index)
    (v : Index → ℂ) : ℝ :=
  ∑ n ∈ F, ∑ m ∈ F, (conj (v n)*matchedReferenceSignedEntry A a θ₀ θ n m*v m).re

/-- The matched signed form is the exact convex combination of the
reference form and the sum of its two same-sign compressions. -/
theorem matchedReferenceSignedFiniteForm_eq (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : θ₀ ≠ 0) (hθ : θ ≠ 0) (F : Finset Index) (v : Index → ℂ) :
    matchedReferenceSignedFiniteForm A a θ₀ θ F v =
      (θ₀/θ)*stationarySignedFiniteForm A a θ₀ F v +
        (1-θ₀/θ)*(stationarySignedFiniteForm A a θ₀ F (sameSignMask a v true) +
          stationarySignedFiniteForm A a θ₀ F (sameSignMask a v false)) := by
  unfold matchedReferenceSignedFiniteForm stationarySignedFiniteForm
  simp_rw [matchedReferenceSigned_quadratic_entry A a θ₀ θ hθ₀ hθ]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem matchedReferenceSignedFiniteForm_lower (A : TrigTensor) (a θ₀ θ δ : ℝ)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (F : Finset Index) (v : Index → ℂ)
    (hTest : ∀ u : Index → ℂ, δ * ∑ n ∈ F, ‖u n‖^2 ≤
      stationarySignedFiniteForm A a θ₀ F u) :
    δ * ∑ n ∈ F, ‖v n‖^2 ≤ matchedReferenceSignedFiniteForm A a θ₀ θ F v := by
  have hθpos := hθ₀.trans_le hθ
  have hw : 0 ≤ θ₀/θ := div_nonneg hθ₀.le hθpos.le
  have hcomp : 0 ≤ 1-θ₀/θ := sub_nonneg.mpr ((div_le_one hθpos).mpr hθ)
  have hMass :
      (∑ n ∈ F, ‖sameSignMask a v true n‖^2) + (∑ n ∈ F, ‖sameSignMask a v false n‖^2) =
        ∑ n ∈ F, ‖v n‖^2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : 0 ≤ axialMomentum a (n 0) <;> simp [sameSignMask, hn]
  have hl := add_le_add (hTest (sameSignMask a v true)) (hTest (sameSignMask a v false))
  rw [← mul_add, hMass] at hl
  rw [matchedReferenceSignedFiniteForm_eq A a θ₀ θ hθ₀.ne' hθpos.ne']
  calc
    _ = (θ₀/θ)*(δ * ∑ n ∈ F, ‖v n‖^2) + (1-θ₀/θ)*(δ * ∑ n ∈ F, ‖v n‖^2) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hTest v) hw) (mul_le_mul_of_nonneg_left hl hcomp)

end PeriodicAcoustic.Class66
