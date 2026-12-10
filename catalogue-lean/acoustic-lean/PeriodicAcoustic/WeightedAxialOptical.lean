import PeriodicAcoustic.WeightedAxialProduct
import PeriodicAcoustic.AxialProfiles
import PeriodicAcoustic.AxialOpticalDisplacement

/-! Realization of the weighted axial product comparison by the
one-periodic optical coordinate. -/

noncomputable section

open Set
open scoped ContDiff BigOperators

namespace PeriodicAcoustic

/-- All-energy exclusion for the smooth weighted product in Class 06. The
longitudinal coefficients are arbitrary smooth positive one-periodic
functions, and the transverse coefficients have uniform positive floors. -/
theorem weightedAxialProduct_optical_omitted_in_open (a c : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (hpa : ∀ t, 0 < a t) (hpc : ∀ t, 0 < c t)
    (haper : Function.Periodic a 1) (hcper : Function.Periodic c 1)
    (b f : Cell → ℝ) (C : Field) (b₀ c₀ : ℝ) (hb₀ : 0 < b₀) (hc₀ : 0 < c₀)
    (hb : ∀ x, b₀ ≤ b x)
    (hC : ∀ x (v : Phase), v 0 = 0 → c₀ * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, C x i j * (v i * v j))
    (hCsym : ∀ x i j, C x i j = C x j i)
    (hbtr : ∀ x y : Cell, (∀ i : Fin 3, i ≠ 0 → x i = y i) → b x = b y)
    (hCtr : ∀ x y : Cell, (∀ i : Fin 3, i ≠ 0 → x i = y i) → C x = C y)
    (hbSmooth : SmoothPeriodicScalar (fun x => (b x : ℂ)))
    (hCSmooth : ∀ i j, SmoothPeriodicScalar (fun x => (C x i j : ℂ)))
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hfpos : ∀ x, 0 < f x)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present (weightedAxialProductField (axialProfile a) (axialProfile c) b f C) k E := by
  let J := axialProfile (opticalJacobian a c)
  let κ : ℝ := 1 / opticalLength a c ^ 2
  let B := axialBlockField (fun x => κ * b x) C
  let opt := axialOpticalChart a c ha hc hpa hpc haper hcper
  have hjp := opticalJacobian_pos a c ha.continuous hc.continuous hpa hpc
  have hjlift := axialProfile_lift (opticalJacobian a c) (opticalJacobian_periodic a c haper hcper)
  let D := opt.displacements J hjlift hjp
  have hκ : 0 < κ := one_div_pos.mpr (sq_pos_of_pos (opticalLength_pos a c ha.continuous hc.continuous hpa hpc))
  have hbscale : SmoothPeriodicScalar (fun x => ((κ * b x : ℝ) : ℂ)) := by
    change ContDiff ℝ ∞ (fun y : Phase => ((κ * b (torusProjection y) : ℝ) : ℂ))
    simp only [Complex.ofReal_mul]
    exact contDiff_const.mul hbSmooth
  have hzero : SmoothPeriodicScalar (fun _ : Cell => (0 : ℂ)) := contDiff_const
  have hs (i j : Fin 3) : SmoothPeriodicScalar (fun x => (B x i j : ℂ)) := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simpa only [B, axialBlockField, hi, hj, ite_true] using hbscale
    · simpa only [B, axialBlockField, hi, hj, ite_true, ite_false, Complex.ofReal_zero]
        using hzero
    · simpa only [B, axialBlockField, hi, hj, ite_true, ite_false, Complex.ofReal_zero]
        using hzero
    · simpa only [B, axialBlockField, hi, hj, ite_false] using hCSmooth i j
  have hInv : AxiallyInvariant B := by
    apply axiallyInvariant_of_independent
    intro x y hxy
    funext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [B, axialBlockField, hi, hj, hbtr x y hxy, hCtr x y hxy]
  have hEll : RealElliptic B (min (κ * b₀) c₀) :=
    axialBlockField_elliptic _ _ _ _ (fun x => mul_le_mul_of_nonneg_left (hb x) hκ.le) hC
  refine weightedAxialProduct_omitted_in_open_of_smooth_optical_chart
    D.χ D.ψ D.smooth_forward D.smooth_inverse D.left D.right J (axialProfile a) (axialProfile c) b f κ C
    D.jacobian D.matrix (fun x => hbtr _ _ (D.transverse x))
    (fun x i j => congrFun (congrFun (hCtr _ _ (D.transverse x)) i) j)
    (axialProfile_optical_balance a c haper hcper hpa hpc) hCsym hs hInv _
    (lt_min (mul_pos hκ hb₀) hc₀) hEll ?_ (axialProfile_smooth c hcper hc) hf
    (axialProfile_positive _ hjp) (axialProfile_positive _ hpc) hfpos E U ho hne
  exact axialProfile_smooth _ (opticalJacobian_periodic a c haper hcper) (opticalJacobian_smooth a c ha hc hpa hpc)

end PeriodicAcoustic
