import PeriodicAcoustic.Class37StrongTransverse

/-! At zero axial cutoff the two cross blocks are linear in a small
imaginary height. The central compression is exactly quadratic. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class36

open Class43 Class37

/-- A norm bound for each physical cross block at imaginary height τ. -/
def zeroAxialSchurBudget (A₀ A₁ τ : ℝ) : ℝ := A₀*τ^2+A₁*τ

theorem zeroAxialSchurBudget_nonneg {A₀ A₁ τ : ℝ}
    (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁) (hτ : 0 ≤ τ) : 0 ≤ zeroAxialSchurBudget A₀ A₁ τ := by
  unfold zeroAxialSchurBudget
  positivity

theorem zeroAxialSchurBudget_le_linear {A₀ A₁ τ : ℝ}
    (h₀ : 0 ≤ A₀) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    zeroAxialSchurBudget A₀ A₁ τ ≤ (A₀+A₁)*τ := by
  unfold zeroAxialSchurBudget
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ₁ hτ) h₀

/-- The supplied pointwise budgets bound the original coefficient and
its first axial derivative in the exact physical Schur estimate. -/
theorem smoothAxialSupBudget_zero_le
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {A₀ A₁ τ : ℝ} (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁) (hτ : 0 ≤ τ)
    (hα : ∀ x : Cell, |α x| ≤ A₀)
    (hD : ∀ x : Cell, ‖scalarMomentum 0 (fun x => (α x : ℂ)) x‖ ≤ A₁) :
    smoothAxialSupBudget 0 ((τ : ℂ)*Complex.I) α hs ≤ zeroAxialSchurBudget A₀ A₁ τ := by
  let f : C(Cell,ℂ) := ⟨fun x => (α x : ℂ),hs.continuous⟩
  let D : C(Cell,ℂ) := ⟨scalarMomentum 0 (fun x => (α x : ℂ)),(smooth_scalarMomentum hs 0).continuous⟩
  have hf : ‖f‖ ≤ A₀ := (ContinuousMap.norm_le _ h₀).mpr fun x => by
    simpa only [f,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs] using hα x
  have hd : ‖D‖ ≤ A₁ := (ContinuousMap.norm_le _ h₁).mpr hD
  have hnorm : ‖(τ : ℂ)*Complex.I‖ = τ := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ]
  unfold smoothAxialSupBudget
  rw [hnorm]
  simp only [Nat.cast_zero,mul_zero,zero_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hf (sq_nonneg τ))
    (mul_le_mul_of_nonneg_right hd hτ)

/-- Both physical cross bounds survive an arbitrary closed transverse
shear with the same derivative budget. -/
theorem transported_zeroAxialCoupling_opNorm_le
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {A₀ A₁ τ : ℝ} (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁) (hτ : 0 ≤ τ)
    (hα : ∀ x : Cell, |α x| ≤ A₀)
    (hD : ∀ x : Cell, ‖scalarMomentum 0 (fun x => (α x : ℂ)) x‖ ≤ A₁)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    let β := transportedAxialProfile α ψ
    let hβ := transportedAxialProfile_continuous α ψ hs hψ
    let hsβ := transportedAxialProfile_periodicSmooth α ψ hs hψ
    let s : ℂ := (τ : ℂ)*Complex.I
    ‖smoothAxialCoupling 0 s β hβ hsβ‖ ≤ zeroAxialSchurBudget A₀ A₁ τ ∧
      ‖(smoothAxialCoupling 0 (conj s) β hβ hsβ).adjoint‖ ≤ zeroAxialSchurBudget A₀ A₁ τ := by
  intro β hβ hsβ s
  have hm : smoothAxialCouplingBudget 0 s β hβ hsβ ≤ zeroAxialSchurBudget A₀ A₁ τ :=
    (transportedAxialProfile_budget_le 0 s α hs hp hψ).trans
      (smoothAxialSupBudget_zero_le α hs h₀ h₁ hτ hα hD)
  exact ⟨(smoothAxialCoupling_opNorm_le 0 s β hβ hsβ).trans hm,
    (smoothAxialCoupling_conj_adjoint_opNorm_le 0 s β hβ hsβ).trans hm⟩

/-- On the central axial label the axial derivative vanishes. -/
theorem axialShiftedMomentum_eq_smul_on_zeroBand {u : formGraph 0} (hu : AxialBandSupported 0 u)
    (s : ℂ) : axialShiftedMomentum s u = s • formGraphValue 0 u := by
  have hgrad : formGraphGrad 0 0 u = 0 := norm_le_zero_iff.mp (by
    simpa only [Nat.cast_zero,mul_zero,zero_mul] using norm_axialGrad_le_of_band hu)
  rw [axialShiftedMomentum,hgrad,zero_add]

/-- The axial correction on two central vectors is multiplication by
the scalar square of the imaginary shift times the axial profile. -/
theorem zeroAxialBand_central_pairing (α : Cell → ℝ) (hα : Continuous α)
    (s : ℂ) {v u : formGraph 0} (hv : AxialBandSupported 0 v) (hu : AxialBandSupported 0 u) :
    inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) =
      inner ℂ (formGraphValue 0 v) ((s^2 • axialProfileMultiplier α hα) (formGraphValue 0 u)) := by
  simp only [axialShiftedMomentum_eq_smul_on_zeroBand hv,axialShiftedMomentum_eq_smul_on_zeroBand hu,
    inner_smul_left,map_smul,inner_smul_right,Complex.conj_conj,smul_apply,
    pow_two,mul_assoc]

/-- A height determined by the unscaled central gap and by common
derivative bounds makes the exact zero-mode Schur estimate strict. -/
theorem exists_zeroAxialSchur_small_height {A₀ A₁ g κ₁ : ℝ}
    (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁) (hg : 0 < g) (hκ : 0 < κ₁) :
    ∃ τ > 0, τ ≤ 1 ∧ A₀*τ^2+(zeroAxialSchurBudget A₀ A₁ τ)^2/(κ₁*τ) < g := by
  let K := A₀+(A₀+A₁)^2/κ₁
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let τ := min 1 (g/(2*(K+1)))
  have hDen : 0 < K+1 := by positivity
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hg (by positivity))
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτsq : τ^2 ≤ τ := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hτ₁ hτ.le
  have hSchur : A₀*τ^2+(zeroAxialSchurBudget A₀ A₁ τ)^2/(κ₁*τ) ≤ K*τ := calc
    _ ≤ A₀*τ+((A₀+A₁)*τ)^2/(κ₁*τ) :=
      add_le_add (mul_le_mul_of_nonneg_left hτsq h₀) (div_le_div_of_nonneg_right
        ((sq_le_sq₀ (zeroAxialSchurBudget_nonneg h₀ h₁ hτ.le) (by positivity)).mpr
          (zeroAxialSchurBudget_le_linear h₀ hτ.le hτ₁)) (by positivity))
    _ = K*τ := by
      dsimp only [K]
      field_simp [hκ.ne',hτ.ne']
  have hHalf : K*τ ≤ g/2 := calc
    _ ≤ (K+1)*τ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ.le
    _ ≤ (K+1)*(g/(2*(K+1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hDen.le
    _ = _ := by field_simp [hDen.ne']
  exact ⟨τ,hτ,hτ₁,hSchur.trans_lt (hHalf.trans_lt (by linarith))⟩

end PeriodicAcoustic.Class36
