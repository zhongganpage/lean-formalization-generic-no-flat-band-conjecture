import PeriodicAcoustic.PhysicalAnalyticPersistence

/-! Coercivity and invertibility of the high-frequency compression on the
fixed graph. A real graph shift transfers a scalar quadratic-form estimate;
its inverse norm controls the change in the coercivity constant. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Strict real-part coercivity suffices for invertibility on a complex Hilbert space. -/
theorem ComplexCoercive.isUnit_operator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {c : ℝ}
    (h : ComplexCoercive T c) (hc : 0 < c) : IsUnit T :=
  ⟨(h.equiv hc).toUnit, rfl⟩

private theorem graph_shift_lower_estimate {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (J : X ≃L[ℂ] Y) (c : ℝ) (hc : 0 < c)
    (u : X) :
    (c / (1 + ‖J.symm.toContinuousLinearMap‖)^2) * ‖u‖^2 ≤ c * ‖J u‖^2 := by
  let b := 1 + ‖J.symm.toContinuousLinearMap‖
  have hb : 0 < b := by dsimp [b]; positivity
  have h : ‖u‖ ≤ b * ‖J u‖ := calc
    ‖u‖ = ‖J.symm (J u)‖ := congrArg norm (J.symm_apply_apply u).symm
    _ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖J u‖ := J.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ b * ‖J u‖ := mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (norm_nonneg _)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb.le (norm_nonneg _))).mpr h
  rw [mul_pow] at hsq
  calc
    _ ≤ c / b^2 * (b^2 * ‖J u‖^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by field_simp

/-- The shift changes the coercivity floor by a factor depending only on
the real phase. -/
def fixedExteriorCoercivityFloor (k : Phase) (c : ℝ) : ℝ :=
  c / (1 + ‖(formGraphShift 0 k).symm.toContinuousLinearMap‖)^2

theorem fixedExteriorCoercivityFloor_pos (k : Phase) {c : ℝ} (hc : 0 < c) :
    0 < fixedExteriorCoercivityFloor k c := by
  unfold fixedExteriorCoercivityFloor
  positivity

/-- Compression of the fixed-domain real-phase Bloch pencil to the exterior. -/
def fixedExteriorCompression (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase)
    (S : Finset Index) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  (exteriorGraph 0 S).orthogonalProjectionOnto.comp ((formPencil A hA E k).comp (exteriorGraph 0 S).subtypeL)

private theorem fixedExteriorCompression_inner (A : Field) (hA : BoundedField A) (E : ℝ)
    (k : Phase) (S : Finset Index) (u : exteriorGraph 0 S) :
    inner ℂ u (fixedExteriorCompression A hA E k S u) =
      inner ℂ u.1 (formPencil A hA E k u.1) :=
  (exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left u _

private theorem graph_norm_sq_energy (k : Phase) (v : formGraph k) :
    ‖v‖^2 = ‖(formGraphEquiv k v).val‖^2 + kinetic k (mFourierCoeff (formGraphEquiv k v).val) := by
  let f := formGraphEquiv k v
  rw [formGraph_norm_sq]
  have hp := gradient_parseval k f.val f.grad f.grad_coeff
  congr 1
  change (∑ i, ‖f.grad i‖^2) = kinetic k (mFourierCoeff f.val)
  rw [kinetic, hp.tsum_eq]
  exact Finset.sum_congr rfl fun i _ => (mass_eq_norm (f.grad i)).symm.trans (mass_fourierCoeff (f.grad i))

private theorem fixed_graph_real_form (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase)
    (u : formGraph 0) :
    (inner ℂ u (formPencil A hA E k u)).re =
      (weakForm A (formGraphEquiv k (formGraphShift 0 k u))
        (formGraphEquiv k (formGraphShift 0 k u))).re -
      E * ‖(formGraphEquiv k (formGraphShift 0 k u)).val‖^2 := by
  rw [inner_formPencil_physical, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hinner : (inner ℂ (formGraphValue 0 u) (formGraphValue 0 u)).re = ‖formGraphValue 0 u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hx : (formGraphEquiv k (formGraphShift 0 k u)).val = formGraphValue 0 u := formGraphValue_shift 0 k u
  rw [hinner, hx]

private theorem shifted_exterior_energy_bound (A : Field) (hA : BoundedField A) {a E w c : ℝ}
    (hell : RealElliptic A a) (k : Phase) (S : Finset Index) (hw : ∀ n ∉ S, w ≤ modeWeight k n)
    (hca : c ≤ a) (hcE : E+c ≤ (a-c)*w) (u : exteriorGraph 0 S) :
    c * ‖formGraphShift 0 k u.1‖^2 ≤ (inner ℂ u (fixedExteriorCompression A hA E k S u)).re := by
  rw [fixedExteriorCompression_inner, fixed_graph_real_form, graph_norm_sq_energy]
  apply exterior_graph_coercivity hA hell S hw hca hcE
  exact (mem_exteriorGraph k S _).mp (exteriorGraphShift 0 k S u).property

/-- A prescribed coercivity floor on the original graph. Its formula is
independent of the material, the energy, and the Fourier cutoff. -/
theorem fixedExteriorCompression_coercive_floor (A : Field) (hA : BoundedField A) {a E w c : ℝ}
    (hell : RealElliptic A a) (k : Phase) (S : Finset Index) (hw : ∀ n ∉ S, w ≤ modeWeight k n)
    (hc : 0 < c) (hca : c ≤ a) (hcE : E+c ≤ (a-c)*w) :
    ComplexCoercive (H := exteriorGraph 0 S) (fixedExteriorCompression A hA E k S)
      (fixedExteriorCoercivityFloor k c) :=
  fun u => (graph_shift_lower_estimate (formGraphShift 0 k) c hc u.1).trans
    (shifted_exterior_energy_bound A hA hell k S hw hca hcE u)

/-- Coercivity on the original phase-zero graph, with the low modes removed. -/
theorem fixedExteriorCompression_coercive (A : Field) (hA : BoundedField A) {a E w c : ℝ}
    (hell : RealElliptic A a) (k : Phase) (S : Finset Index) (hw : ∀ n ∉ S, w ≤ modeWeight k n)
    (hc : 0 < c) (hca : c ≤ a) (hcE : E+c ≤ (a-c)*w) :
    ∃ d : ℝ, 0 < d ∧ ComplexCoercive (H := exteriorGraph 0 S) (fixedExteriorCompression A hA E k S) d :=
  ⟨fixedExteriorCoercivityFloor k c, fixedExteriorCoercivityFloor_pos k hc,
    fixedExteriorCompression_coercive_floor A hA hell k S hw hc hca hcE⟩

/-- For every real phase and energy, some Fourier cube has invertible
exterior compression on the fixed graph used to form the Schur determinant. -/
theorem exists_isUnit_fixedExteriorCompression (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k : Phase) :
    ∃ K : ℕ, IsUnit (fixedExteriorCompression A hA E k (modeCube K)) := by
  let w := (|E|+1)/a
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hwE : E < a*w := by
    have hh : a*w = |E|+1 := by dsimp [w]; field_simp
    rw [hh]; linarith [le_abs_self E]
  obtain ⟨K, hK⟩ := exists_exterior_floor k w hw₀
  let c := exteriorCoercivityConstant a E w
  have hc : 0 < c := exteriorCoercivityConstant_pos ha hw₀ hwE
  obtain ⟨hca,hcE⟩ := (le_exteriorCoercivityConstant_iff hw₀).mp (le_refl c)
  obtain ⟨d, hd, h⟩ := fixedExteriorCompression_coercive A hA hell k (modeCube K) hK hc hca hcE
  exact ⟨K, h.isUnit_operator hd⟩

end PeriodicAcoustic
