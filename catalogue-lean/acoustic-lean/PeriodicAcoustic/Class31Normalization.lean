import PeriodicAcoustic.VariableScalarConductivity
import PeriodicAcoustic.PointwiseArrayEllipticity

/-! Scalar normalization of the optical alignment in Class 31. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class31

attribute [local instance] circleHaarMeasureSpace

def normalizeAlignedReference (B : Field) (θ : Cell → ℝ) : Field :=
  fun x i j => B x i j/θ x

theorem normalizeAlignedReference_column (B : Field) (θ : Cell → ℝ)
    (hθ : ∀ x, 0 < θ x) (e v : Phase)
    (hcol : ∀ x i, ∑ j, e j*B x i j = θ x*v i) :
    ∀ x i, ∑ j, e j*normalizeAlignedReference B θ x i j = v i := by
  intro x i
  simp only [normalizeAlignedReference,← mul_div_assoc,← Finset.sum_div,hcol]
  field_simp [(hθ x).ne']

theorem alignedReference_dot_pos (B : Field) (θ : Cell → ℝ)
    (hθ : ∀ x, 0 < θ x) (e v : Phase) (hv : v ≠ 0)
    (hcol : ∀ x i, ∑ j, e j*B x i j = θ x*v i)
    (hp : positiveField B) :
    0 < ∑ i, e i*v i := by
  have he : e ≠ 0 := by
    intro h
    apply hv
    funext i
    have hh := hcol 0 i
    simp only [h,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hh
    exact ((mul_eq_zero.mp hh.symm).resolve_left (hθ 0).ne')
  have hq := hp 0 e he
  have hEq : (∑ i,∑ j, B 0 i j*(e i*e j)) = θ 0 * ∑ i, e i*v i := by
    calc
      _ = ∑ i, e i*(∑ j, e j*B 0 i j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp_rw [hcol,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hEq] at hq
  exact pos_of_mul_pos_right hq (hθ 0).le

theorem alignmentWeight_smooth (B : Field) (θ : Cell → ℝ) (e v : Phase) (hv : v ≠ 0)
    (hB : ∀ i j, ContDiff ℝ ∞ (fun y : Phase => B (torusProjection y) i j))
    (hcol : ∀ x i, ∑ j, e j*B x i j = θ x*v i) :
    ContDiff ℝ ∞ (θ ∘ torusProjection) := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he : θ ∘ torusProjection = fun y => (∑ j, e j*B (torusProjection y) i j)/v i := by
    funext y
    simp only [Function.comp_apply,hcol,mul_div_cancel_right₀ _ hi]
  rw [he]
  exact (ContDiff.sum fun j _ => contDiff_const.mul (hB i j)).div_const _

theorem normalizeAlignedReference_invariantAt (B : Field) (θ : Cell → ℝ)
    (e v : Phase) (hv : v ≠ 0)
    (hcol : ∀ x i, ∑ j, e j*B x i j = θ x*v i)
    (r : Fin 3) (hinv : ∀ x (t : UnitAddCircle) i j, B (x+Pi.single r t) i j = B x i j) :
    ∀ x (t : UnitAddCircle) i j, normalizeAlignedReference B θ (x+Pi.single r t) i j =
      normalizeAlignedReference B θ x i j := by
  obtain ⟨l,hl⟩ : ∃ l, v l ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  intro x t i j
  have h := hcol (x+Pi.single r t) l
  simp only [hinv,hcol] at h
  have hθ := mul_right_cancel₀ hl h
  simp only [normalizeAlignedReference,hinv,hθ]

/-- The normalized tensor has a constant aligned column and absorbs the
positive weight into the existing smooth scalar congruence. The spectral
parameter and any bounded mass are accommodated by the same zero-order
operator. -/
theorem normalizeAlignedReference_scalar_congruence (B : Field) (θ : Cell → ℝ)
    (hθ : ∀ x, 0 < θ x) (e v : Phase) (hv : v ≠ 0)
    (hB : ∀ i j, ContDiff ℝ ∞ (fun y : Phase => B (torusProjection y) i j))
    (hBs : ∀ x i j, B x i j = B x j i) (hp : positiveField B)
    (hcol : ∀ x i, ∑ j, e j*B x i j = θ x*v i)
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    (∃ a > 0, RealElliptic (normalizeAlignedReference B θ) a) ∧
      ∃ W : CellL2 →L[ℂ] CellL2, ∀ k,
      PresentWithPotential (fun x i j => B x i j * (f x)^2) Q k E ↔
        PresentWithPotential (normalizeAlignedReference B θ) W k 0 := by
  let C := normalizeAlignedReference B θ
  let g (x : Cell) := f x * Real.sqrt (θ x)
  have hθs := alignmentWeight_smooth B θ e v hv hB hcol
  have hCg (i j : Fin 3) : ContDiff ℝ ∞ (fun y : Phase => C (torusProjection y) i j) :=
    (hB i j).div hθs fun y => (hθ (torusProjection y)).ne'
  have hC (i j : Fin 3) : SmoothPeriodicScalar (fun x => (C x i j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hCg i j)
  have hCc (i j : Fin 3) : Continuous (fun x => C x i j) :=
    Complex.continuous_re.comp (hC i j).continuous
  have hCs (x : Cell) (i j : Fin 3) : C x i j = C x j i := by simp [C,normalizeAlignedReference,hBs]
  have hCp : positiveField C := by
    intro x w hw
    simp only [C,normalizeAlignedReference,div_mul_eq_mul_div,← Finset.sum_div]
    exact div_pos (hp x w hw) (hθ x)
  have hgs : ContDiff ℝ ∞ (g ∘ torusProjection) :=
    hf.mul (hθs.sqrt fun y => (hθ (torusProjection y)).ne')
  have hg : SmoothPeriodicScalar (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hgs
  have hgp (x : Cell) : 0 < g x := mul_pos (hpos x) (Real.sqrt_pos.mpr (hθ x))
  have hgc : Continuous g := Complex.continuous_re.comp hg.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hgc.continuousOn
  let A : Field := fun x i j => B x i j*(f x)^2
  have he (x : Cell) (i j : Fin 3) : A x i j = C x i j*(g x)^2 := by
    simp only [A,C,normalizeAlignedReference,g,mul_pow,Real.sq_sqrt (hθ x).le]
    field_simp [(hθ x).ne']
  have hAc (i j : Fin 3) : Continuous (fun x => A x i j) := by
    simp only [he]
    exact (hCc i j).mul (hgc.pow 2)
  exact ⟨(positiveField_iff_uniform hCc).mp hCp,
    variableScalar_exists_potential_of_flux A C (continuous_boundedField hAc) (continuous_boundedField hCc)
      hCs g hg (hgp x₀) (Eventually.of_forall fun x => hmin (mem_univ x)) he _
      (smooth_scalarPhysicalFlux C g hC hg) (fun _ => EventuallyEq.rfl) Q E⟩

end PeriodicAcoustic.Class31
