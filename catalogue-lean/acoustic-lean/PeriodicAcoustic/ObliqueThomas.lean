import PeriodicAcoustic.ObliqueContraction

/-! Signed Fourier-sector comparison for constant, possibly irrational,
obliquity. The complex phase varies in all three coordinates. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

def obliqueThomasPhase (d : Phase) (τ : ℝ) : Fin 3 → ℂ :=
  fun j => ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)*(d j:ℂ)

private theorem projectedInner (r : ℤ) (x y : CellL2) :
    inner ℂ (axialL2Projection r x) y = inner ℂ (axialL2Projection r x) (axialL2Projection r y) := by
  exact ((congrArg (fun v : CellL2 => inner ℂ v y) (axialL2Projection_idempotent r x)).symm).trans
    (axialL2Projection_inner r _ _)

private theorem projectedPencil (A : Field) (hA : BoundedField A) (hi : AxiallyInvariant A)
    (r : ℤ) (z : Fin 3 → ℂ) (E : ℝ) (u : formGraph 0) :
    inner ℂ (axialProjection r u) (complexFormPencil A hA E z u) =
    inner ℂ (axialProjection r u) (complexFormPencil A hA E z (axialProjection r u)) := by
  let P := axialL2Projection r
  have hshift (j : Fin 3) (c : ℂ) :
      formGraphGrad 0 j (axialProjection r u) + c • formGraphValue 0 (axialProjection r u) =
        P (formGraphGrad 0 j u + c • formGraphValue 0 u) := by rw [axialProjection_grad,axialProjection_value,map_add,map_smul]
  simp only [inner_complexFormPencil]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hshift,hshift]
    dsimp only [P]
    rw [fieldEntryCLM_commutes_axial A hA hi]
    exact projectedInner r _ _
  · rw [axialProjection_value]
    exact congrArg (fun c : ℂ => (E:ℂ)*c) (projectedInner r _ _)


theorem obliqueSectorIm (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (d : Phase) (hs : ∀ x i j, A x i j = A x j i) (hp : AxialOblique A B d)
    (r : ℤ) (E τ : ℝ) (u : formGraph 0) :
    (inner ℂ (axialProjection r u) (complexFormPencil A hA E (obliqueThomasPhase d τ) u)).im =
      2*Real.pi*τ*(2*(r:ℝ)+1)*axialWeightedMass B (formGraphValue 0 (axialProjection r u)) := by
  rw [projectedPencil A hA hp.invariant]
  let w := axialProjection r u
  let v := formGraphValue 0 w
  let ω : ℝ := 2*Real.pi*r
  have hd : formGraphGrad 0 0 w = (ω:ℂ) • v := by
    simpa only [Pi.zero_apply,add_zero] using axialProjection_first_grad (0:Phase) r u
  have hdiff := complexFormPencil_diagonal_difference A hA E (obliqueThomasPhase d τ) w
  unfold obliqueThomasPhase at hdiff
  rw [oblique_mixed_sum A B hA hB hs d hp] at hdiff
  change _ = _ * inner ℂ (formGraphGrad 0 0 w) (fieldEntryCLM B hB 0 0 v) +
    _ * inner ℂ v (fieldEntryCLM B hB 0 0 (formGraphGrad 0 0 w)) + _ * inner ℂ v (fieldEntryCLM B hB 0 0 v) at hdiff
  simp only [hd,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_axialEntry] at hdiff
  have hr : (inner ℂ w (formPencil A hA E 0 w)).im = 0 := by
    have hh := (inner_conj_symm (formPencil A hA E 0 w) w).trans (Inertia.formPencil_symmetric A hA hs E 0 w w)
    have hij := congrArg Complex.im hh
    simp only [Complex.conj_im] at hij
    change - (inner ℂ w (formPencil A hA E 0 w)).im = (inner ℂ w (formPencil A hA E 0 w)).im at hij
    linarith
  change (inner ℂ w _).im = _ 
  have hdI := congrArg Complex.im hdiff
  rw [Complex.sub_im,hr,sub_zero] at hdI
  unfold obliqueThomasPhase
  rw [hdI]
  change _ = 2*Real.pi*τ*(2*(r:ℝ)+1)*axialWeightedMass B v
  simp only [ω,pow_two,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
    Complex.I_re,Complex.I_im]
  ring

/-- Imaginary comparison on every axial sector. The bounded perturbation
is allowed to mix all the sectors. -/
theorem axialOblique_sector_bound (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (d : Phase) (hs : ∀ x i j, A x i j = A x j i)
    (b : ℝ) (hb : 0 < b) (hp : AxialOblique A B d) (hlower : ∀ᵐ x : Cell, b ≤ B x 0 0) (W : CellL2 →L[ℂ] CellL2) (E τ : ℝ)
    (u : formGraph 0) (hu : complexPencilWithPotential A hA E W (obliqueThomasPhase d τ) u = 0) (r : ℤ) :
    (2*b*Real.pi*|τ|)*‖axialL2Projection r (formGraphValue 0 u)‖ ≤
      ‖axialL2Projection r (W (formGraphValue 0 u))‖ := by
  let f := formGraphValue 0 u
  let x := axialL2Projection r f
  let y := axialL2Projection r (W f)
  have he := inner_complexPencilWithPotential A hA E W (obliqueThomasPhase d τ) (axialProjection r u) u
  rw [hu,inner_zero_right] at he
  have him := congrArg Complex.im he
  rw [Complex.zero_im,Complex.add_im,obliqueSectorIm A B hA hB d hs hp,axialProjection_value,projectedInner] at him
  let μ := axialWeightedMass B x
  have hμ : b*‖x‖^2 ≤ μ := axialWeightedMass_ge B hB b hlower x
  have hμ0 : 0 ≤ μ := (mul_nonneg hb.le (sq_nonneg ‖x‖)).trans hμ
  change 0 = 2*Real.pi*τ*(2*(r:ℝ)+1)*μ + (inner ℂ x y).im at him
  have heq : 2*Real.pi*τ*(2*(r:ℝ)+1)*μ = -(inner ℂ x y).im := by linarith only [him]
  have h := congrArg abs heq
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_pos Real.pi_pos,abs_of_nonneg hμ0,abs_neg] at h
  have hoZ : (1 : ℤ) ≤ |2*r+1| := by
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have ho : (1 : ℝ) ≤ |2*(r:ℝ)+1| := by exact_mod_cast hoZ
  have hlow : (2*b*Real.pi*|τ|)*‖x‖^2 ≤ |(inner ℂ x y).im| := by
    rw [← h]
    have hc : 0 ≤ 2*Real.pi*|τ| := by positivity
    calc
      _ = (2*Real.pi*|τ|)*(b*‖x‖^2) := by ring
      _ ≤ (2*Real.pi*|τ|)*μ := mul_le_mul_of_nonneg_left hμ hc
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ho hc) hμ0
  have hh := hlow.trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm x y))
  by_cases hx : ‖x‖ = 0
  · change _ * ‖x‖ ≤ ‖y‖; rw [hx,mul_zero]; exact norm_nonneg _
  · have hpos := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    change _ * ‖x‖ ≤ ‖y‖
    apply le_of_mul_le_mul_left ?_ hpos
    nlinarith only [hh]

/-- Uniform sector control defeats every smaller bounded L² perturbation. -/
theorem axialObliqueThomas_injective (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (d : Phase) (hs : ∀ x i j, A x i j = A x j i)
    (b : ℝ) (hb : 0 < b) (hp : AxialOblique A B d) (hlower : ∀ᵐ x : Cell, b ≤ B x 0 0) (W : CellL2 →L[ℂ] CellL2) (E τ : ℝ)
    (hτ : ‖W‖ < 2*b*Real.pi*|τ|) : Function.Injective (complexPencilWithPotential A hA E W (obliqueThomasPhase d τ)) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  change complexPencilWithPotential A hA E W (obliqueThomasPhase d τ) u = 0 at hu
  let f := formGraphValue 0 u
  let C := 2*b*Real.pi*|τ|
  have hC : 0 ≤ C := (norm_nonneg W).trans hτ.le
  have he (r : ℤ) : C^2*‖axialL2Projection r f‖^2 ≤ ‖axialL2Projection r (W f)‖^2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)).mpr
      (axialOblique_sector_bound A B hA hB d hs b hb hp hlower W E τ u hu r)
  have hl := (axialL2Projection_norm_hasSum f).mul_left (C^2)
  have hr := axialL2Projection_norm_hasSum (W f)
  have htotal := hl.summable.tsum_le_tsum he hr.summable
  rw [hl.tsum_eq,hr.tsum_eq] at htotal
  rw [← mul_pow] at htotal
  have hnorm := (sq_le_sq₀ (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)).mp htotal
  apply formGraph_zero_of_value_zero 0 u
  change f = 0
  by_contra hn
  exact (not_lt_of_ge (hnorm.trans (W.le_opNorm f))) (mul_lt_mul_of_pos_right hτ (norm_pos_iff.mpr hn))

theorem axialOblique_omitted_in_open (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (d : Phase) (hs : ∀ x i j, A x i j = A x j i)
    (b a : ℝ) (hb : 0 < b) (hp : AxialOblique A B d) (hlower : ∀ᵐ x : Cell, b ≤ B x 0 0) (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential A W k E := by
  apply potential_omitted_in_open_of_witness A hA a ha hell W E _ U ho hne
  let τ := (‖W‖ + 1)/(2*b*Real.pi)
  have hτ : 0 < τ := div_pos (by positivity) (by positivity)
  have ht : ‖W‖ < 2*b*Real.pi*|τ| := by
    rw [abs_of_pos hτ,mul_comm,div_mul_cancel₀ _ (by positivity : 2*b*Real.pi ≠ 0)]
    linarith
  by_contra! h
  apply not_all_real_kernels_of_complex_witness A hA a ha hell E W (obliqueThomasPhase d τ)
    (axialObliqueThomas_injective A B hA hB d hs b hb hp hlower W E τ ht)
  exact fun k => (presentWithPotential_iff_real_pencil A hA W E k).mp (h k)


end PeriodicAcoustic

