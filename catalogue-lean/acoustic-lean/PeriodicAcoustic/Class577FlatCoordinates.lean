import PeriodicAcoustic.CoordinateScalarConductivity
import PeriodicAcoustic.RationalSchurMatrices

/-! The constant-coordinate direction of Class 577. A volume-preserving
Bloch chart transports the entire weak eigenspace, including multiplicity. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class577

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def eigenspace (A : Field) (hA : BoundedField A) (k : Phase) (E : ℝ) :
    Submodule ℂ (formGraph 0) := LinearMap.ker (formPencil A hA E k).toLinearMap

theorem mem_eigenspace_iff (A : Field) (hA : BoundedField A) (k : Phase) (E : ℝ) (u : formGraph 0) :
    u ∈ eigenspace A hA k E ↔ ∀ v : FormVector k,
      weakForm A v (fibreChart k u) = (E : ℂ) * inner ℂ v.val (fibreChart k u).val := by
  change formPencil A hA E k u = 0 ↔ _
  constructor
  · intro hu v
    obtain ⟨w,rfl⟩ := (fibreChart k).surjective v
    have he := inner_formPencil_physical A hA E k w u
    rw [hu,inner_zero_right,← chart_apply,← chart_apply,← chart_value k w,← chart_value k u] at he
    exact sub_eq_zero.mp he.symm
  · intro hu
    apply ext_inner_left ℂ
    intro w
    rw [inner_formPencil_physical,← chart_apply,← chart_apply,← chart_value k w,← chart_value k u,
      hu (fibreChart k w),sub_self,inner_zero_right]

private theorem unit_density_mass_pullback {F : Cell → Cell} {D A C : Field}
    (h : ConductivityChange F D A C (fun _ => 1) (fun _ => 1))
    {k : Phase} (P : FibreCoordinatePullback F D k k) (v u : formGraph k) :
    inner ℂ (formGraphValue k (P.map v)) (formGraphValue k (P.map u)) =
      inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  rw [L2.inner_def,L2.inner_def,h.integrate (fun y => inner ℂ (formGraphValue k v y) (formGraphValue k u y))]
  apply integral_congr_ae
  filter_upwards [P.value_ae v,P.value_ae u,P.phase_unit] with x hv hu hz
  simp only [hv,hu,RCLike.inner_apply,Complex.ofReal_one,one_mul,map_mul]
  rw [show P.phase x * formGraphValue k u (F x) * (conj (P.phase x) * conj (formGraphValue k v (F x))) =
      (conj (P.phase x) * P.phase x) * (formGraphValue k u (F x) * conj (formGraphValue k v (F x))) by ring]
  rw [hz,one_mul]

/-- Unit Jacobian transports the kernel at the same phase and energy via a
linear equivalence. Repeated energies retain their full multiplicity. -/
def eigenspaceEquiv {F : Cell → Cell} {D A C : Field}
    (h : ConductivityChange F D A C (fun _ => 1) (fun _ => 1))
    (hA : BoundedField A) (hC : BoundedField C) {k : Phase} (E : ℝ)
    (P : FibreCoordinatePullback F D k k) : eigenspace C hC k E ≃ₗ[ℂ] eigenspace A hA k E := by
  let T := ((formGraphShift 0 k).trans P.map).trans (formGraphShift k 0)
  have hT (u : formGraph 0) : fibreChart k (T u) = formGraphEquiv k (P.map (formGraphShift 0 k u)) := by
    rw [chart_apply]
    change formGraphEquiv k (formGraphShift 0 k (formGraphShift k 0 (P.map (formGraphShift 0 k u)))) = _
    simpa only [formGraphShift_symm] using congrArg (formGraphEquiv k)
      ((formGraphShift k 0).symm_apply_apply (P.map (formGraphShift 0 k u)))
  have hcompat (v u : formGraph 0) :
      (weakForm A (fibreChart k (T v)) (fibreChart k (T u)) =
        (E : ℂ) * inner ℂ (fibreChart k (T v)).val (fibreChart k (T u)).val) ↔
      weakForm C (fibreChart k v) (fibreChart k u) = (E : ℂ) * inner ℂ (fibreChart k v).val (fibreChart k u).val := by
    rw [hT,hT, h.weakForm_pullback]
    change (_ = (E : ℂ) * inner ℂ (formGraphValue k _) (formGraphValue k _)) ↔ _
    rw [unit_density_mass_pullback h P]
    rfl
  have hmem (u : formGraph 0) : T u ∈ eigenspace A hA k E ↔ u ∈ eigenspace C hC k E := by
    rw [mem_eigenspace_iff,mem_eigenspace_iff]
    constructor
    · intro hu v
      obtain ⟨w,rfl⟩ := (fibreChart k).surjective v
      exact (hcompat w u).mp (hu (fibreChart k (T w)))
    · intro hu v
      obtain ⟨w,rfl⟩ := ((fibreChart k).surjective.comp T.surjective) v
      exact (hcompat w u).mpr (hu (fibreChart k w))
  refine LinearEquiv.ofBijective ?_ ?_
  · exact (T.toLinearEquiv.toLinearMap.comp (eigenspace C hC k E).subtype).codRestrict _
      (fun u => (hmem u).mpr u.property)
  · constructor
    · intro u v huv
      exact Subtype.ext (T.injective (congrArg Subtype.val huv))
    · intro v
      obtain ⟨u,hu⟩ := T.surjective v.val
      exact ⟨⟨u,(hmem u).mp (by rw [hu]; exact v.property)⟩,Subtype.ext hu⟩

theorem constant_eigenspace_iff_coefficients (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (k : Phase) (E : ℝ) (u : formGraph 0) :
    u ∈ eigenspace (constantTensor B hB).field (constantTensor B hB).boundedField k E ↔
    ∀ n, constantModeEnergy B k n ≠ E → mFourierCoeff (formGraphValue 0 u) n = 0 := by
  rw [mem_eigenspace_iff]
  have htest (n : Index) := constantTensor_mode_test B hB k n (fibreChart k u)
  have hcoeff (n : Index) : inner ℂ (modeVector k n).val (fibreChart k u).val =
      mFourierCoeff (formGraphValue 0 u) n := by
    rw [chart_value]
    change inner ℂ (mFourierBasis n) (formGraphValue 0 u) = _
    rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
  constructor
  · intro hu n hn
    have hh := hu (modeVector k n)
    rw [htest,hcoeff] at hh
    by_contra hnon
    exact hn (Complex.ofReal_injective (mul_right_cancel₀ hnon hh))
  · intro hu
    apply weak_equation_of_mode_tests (constantTensor B hB).boundedField
    intro n
    rw [htest,hcoeff]
    by_cases hn : constantModeEnergy B k n = E
    · rw [hn]
    · rw [hu n hn,mul_zero,mul_zero]

/-- The weak eigenspace for a constant tensor is exactly the finite set
of free mode coefficients, viewed as a complex vector space. -/
def constant_eigenspaceEquiv (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (k : Phase) (E : ℝ) (S : Finset Index) (hS : ∀ n, n ∈ S ↔ constantModeEnergy B k n = E) :
    eigenspace (constantTensor B hB).field (constantTensor B hB).boundedField k E ≃ₗ[ℂ] (S → ℂ) := by
  let Y := eigenspace (constantTensor B hB).field (constantTensor B hB).boundedField k E
  let L : Y →ₗ[ℂ] (S → ℂ) := LinearMap.pi (fun n : S =>
    ((coefficientCLM n.val).comp (formGraphValue 0)).toLinearMap.comp Y.subtype)
  have hL (u : Y) : L u = finiteFourierCoefficients S u.val := by
    funext n
    exact coefficientCLM_apply _ _
  have hsupp (u : Y) : FourierGraphSupported S u.val := by
    intro n hn
    exact (constant_eigenspace_iff_coefficients B hB k E u.val).mp u.property n (hn ∘ (hS n).mpr)
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro u v h
    apply Subtype.ext
    simp only [hL] at h
    rw [← finiteGraphSynthesis_coefficients S (hsupp u),← finiteGraphSynthesis_coefficients S (hsupp v),h]
  · intro v
    let u := finiteGraphSynthesis S v
    have hu : u ∈ Y := (constant_eigenspace_iff_coefficients B hB k E u).mpr
      (fun n hn => finiteGraphSynthesis_supported S v n (hn ∘ (hS n).mp))
    refine ⟨⟨u,hu⟩,?_⟩
    rw [hL]
    funext n
    change mFourierCoeff (formGraphValue 0 (finiteGraphSynthesis S v)) n.val = v n
    rw [finiteGraphSynthesis_coeff,dite_eq_left n.property]

/-- Ellipticity makes every exact constant-coefficient energy shell
finite, including energies whose shell is empty. -/
theorem exists_constantEnergyShell (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (k : Phase) (E : ℝ) : ∃ S : Finset Index, ∀ n, n ∈ S ↔ constantModeEnergy B k n = E := by
  classical
  let w := (|E|+1)/a
  obtain ⟨K,hK⟩ := exists_exterior_floor k w (by dsimp [w]; positivity)
  refine ⟨(modeCube K).filter (fun n => constantModeEnergy B k n = E),fun n => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2,fun hn => ⟨?_,hn⟩⟩
  by_contra hnot
  have hmode : a * modeWeight k n ≤ constantModeEnergy B k n := by
    simpa only [modeWeight,constantModeEnergy,constantTensor_field] using hell 0 (momentum k n)
  have hbound : |E|+1 ≤ E := by
    calc
      |E|+1 = a*w := by dsimp only [w]; rw [mul_comm,div_mul_cancel₀ _ ha.ne']
      _ ≤ a * modeWeight k n := mul_le_mul_of_nonneg_left (hK n hnot) ha.le
      _ ≤ E := hn ▸ hmode
  linarith [le_abs_self E]

private theorem present_iff_eigenspace_nonzero (A : Field) (hA : BoundedField A) (k : Phase) (E : ℝ) :
    Present A k E ↔ ∃ u : eigenspace A hA k E, u ≠ 0 := by
  rw [present_iff_formPencil_kernel A hA E k]
  constructor
  · rintro ⟨u,hu,hker⟩
    exact ⟨⟨u,hker⟩,fun he => hu (congrArg Subtype.val he)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u.val,fun he => hu (Subtype.ext he),u.property⟩

theorem present_iff_constantMode_of_chart {F : Cell → Cell} {D A : Field} (hA : BoundedField A)
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (h : ConductivityChange F D A (constantTensor B hB).field (fun _ => 1) (fun _ => 1))
    {k : Phase} (P : FibreCoordinatePullback F D k k) (E : ℝ) :
    Present A k E ↔ ∃ n, constantModeEnergy B k n = E := by
  rw [← constantTensor_present_iff B hB k E,present_iff_eigenspace_nonzero A hA k E,
    present_iff_eigenspace_nonzero _ (constantTensor B hB).boundedField k E]
  let L := eigenspaceEquiv h hA (constantTensor B hB).boundedField E P
  exact ⟨fun ⟨u,hu⟩ => ⟨L.symm u,fun hz => hu (L.symm.injective (hz.trans L.symm.map_zero.symm))⟩,
    fun ⟨u,hu⟩ => ⟨L u,fun hz => hu (L.injective (hz.trans L.map_zero.symm))⟩⟩

/-- The explicit dimension of the transported eigenspace, in terms of a
finite shell carrying exactly the constant quadratic-energy labels. -/
theorem chart_eigenspace_finrank {F : Cell → Cell} {D A : Field} (hA : BoundedField A)
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (h : ConductivityChange F D A (constantTensor B hB).field (fun _ => 1) (fun _ => 1))
    {k : Phase} (P : FibreCoordinatePullback F D k k) (E : ℝ)
    (S : Finset Index) (hS : ∀ n, n ∈ S ↔ constantModeEnergy B k n = E) :
    Module.finrank ℂ (eigenspace A hA k E) = S.card := by
  let L := (eigenspaceEquiv h hA (constantTensor B hB).boundedField E P).symm.trans
    (constant_eigenspaceEquiv B hB k E S hS)
  rw [L.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]

private theorem inverse_map_of_lift {χ ψ : Fin 3 → Cell → ℝ}
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) :
    Function.LeftInverse (displacementMap ψ) (displacementMap χ) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,hl]

private theorem inverse_shift_of_lift {χ ψ : Fin 3 → Cell → ℝ}
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) (x : Cell) (i : Fin 3) :
    ψ i (displacementMap χ x) = -χ i x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends]
  have he := congrFun (hl y) i
  change y i + χ i (torusProjection y) + ψ i (torusProjection (displacementLift χ y)) = y i at he
  linarith

/-- The usual unit-Jacobian hypothesis constructs the physical Bloch
chart with no prior assumption on form-domain transport. -/
theorem smooth_unitJacobian_chart (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (hJac : ∀ x, displacementJacobian χ x = 1) (k : Phase) :
    Nonempty (FibreCoordinatePullback (displacementMap χ) (displacementMatrix χ) k k) := by
  have hJac' (y : Cell) : displacementJacobian ψ y = 1 := by
    let x := displacementMap ψ y
    have hb : displacementMap χ x = y := inverse_map_of_lift hr y
    simpa only [hJac,one_mul,hb] using inverse_displacement_jacobian hχ hψ hl x
  have bounded {η : Fin 3 → Cell → ℝ} (hη : SmoothDisplacement η) (hbij : Function.Bijective (displacementLift η))
      (hJ : ∀ x, displacementJacobian η x = 1) : BoundedChartMap (displacementMap η) := by
    exact BoundedChartMap.of_integral_substitution _ hη.map_continuous.measurable _
      (hη.jacobian_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      1 one_pos (Filter.Eventually.of_forall fun x => (hJ x).ge) (hη.integral_substitution hbij)
  exact exists_fibreCoordinatePullback_of_bounded_displacements k χ ψ hχ.complex_coord hψ.complex_coord
    (displacementMatrix χ) (displacementMatrix ψ) (continuous_boundedField hχ.matrix_continuous)
    (continuous_boundedField hψ.matrix_continuous) hχ.matrix_complex hψ.matrix_complex
    (bounded hχ ⟨hl.injective,hr.surjective⟩ hJac) (bounded hψ ⟨hr.injective,hl.surjective⟩ hJac')
    (inverse_map_of_lift hl) (inverse_map_of_lift hr) (inverse_shift_of_lift hl)

/-- The exact Bloch spectrum with multiplicity after an ordinary-mass
flattening. The matrix equality is (DF A DF^{\mathsf T}=B). -/
theorem smooth_unitJacobian_flattened_spectrum (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (hJac : ∀ x, displacementJacobian χ x = 1)
    (A : Field) (hA : BoundedField A) (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (htransform : ∀ x i j, B i j = ∑ p, ∑ r,
      displacementMatrix χ x i p * A x p r * displacementMatrix χ x j r) (k : Phase) (E : ℝ) :
    (Present A k E ↔ ∃ n, constantModeEnergy B k n = E) ∧
    ∃ S : Finset Index, (∀ n, n ∈ S ↔ constantModeEnergy B k n = E) ∧
      Module.finrank ℂ (eigenspace A hA k E) = S.card := by
  have hChart : ConductivityChange (displacementMap χ) (displacementMatrix χ) A
      (constantTensor B hB).field (fun _ => 1) (fun _ => 1) := by
    refine ⟨fun g => ?_,Filter.Eventually.of_forall (fun _ => one_mul _),Filter.Eventually.of_forall ?_⟩
    · simpa only [hJac] using hχ.integral_substitution ⟨hl.injective,hr.surjective⟩ g
    · intro x i j
      simpa only [one_mul,constantTensor_field] using htransform x i j
  obtain ⟨P⟩ := smooth_unitJacobian_chart χ ψ hχ hψ hl hr hJac k
  obtain ⟨S,hS⟩ := exists_constantEnergyShell B hB a ha hell k E
  exact ⟨present_iff_constantMode_of_chart hA B hB hChart P E,
    S,hS,chart_eigenspace_finrank hA B hB hChart P E S hS⟩

end PeriodicAcoustic.Class577
