import PeriodicAcoustic.Class37CentralAxialSplit
import PeriodicAcoustic.Class43ShiftedSectors

/-! Finite axial Fourier degree bounds both axial off-block operators on
physical L² while allowing infinitely many transverse Fourier modes. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem l2_ext {f g : CellL2} (heq : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using heq n

/-- The axial hopping width, with no constraint on the transverse
frequency of each coefficient. -/
def AxialProfileDegree (M : ℕ) (α : Cell → ℝ) : Prop :=
  ∀ n : Index, (M : ℤ) < |n 0| → axialProfileCoeff α n = 0

def AxialL2BandSupported (N : ℕ) (f : CellL2) : Prop :=
  ∀ n : Index, (N : ℤ) < |n 0| → mFourierCoeff f n = 0

private theorem axialProfileMultiplier_coeff_hasSum (α : Cell → ℝ) (hα : Continuous α)
    (f : CellL2) (m : Index) :
    HasSum (fun n : Index => mFourierCoeff f n * axialProfileCoeff α (m-n))
      (mFourierCoeff (axialProfileMultiplier α hα f) m) := by
  let L := (coefficientCLM m).comp (axialProfileMultiplier α hα)
  have h := L.hasSum ((mFourierBasis (d := Fin 3)).hasSum_repr f)
  rw [show L f = mFourierCoeff (axialProfileMultiplier α hα f) m from coefficientCLM_apply _ _] at h
  apply h.congr_fun
  intro n
  rw [map_smul,mFourierBasis_repr]
  simp only [L,ContinuousLinearMap.comp_apply,coefficientCLM_apply,smul_eq_mul]
  congr 1
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply,inner_axialProfileMultiplier_modes]

/-- The actual multiplication operator enlarges the first Fourier label
by at most the axial degree even when angular support is infinite. -/
theorem axialProfileMultiplier_band {N M : ℕ} {α : Cell → ℝ} (hα : Continuous α)
    (hdegree : AxialProfileDegree M α) {f : CellL2} (hf : AxialL2BandSupported N f) :
    AxialL2BandSupported (N+M) (axialProfileMultiplier α hα f) := by
  intro m hm
  have hz (n : Index) : mFourierCoeff f n * axialProfileCoeff α (m-n) = 0 := by
    by_cases hn : (N : ℤ) < |n 0|
    · rw [hf n hn,zero_mul]
    · have hshift : (M : ℤ) < |(m-n) 0| := by
        have ht := abs_add_le (m 0-n 0) (n 0)
        rw [sub_add_cancel] at ht
        simp only [Pi.sub_apply]
        push_cast at hm
        omega
      rw [hdegree (m-n) hshift,mul_zero]
  have he := (axialProfileMultiplier_coeff_hasSum α hα f m).tsum_eq
  simpa only [hz,tsum_zero] using he.symm

private theorem axialShiftedMomentum_coeff (s : ℂ) (u : formGraph 0) (n : Index) :
    mFourierCoeff (axialShiftedMomentum s u) n =
      ((axialMomentum n : ℂ)+s)*mFourierCoeff (formGraphValue 0 u) n := by
  rw [← coefficientCLM_apply n (axialShiftedMomentum s u)]
  unfold axialShiftedMomentum
  rw [map_add,map_smul]
  simp only [coefficientCLM_apply,smul_eq_mul]
  rw [show mFourierCoeff (formGraphGrad 0 0 u) n =
      (momentum 0 n 0 : ℂ)*mFourierCoeff (formGraphValue 0 u) n from
    (mem_formGraph 0 _).mp u.property 0 n]
  simp [momentum,axialMomentum,add_mul]

theorem axialShiftedMomentum_band {N : ℕ} {u : formGraph 0} (hu : AxialBandSupported N u) (s : ℂ) :
    AxialL2BandSupported N (axialShiftedMomentum s u) := by
  intro n hn
  rw [axialShiftedMomentum_coeff,hu n hn,mul_zero]

/-- Shifted axial momentum followed by the fixed finite axial cutoff,
as a bounded operator on physical L². -/
def bandAxialMomentum (N : ℕ) (s : ℂ) : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (((2*Real.pi*(r : ℝ) : ℝ) : ℂ)+s) • axialL2Projection r

theorem bandAxialMomentum_coeff (N : ℕ) (s : ℂ) (f : CellL2) (n : Index) :
    mFourierCoeff (bandAxialMomentum N s f) n =
      if |n 0| ≤ (N : ℤ) then ((axialMomentum n : ℂ)+s)*mFourierCoeff f n else 0 := by
  rw [← coefficientCLM_apply n (bandAxialMomentum N s f)]
  simp only [bandAxialMomentum,sum_apply,smul_apply,
    map_sum,map_smul,coefficientCLM_apply,axialL2Projection_coeff,smul_eq_mul,mul_ite,mul_zero]
  by_cases hn : |n 0| ≤ (N : ℤ)
  · have hmem : n 0 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hn)
    rw [ite_eq_left hn,Finset.sum_eq_single_of_mem (n 0) hmem]
    · simp [axialMomentum]
    · intro r _ hr
      simp [Ne.symm hr]
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro r hr
    have he : n 0 ≠ r := fun h => hn (abs_le.mpr (Finset.mem_Icc.mp (h.symm ▸ hr)))
    simp [he]

private theorem norm_axialMomentum_le_of_label {n : Index} {N : ℕ} {s : ℂ}
    (hn : |n 0| ≤ (N : ℤ)) : ‖(axialMomentum n : ℂ)+s‖ ≤ 2*Real.pi*N+‖s‖ := by
  have hcast : |(n 0 : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ 2*Real.pi := by positivity
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  rw [Complex.norm_real, Real.norm_eq_abs, axialMomentum, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left hcast hp

theorem bandAxialMomentum_opNorm_le (N : ℕ) (s : ℂ) :
    ‖bandAxialMomentum N s‖ ≤ 2*Real.pi*N+‖s‖ := by
  let A := bandAxialMomentum N s
  let B : ℝ := 2*Real.pi*N+‖s‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply A.opNorm_le_bound hB
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg f))).mp
  rw [mul_pow,← mass_eq_norm,← mass_eq_norm f,mass,mass,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hasSum_sq_mFourierCoeff _).summable
    ((hasSum_sq_mFourierCoeff f).summable.mul_left (B^2))
  intro n
  change ‖mFourierCoeff (bandAxialMomentum N s f) n‖^2 ≤ B^2*‖mFourierCoeff f n‖^2
  rw [bandAxialMomentum_coeff]
  by_cases hn : |n 0| ≤ (N : ℤ)
  · rw [ite_eq_left hn,norm_mul,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (norm_axialMomentum_le_of_label hn)
  · rw [ite_eq_right hn,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

theorem bandAxialMomentum_eq_shifted_of_support {N : ℕ} {u : formGraph 0}
    (hu : AxialBandSupported N u) (s : ℂ) :
    bandAxialMomentum N s (formGraphValue 0 u) = axialShiftedMomentum s u := by
  apply l2_ext
  intro n
  rw [bandAxialMomentum_coeff,axialShiftedMomentum_coeff]
  by_cases hn : |n 0| ≤ (N : ℤ)
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn,hu n (lt_of_not_ge hn),mul_zero]

private theorem inner_eq_fourierSum (f g : CellL2) :
    inner ℂ f g = ∑' n, conj (mFourierCoeff f n)*mFourierCoeff g n := by
  let e := (mFourierBasis (d := Fin 3)).repr
  rw [← e.inner_map_map,lp.inner_eq_tsum]
  simp only [e,mFourierBasis_repr,RCLike.inner_apply,mul_comm]

theorem bandAxialMomentum_inner_eq_shifted_of_band {N : ℕ} (s : ℂ) (v : formGraph 0)
    {g : CellL2} (hg : AxialL2BandSupported N g) :
    inner ℂ (bandAxialMomentum N s (formGraphValue 0 v)) g = inner ℂ (axialShiftedMomentum s v) g := by
  rw [inner_eq_fourierSum,inner_eq_fourierSum]
  apply tsum_congr
  intro n
  rw [axialShiftedMomentum_coeff,bandAxialMomentum_coeff]
  by_cases hn : |n 0| ≤ (N : ℤ)
  · rw [ite_eq_left hn]
  · rw [hg n (lt_of_not_ge hn),mul_zero,mul_zero]

/-- The bounded operator representing the axial contribution on a pair
of finite axial bands. -/
def axialBandCoupling (N K : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α) : CellL2 →L[ℂ] CellL2 :=
  (bandAxialMomentum K (conj s)).adjoint.comp
    ((axialProfileMultiplier α hα).comp (bandAxialMomentum N s))

theorem axialBandCoupling_opNorm_le (N K : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α) :
    ‖axialBandCoupling N K s α hα‖ ≤
      ‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)*(2*Real.pi*K+‖s‖) := by
  have hK : ‖(bandAxialMomentum K (conj s)).adjoint‖ ≤ 2*Real.pi*K+‖s‖ := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [Complex.norm_conj] using bandAxialMomentum_opNorm_le K (conj s)
  have hsecond := ((axialProfileMultiplier α hα).opNorm_comp_le (bandAxialMomentum N s)).trans
    (mul_le_mul_of_nonneg_left (bandAxialMomentum_opNorm_le N s) (norm_nonneg _))
  unfold axialBandCoupling
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  calc
    _ ≤ (2*Real.pi*K+‖s‖)*(‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)) :=
      mul_le_mul hK hsecond (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Physical central input, arbitrary test vector. The widened output
band is exact, so the same bounded operator represents the whole column. -/
theorem axialBandCoupling_from_center_pairing {N M : ℕ} (s : ℂ)
    {α : Cell → ℝ} (hα : Continuous α) (hdegree : AxialProfileDegree M α)
    {u : formGraph 0} (hu : AxialBandSupported N u) (v : formGraph 0) :
    inner ℂ (formGraphValue 0 v) (axialBandCoupling N (N+M) s α hα (formGraphValue 0 u)) =
      inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) := by
  unfold axialBandCoupling
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rw [bandAxialMomentum_eq_shifted_of_support hu]
  exact bandAxialMomentum_inner_eq_shifted_of_band _ v
    (axialProfileMultiplier_band hα hdegree (axialShiftedMomentum_band hu s))

private theorem axialProfileMultiplier_inner_swap (α : Cell → ℝ) (hα : Continuous α) (f g : CellL2) :
    inner ℂ (axialProfileMultiplier α hα f) g = inner ℂ f (axialProfileMultiplier α hα g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 g] with x hf hg
  change inner ℂ ((axialProfileMultiplier α hα f) x) (g x) = inner ℂ (f x) ((axialProfileMultiplier α hα g) x)
  change (axialProfileMultiplier α hα f) x = (α x : ℂ)*f x at hf
  change (axialProfileMultiplier α hα g) x = (α x : ℂ)*g x at hg
  rw [hf,hg]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- The opposite block is the adjoint of the central-input block at the
conjugate linked phase, with the same physical norm bound. -/
theorem axialBandCoupling_to_center_pairing {N M : ℕ} (s : ℂ)
    {α : Cell → ℝ} (hα : Continuous α) (hdegree : AxialProfileDegree M α)
    {v : formGraph 0} (hv : AxialBandSupported N v) (u : formGraph 0) :
    inner ℂ (formGraphValue 0 v) ((axialBandCoupling N (N+M) (conj s) α hα).adjoint (formGraphValue 0 u)) =
      inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) := by
  rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_left,
    axialBandCoupling_from_center_pairing (conj s) hα hdegree hv u,Complex.conj_conj,inner_conj_symm,
    axialProfileMultiplier_inner_swap]

/-- Orthogonal Fourier projection retaining the full angular form
domain on every axial label of the central band. -/
def axialBandGraphProjection (N : ℕ) : formGraph 0 →L[ℂ] formGraph 0 :=
  ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), axialProjection r

theorem axialBandGraphProjection_value_coeff (N : ℕ) (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (axialBandGraphProjection N u)) n =
      if |n 0| ≤ (N : ℤ) then mFourierCoeff (formGraphValue 0 u) n else 0 := by
  rw [← coefficientCLM_apply n]
  simp only [axialBandGraphProjection,sum_apply,map_sum,coefficientCLM_apply,axialProjection_value_coeff]
  by_cases hn : |n 0| ≤ (N : ℤ)
  · have hmem : n 0 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hn)
    rw [ite_eq_left hn,Finset.sum_eq_single_of_mem (n 0) hmem]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro r hr
    have he : n 0 ≠ r := fun h => hn (abs_le.mpr (Finset.mem_Icc.mp (h.symm ▸ hr)))
    simp [he]

private theorem graph_value_injective : Function.Injective (formGraphValue 0) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,huv,sub_self]

theorem axialBandGraphProjection_fixed_iff (N : ℕ) (u : formGraph 0) :
    axialBandGraphProjection N u = u ↔ AxialBandSupported N u := by
  constructor
  · intro hu n hn
    have he := axialBandGraphProjection_value_coeff N u n
    rw [hu,ite_eq_right (not_le.mpr hn)] at he
    exact he
  · intro hu
    apply graph_value_injective
    apply l2_ext
    intro n
    rw [axialBandGraphProjection_value_coeff]
    by_cases hn : |n 0| ≤ (N : ℤ)
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn,hu n (lt_of_not_ge hn)]

theorem axialBandGraphProjection_idempotent (N : ℕ) (u : formGraph 0) :
    axialBandGraphProjection N (axialBandGraphProjection N u) = axialBandGraphProjection N u := by
  apply (axialBandGraphProjection_fixed_iff N _).mpr
  intro n hn
  rw [axialBandGraphProjection_value_coeff,ite_eq_right (not_le.mpr hn)]

theorem axialBandGraphProjection_value_norm_le (N : ℕ) (u : formGraph 0) :
    ‖formGraphValue 0 (axialBandGraphProjection N u)‖ ≤ ‖formGraphValue 0 u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← mass_eq_norm,← mass_eq_norm (formGraphValue 0 u),mass,mass]
  apply Summable.tsum_le_tsum _ (hasSum_sq_mFourierCoeff _).summable (hasSum_sq_mFourierCoeff _).summable
  intro n
  rw [axialBandGraphProjection_value_coeff]
  by_cases hn : |n 0| ≤ (N : ℤ)
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

private theorem shiftedFormGrad_axialProjection (k : Phase) (r : ℤ) (j : Fin 3) (u : formGraph 0) :
    shiftedFormGrad k j (axialProjection r u) = axialL2Projection r (shiftedFormGrad k j u) := by
  simp only [shiftedFormGrad,add_apply,smul_apply,
    axialProjection_grad,axialProjection_value,map_add,map_smul]

private theorem transverseReference_axiallyInvariant (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) : AxiallyInvariant (stationaryField 0 G c) := by
  intro t
  apply Filter.Eventually.of_forall
  intro x i j
  have ht : transversePoint (x+Pi.single 0 t) = transversePoint x := by
    funext l
    simp [transversePoint]
  simp only [stationaryField,ht,Pi.zero_apply]

/-- The real transverse reference reduces each individual axial label. -/
theorem transverseReference_axialProjection_pairing
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (k : Phase)
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (r : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection r v) (formPencil (stationaryField 0 G c) hB E k u) =
      inner ℂ v (formPencil (stationaryField 0 G c) hB E k (axialProjection r u)) := by
  rw [inner_formPencil,inner_formPencil]
  simp only [shiftedFormGrad_axialProjection,axialProjection_value,axialL2Projection_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [fieldEntryCLM_commutes_axial (stationaryField 0 G c) hB (transverseReference_axiallyInvariant G c)]

/-- The real transverse part reduces the entire central band, so no
bounded cross term from the angular operator needs to be estimated. -/
theorem transverseReference_axialBandProjection_pairing
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (k : Phase)
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (N : ℕ) (v u : formGraph 0) :
    inner ℂ (axialBandGraphProjection N v) (formPencil (stationaryField 0 G c) hB E k u) =
      inner ℂ v (formPencil (stationaryField 0 G c) hB E k (axialBandGraphProjection N u)) := by
  simp only [axialBandGraphProjection,sum_apply,map_sum,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun r _ => transverseReference_axialProjection_pairing G c k hB E r v u

/-- The complete linked weak pencil on two central vectors equals the
real transverse compression plus its bounded central perturbation. -/
theorem stationaryField_linkedPencil_center_pairing
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {N : ℕ} {v u : formGraph 0}
    (hv : axialBandGraphProjection N v = v) (hu : axialBandGraphProjection N u = u) :
    inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ v (formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0) u) +
      inner ℂ (formGraphValue 0 v) (axialBandCoupling N N s α hα (formGraphValue 0 u)) := by
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s v u]
  unfold axialBandCoupling
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rw [bandAxialMomentum_eq_shifted_of_support ((axialBandGraphProjection_fixed_iff N u).mp hu),
    bandAxialMomentum_eq_shifted_of_support ((axialBandGraphProjection_fixed_iff N v).mp hv)]

/-- The center-to-exterior block of the complete physical linked pencil,
represented by the bounded operator with widened output band. -/
theorem stationaryField_linkedPencil_from_center_pairing
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {N M : ℕ} (hdegree : AxialProfileDegree M α) {v u : formGraph 0}
    (hv : axialBandGraphProjection N v = 0) (hu : axialBandGraphProjection N u = u) :
    inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) (axialBandCoupling N (N+M) s α hα (formGraphValue 0 u)) := by
  have hcross := transverseReference_axialBandProjection_pairing G c (linkedPhase b c 0) hB E N v u
  rw [hv,hu,inner_zero_left] at hcross
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s v u,← hcross,zero_add]
  exact (axialBandCoupling_from_center_pairing s hα hdegree
    ((axialBandGraphProjection_fixed_iff N u).mp hu) v).symm

/-- The exterior-to-center block, with bounded operator given by the
adjoint of the conjugate-phase center column. -/
theorem stationaryField_linkedPencil_to_center_pairing
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {N M : ℕ} (hdegree : AxialProfileDegree M α) {v u : formGraph 0}
    (hv : axialBandGraphProjection N v = v) (hu : axialBandGraphProjection N u = 0) :
    inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) ((axialBandCoupling N (N+M) (conj s) α hα).adjoint (formGraphValue 0 u)) := by
  have hcross := transverseReference_axialBandProjection_pairing G c (linkedPhase b c 0) hB E N v u
  rw [hv,hu,map_zero,inner_zero_right] at hcross
  rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s v u,hcross,zero_add]
  exact (axialBandCoupling_to_center_pairing s hα hdegree
    ((axialBandGraphProjection_fixed_iff N v).mp hv) u).symm

end PeriodicAcoustic.Class37
