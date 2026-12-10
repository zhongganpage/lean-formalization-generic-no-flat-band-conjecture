import PeriodicAcoustic.Class43FibreSpectralShellCommute
import PeriodicAcoustic.Class37LayeredOpticalChart
import PeriodicAcoustic.PassiveMeanPotential

/-! The first transverse Fourier channel reduces the physical fibre of
a layered tensor and commutes with its actual spectral shell. -/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private def firstChannelDirection : Index := Pi.single 1 1

private theorem modeMark_firstChannelDirection (n : Index) :
    modeMark firstChannelDirection n = n 1 := by
  simp [modeMark,firstChannelDirection,Pi.single_apply]

private theorem firstChannel_ext {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

/-- Orthogonal Fourier projection onto the first transverse label. -/
def firstChannelL2Projection (r : ℤ) : CellL2 →L[ℂ] CellL2 :=
  directionL2Projection firstChannelDirection r

theorem firstChannelL2Projection_coeff (r : ℤ) (u : CellL2) (n : Index) :
    mFourierCoeff (firstChannelL2Projection r u) n =
      if n 1 = r then mFourierCoeff u n else 0 := by
  rw [firstChannelL2Projection,directionL2Projection_coeff,modeMark_firstChannelDirection]

theorem firstChannelL2Projection_inner (r : ℤ) (u v : CellL2) :
    inner ℂ (firstChannelL2Projection r u) v = inner ℂ u (firstChannelL2Projection r v) :=
  directionL2Projection_inner firstChannelDirection r u v

theorem firstChannelL2Projection_eq_self_iff (r : ℤ) (u : CellL2) :
    firstChannelL2Projection r u = u ↔ ∀ n, n 1 ≠ r → mFourierCoeff u n = 0 := by
  constructor
  · intro h n hn
    simpa only [h,ite_eq_right hn] using firstChannelL2Projection_coeff r u n
  · intro h
    apply firstChannel_ext
    intro n
    by_cases hn : n 1 = r <;> simp [firstChannelL2Projection_coeff,hn,h]

theorem firstChannelL2Projection_idempotent (r : ℤ) (u : CellL2) :
    firstChannelL2Projection r (firstChannelL2Projection r u) = firstChannelL2Projection r u := by
  apply (firstChannelL2Projection_eq_self_iff _ _).mpr
  intro n hn
  simp [firstChannelL2Projection_coeff,hn]

theorem firstChannelL2Projection_norm_le (r : ℤ) (u : CellL2) :
    ‖firstChannelL2Projection r u‖ ≤ ‖u‖ := by
  let p := firstChannelL2Projection r u
  have hi : inner ℂ p p = inner ℂ p u := by
    have h := firstChannelL2Projection_inner r p u
    rw [show firstChannelL2Projection r p = p from firstChannelL2Projection_idempotent r u] at h
    exact h.symm
  have h := norm_inner_le_norm p u (𝕜 := ℂ)
  rw [← hi,inner_self_eq_norm_sq_to_K,norm_pow] at h
  change ‖(‖p‖ : ℂ)‖ ^ 2 ≤ ‖p‖ * ‖u‖ at h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg p)] at h
  change ‖p‖ ≤ ‖u‖
  by_cases hp : p = 0
  · simp [hp]
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using h) (norm_pos_iff.mpr hp)

/-- Apply the same first-channel mask to every shifted derivative. -/
def firstChannelFormProjection {k : Phase} (r : ℤ) (u : FormVector k) : FormVector k :=
  formGraphEquiv k (directionProjectionAt k firstChannelDirection r ((formGraphEquiv k).symm u))

@[simp] theorem firstChannelFormProjection_value {k : Phase} (r : ℤ) (u : FormVector k) :
    (firstChannelFormProjection r u).val = firstChannelL2Projection r u.val :=
  directionProjection_value k firstChannelDirection r ((formGraphEquiv k).symm u)

@[simp] theorem firstChannelFormProjection_grad {k : Phase} (r : ℤ) (u : FormVector k)
    (i : Fin 3) : (firstChannelFormProjection r u).grad i = firstChannelL2Projection r (u.grad i) :=
  directionProjection_grad k firstChannelDirection r ((formGraphEquiv k).symm u) i

theorem firstChannelFormProjection_first_grad {k : Phase} (r : ℤ) (u : FormVector k) :
    (firstChannelFormProjection r u).grad 1 =
      ((2*Real.pi*(r : ℝ)+k 1 : ℝ) : ℂ) • (firstChannelFormProjection r u).val := by
  apply firstChannel_ext
  intro n
  rw [(firstChannelFormProjection r u).grad_coeff]
  rw [← coefficientCLM_apply n (((2*Real.pi*(r : ℝ)+k 1 : ℝ) : ℂ) •
    (firstChannelFormProjection r u).val),map_smul]
  simp only [coefficientCLM_apply,smul_eq_mul, firstChannelFormProjection_value,
    firstChannelL2Projection_coeff]
  by_cases hn : n 1 = r
  · simp [hn,momentum]
  · simp [hn]

private def firstCharacter (r : ℤ) : Index := Pi.single 1 r

private theorem firstChannelL2Projection_eq_character (r : ℤ) (u : CellL2) :
    firstChannelL2Projection r u =
      charMul (firstCharacter r) (passiveMeanL2 {1} (charMul (-(firstCharacter r)) u)) := by
  apply firstChannel_ext
  intro n
  rw [firstChannelL2Projection_coeff,charMul_coeff,passiveMeanL2_coeff,charMul_coeff]
  rw [sub_neg_eq_add,sub_add_cancel]
  have hn : PassiveMeanMode {1} (n-firstCharacter r) ↔ n 1 = r := by
    simp [PassiveMeanMode,Pi.sub_apply,firstCharacter,sub_eq_zero]
  by_cases h : n 1 = r <;> simp [hn,h]

private theorem charMul_potentialOperator_commute
    (d : Index) (V : Cell → ℝ) (hV : BoundedPotential V) (u : CellL2) :
    charMul d (potentialOperator V hV u) = potentialOperator V hV (charMul d u) := by
  apply Lp.ext
  filter_upwards [charMul_ae d (potentialOperator V hV u),potentialOperator_ae V hV u,
    potentialOperator_ae V hV (charMul d u),charMul_ae d u] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  ring

/-- Multiplication by a function independent of the first transverse
coordinate preserves its Fourier channels. -/
theorem firstChannelL2Projection_potential_commute
    (V : Cell → ℝ) (hV : BoundedPotential V) (hinv : PassiveInvariantScalar {1} V)
    (r : ℤ) (u : CellL2) :
    firstChannelL2Projection r (potentialOperator V hV u) =
      potentialOperator V hV (firstChannelL2Projection r u) := by
  rw [firstChannelL2Projection_eq_character,firstChannelL2Projection_eq_character,
    charMul_potentialOperator_commute,passiveMeanL2_potentialOperator_commute _ _ _ hinv,
    charMul_potentialOperator_commute]

/-- A bounded field entry independent of the first transverse coordinate
commutes with the first-channel projection. -/
theorem firstChannelL2Projection_fieldEntryCLM_commute
    (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (hinv : PassiveInvariantScalar {1} (fun x => A x i j))
    (r : ℤ) (u : CellL2) :
    firstChannelL2Projection r (fieldEntryCLM A hA i j u) =
      fieldEntryCLM A hA i j (firstChannelL2Projection r u) := by
  let V : Cell → ℝ := fun x => A x i j
  let hV : BoundedPotential V := ⟨hA.measurable i j,by
    obtain ⟨b,hb⟩ := hA.bound
    exact ⟨b,hb i j⟩⟩
  have heq (w : CellL2) : fieldEntryCLM A hA i j w = potentialOperator V hV w := by
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae A hA i j w,potentialOperator_ae V hV w] with x hx hy
    exact hx.trans hy.symm
  simp only [heq,firstChannelL2Projection_potential_commute V hV hinv]

/-- Each physical weak-form term intertwines the same Fourier mask when
the entries are invariant under translations in that coordinate. -/
theorem firstChannelFormProjection_weakForm
    (A : Field) (hA : BoundedField A)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    {k : Phase} (r : ℤ) (v u : FormVector k) :
    weakForm A v (firstChannelFormProjection r u) =
      weakForm A (firstChannelFormProjection r v) u := by
  rw [weakForm_eq_fieldEntryCLM A hA,weakForm_eq_fieldEntryCLM A hA]
  simp only [firstChannelFormProjection_grad]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← firstChannelL2Projection_fieldEntryCLM_commute A hA i j (hinv i j),
    firstChannelL2Projection_inner]

/-- The first-frequency mask reduces the graph of the actual physical
operator, including every inhomogeneous row. -/
theorem firstChannelL2Projection_mem_graph
    (A : Field) (hA : BoundedField A)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) (r : ℤ)
    {x y : CellL2} (hxy : (x,y) ∈ (realFibreOperator A hA a ha hell k).graph) :
    (firstChannelL2Projection r x,firstChannelL2Projection r y) ∈
      (realFibreOperator A hA a ha hell k).graph := by
  rw [realFibreOperator_mem_graph_iff_weak] at hxy ⊢
  obtain ⟨u,hu,hw⟩ := hxy
  refine ⟨firstChannelFormProjection r u,by simp [hu],fun v => ?_⟩
  rw [firstChannelFormProjection_weakForm A hA hinv,hw,firstChannelFormProjection_value,
    firstChannelL2Projection_inner]

/-- The true physical energy-shell projection preserves every first
transverse Fourier channel. -/
theorem firstChannelL2Projection_realFibreSpectralShell_commute
    (A : Field) (hA : BoundedField A)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (r : ℤ) (u : CellL2) :
    realFibreSpectralShellProjection A hA a ha hell hs k lo hi (firstChannelL2Projection r u) =
      firstChannelL2Projection r (realFibreSpectralShellProjection A hA a ha hell hs k lo hi u) := by
  apply realFibreSpectralShellProjection_commute _ _ _ _ _ _ _ _ _ _
  · intro E x hx
    change fibreEigenTest A hA a ha hell E k x = 0 at hx
    change fibreEigenTest A hA a ha hell E k (firstChannelL2Projection r x) = 0
    rw [fibreEigenTest_eq_zero_iff_graph] at hx ⊢
    simpa only [map_smul] using firstChannelL2Projection_mem_graph A hA hinv a ha hell k r hx
  · intro x y
    exact firstChannelL2Projection_inner r x y

/-- Padded layered matrices are independent of the first transverse
coordinate, including in the presence of a layered mixed entry. -/
theorem stationary_layered_passiveInvariant_first
    (B J F : UnitAddCircle → ℝ) (a : ℝ) (i j : Fin 3) :
    PassiveInvariantScalar {1} (fun x => stationaryField (fun _ => a)
      (layeredTransverseMatrix B J F) 0 x i j) := by
  intro p hp t
  have hp' : p = 1 := Finset.mem_singleton.mp hp
  subst p
  apply Filter.Eventually.of_forall
  intro x
  have hz : (x+Pi.single (1 : Fin 3) t : Cell) 2 = x 2 := by simp
  have he (y : Cell) :
      layeredTransverseMatrix B J F (transversePoint y) =
        !![B (y 2),J (y 2);J (y 2),F (y 2)] := rfl
  simp only [stationaryField,he,hz]

/-- The padded diagonal layered tensor has no mixed terms. -/
theorem stationary_layered_diagonal
    (B F : UnitAddCircle → ℝ) (a : ℝ) (x : Cell) (i j : Fin 3) (hij : i ≠ j) :
    stationaryField (fun _ => a) (layeredTransverseMatrix B 0 F) 0 x i j = 0 := by
  let G := layeredTransverseMatrix B 0 F (transversePoint x)
  change paddedTransverseMatrix a G i j = 0
  fin_cases i <;> fin_cases j <;> try contradiction
  · change paddedTransverseMatrix a G 0 (0 : Fin 2).succ = 0
    exact paddedTransverseMatrix_zero_succ _ _ _
  · change paddedTransverseMatrix a G 0 (1 : Fin 2).succ = 0
    exact paddedTransverseMatrix_zero_succ _ _ _
  · change paddedTransverseMatrix a G (0 : Fin 2).succ 0 = 0
    exact paddedTransverseMatrix_succ_zero _ _ _
  · change paddedTransverseMatrix a G (0 : Fin 2).succ (1 : Fin 2).succ = 0
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  · change paddedTransverseMatrix a G (1 : Fin 2).succ 0 = 0
    exact paddedTransverseMatrix_succ_zero _ _ _
  · change paddedTransverseMatrix a G (1 : Fin 2).succ (0 : Fin 2).succ = 0
    rw [paddedTransverseMatrix_succ_succ]
    rfl

end PeriodicAcoustic.Class38

