import PeriodicAcoustic.Class41PhysicalChannelReduction
import PeriodicAcoustic.Class41ShiftedCircleGraph

/-! The padded layered channel and its actual one-dimensional form graph. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class37 Class38 Class41

attribute [local instance] circleHaarMeasureSpace

/-- A value whose only nonzero Fourier coefficients are in the padded axial
row and the designated first transverse channel. -/
def PaddedChannelSupport (m : ℤ) (v : CellL2) : Prop :=
  ∀ n : Index, (n 0 ≠ 0 ∨ n 1 ≠ m) → mFourierCoeff v n = 0

theorem paddedChannelSupport_iff_projections (m : ℤ) (u : CellL2) :
    PaddedChannelSupport m u ↔ axialL2Projection 0 u = u ∧ firstChannelL2Projection m u = u := by
  constructor
  · intro h
    refine ⟨?_, (firstChannelL2Projection_eq_self_iff m u).mpr
      (fun n hn => h n (Or.inr hn))⟩
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    rw [mFourierBasis_repr, mFourierBasis_repr, axialL2Projection_coeff]
    by_cases hn : n 0 = 0
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn, h n (Or.inl hn)]
  · rintro ⟨h₀,h₁⟩ n (hn|hn)
    · have h := axialL2Projection_coeff 0 u n
      rwa [h₀, ite_eq_right hn] at h
    · exact (firstChannelL2Projection_eq_self_iff m u).mp h₁ n hn

/-- Include a circle value at the fixed pair of Fourier labels (0,m). -/
def paddedCircleValueLift (m : ℤ) : LayeredCircleL2 →L[ℂ] CellL2 :=
  (layeredChannelRestriction 0 m 0).adjoint

private theorem channelIndex_eq_iff (m j : ℤ) (n : Index) :
    (![0,m,j] : Index) = n ↔ n 0 = 0 ∧ n 1 = m ∧ j = n 2 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₀,h₁,h₂⟩
    funext i
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂

private theorem restrict_basis (m : ℤ) (n : Index) :
    layeredChannelRestriction 0 m 0 (mFourierBasis n) =
      if n 0 = 0 ∧ n 1 = m then fourierBasis (n 2) else 0 := by
  classical
  apply (fourierBasis : HilbertBasis ℤ ℂ LayeredCircleL2).repr.injective
  apply lp.ext
  funext j
  rw [layeredChannelRestriction_coeff, zero_add, ← mFourierBasis_repr,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hn : n 0 = 0 ∧ n 1 = m
  · rw [ite_eq_left hn, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
    simp only [channelIndex_eq_iff, hn.1, hn.2, true_and]
  · rw [ite_eq_right hn, map_zero, lp.coeFn_zero, Pi.zero_apply]
    simp only [channelIndex_eq_iff]
    exact ite_eq_right (fun h => hn ⟨h.1,h.2.1⟩)

theorem paddedCircleValueLift_coeff (m : ℤ) (u : LayeredCircleL2) (n : Index) :
    mFourierCoeff (paddedCircleValueLift m u) n =
      if n 0 = 0 ∧ n 1 = m then fourierCoeff u (n 2) else 0 := by
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply, paddedCircleValueLift,
    ContinuousLinearMap.adjoint_inner_right, restrict_basis]
  split
  · rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  · exact inner_zero_left _

theorem paddedCircleValueLift_support (m : ℤ) (u : LayeredCircleL2) :
    PaddedChannelSupport m (paddedCircleValueLift m u) := by
  intro n hn
  rw [paddedCircleValueLift_coeff, ite_eq_right]
  exact fun h => hn.elim (fun hn => hn h.1) (fun hn => hn h.2)

theorem paddedCircleValue_restrict_lift (m : ℤ) (u : LayeredCircleL2) :
    layeredChannelRestriction 0 m 0 (paddedCircleValueLift m u) = u := by
  apply (fourierBasis : HilbertBasis ℤ ℂ LayeredCircleL2).repr.injective
  apply lp.ext
  funext j
  rw [layeredChannelRestriction_coeff, zero_add, paddedCircleValueLift_coeff, fourierBasis_repr]
  simp

theorem paddedCircleValue_lift_restrict (m : ℤ) (u : CellL2)
    (hu : PaddedChannelSupport m u) :
    paddedCircleValueLift m (layeredChannelRestriction 0 m 0 u) = u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr, mFourierBasis_repr, paddedCircleValueLift_coeff]
  by_cases h₀ : n 0 = 0 <;> by_cases h₁ : n 1 = m
  · rw [ite_eq_left ⟨h₀,h₁⟩, ← fourierBasis_repr, layeredChannelRestriction_coeff, zero_add,
      (channelIndex_eq_iff m (n 2) n).mpr ⟨h₀,h₁,rfl⟩]
  · rw [ite_eq_right (fun h => h₁ h.2), hu n (Or.inr h₁)]
  · rw [ite_eq_right (fun h => h₀ h.1), hu n (Or.inl h₀)]
  · rw [ite_eq_right (fun h => h₀ h.1), hu n (Or.inl h₀)]

theorem paddedCircleValue_inner_restrict_right (m : ℤ) (v u : CellL2)
    (hv : PaddedChannelSupport m v) :
    inner ℂ (layeredChannelRestriction 0 m 0 v) (layeredChannelRestriction 0 m 0 u) =
      inner ℂ v u := by
  have h := ContinuousLinearMap.adjoint_inner_left (layeredChannelRestriction 0 m 0)
    u (layeredChannelRestriction 0 m 0 v)
  rw [← paddedCircleValueLift, paddedCircleValue_lift_restrict m v hv] at h
  exact h.symm

/-- Restriction of the physical form value and its last momentum to the
actual shifted circle graph. -/
def paddedCircleFormRestriction {k : Phase} (m : ℤ) (u : FormVector k) :
    ShiftedCircleGraph (k 2) :=
  ⟨(layeredChannelRestriction 0 m 0 u.val, layeredChannelRestriction 0 m 0 (u.grad 2)),
    (mem_shiftedCircleGraph_iff _ _).mpr fun j => by
      rw [← fourierBasis_repr, ← fourierBasis_repr, layeredChannelRestriction_coeff,
        layeredChannelRestriction_coeff, zero_add, u.grad_coeff]
      rfl⟩

/-- The circle graph lift: its missing momenta are fixed by the two omitted
Fourier labels. -/
def paddedCircleFormLift (k : Phase) (m : ℤ) (u : ShiftedCircleGraph (k 2)) : FormVector k where
  val := paddedCircleValueLift m (shiftedCircleValue (k 2) u)
  grad := ![(k 0 : ℂ) • paddedCircleValueLift m (shiftedCircleValue (k 2) u),
    ((2*Real.pi*(m:ℝ)+k 1 : ℝ) : ℂ) • paddedCircleValueLift m (shiftedCircleValue (k 2) u),
    paddedCircleValueLift m (shiftedCircleMomentum (k 2) u)]
  grad_coeff := by
    intro i n
    have hsmul (c : ℂ) (f : CellL2) :
        mFourierCoeff (c • f) n = c * mFourierCoeff f n := by
      rw [← coefficientCLM_apply, map_smul, coefficientCLM_apply, smul_eq_mul]
    fin_cases i
    · change mFourierCoeff (((k 0 : ℝ) : ℂ) •
        paddedCircleValueLift m (shiftedCircleValue (k 2) u)) n =
        (momentum k n 0 : ℂ) * mFourierCoeff (paddedCircleValueLift m (shiftedCircleValue (k 2) u)) n
      rw [hsmul, paddedCircleValueLift_coeff]
      split
      · rename_i h
        simp [momentum, h.1]
      · simp
    · change mFourierCoeff (((2*Real.pi*(m:ℝ)+k 1 : ℝ) : ℂ) •
        paddedCircleValueLift m (shiftedCircleValue (k 2) u)) n =
        (momentum k n 1 : ℂ) * mFourierCoeff (paddedCircleValueLift m (shiftedCircleValue (k 2) u)) n
      rw [hsmul, paddedCircleValueLift_coeff]
      split
      · rename_i h
        rw [momentum, h.2]
      · simp
    · change mFourierCoeff (paddedCircleValueLift m (shiftedCircleMomentum (k 2) u)) n =
        (momentum k n 2 : ℂ) * mFourierCoeff (paddedCircleValueLift m (shiftedCircleValue (k 2) u)) n
      rw [paddedCircleValueLift_coeff, paddedCircleValueLift_coeff]
      split
      · exact shiftedCircleMomentum_coeff u (n 2)
      · simp

theorem paddedCircleForm_restrict_lift (k : Phase) (m : ℤ) (u : ShiftedCircleGraph (k 2)) :
    paddedCircleFormRestriction m (paddedCircleFormLift k m u) = u := by
  apply shiftedCircleValue_injective (k 2)
  exact paddedCircleValue_restrict_lift m _

theorem paddedCircleForm_lift_restrict {k : Phase} (m : ℤ) (u : FormVector k)
    (hu : PaddedChannelSupport m u.val) :
    paddedCircleFormLift k m (paddedCircleFormRestriction m u) = u := by
  apply FormVector.val_injective k
  exact paddedCircleValue_lift_restrict m u.val hu

/-- The zero axial row and fixed first transverse channel inside the physical
form domain. The shifted derivatives are retained as graph coordinates. -/
def paddedChannelGraph (k : Phase) (m : ℤ) : Submodule ℂ (formGraph k) where
  carrier := {u | PaddedChannelSupport m (formGraphValue k u)}
  zero_mem' := by
    intro n _
    rw [← coefficientCLM_apply, map_zero, map_zero]
  add_mem' := by
    intro u v hu hv n hn
    change PaddedChannelSupport m (formGraphValue k u) at hu
    change PaddedChannelSupport m (formGraphValue k v) at hv
    rw [← coefficientCLM_apply, map_add, map_add, coefficientCLM_apply, coefficientCLM_apply,
      hu n hn, hv n hn, add_zero]
  smul_mem' := by
    intro c u hu n hn
    change PaddedChannelSupport m (formGraphValue k u) at hu
    rw [← coefficientCLM_apply, map_smul, map_smul, coefficientCLM_apply, hu n hn, smul_zero]

private def paddedCircleGraphRestriction (k : Phase) (m : ℤ) :
    formGraph k →ₗ[ℂ] ShiftedCircleGraph (k 2) :=
  let R := (layeredChannelRestriction 0 m 0).toLinearMap
  ((R.comp (formGraphValue k).toLinearMap).prod
    (R.comp (formGraphGrad k 2).toLinearMap)).codRestrict (ShiftedCircleGraph (k 2))
      (fun u => (paddedCircleFormRestriction m (formGraphEquiv k u)).property)

/-- Exact linear equivalence of the physical channel and the circle graph.
In particular, restriction preserves the dimensions of trial spaces. -/
def paddedChannelGraphEquiv (k : Phase) (m : ℤ) :
    paddedChannelGraph k m ≃ₗ[ℂ] ShiftedCircleGraph (k 2) :=
  LinearEquiv.ofBijective ((paddedCircleGraphRestriction k m).comp (paddedChannelGraph k m).subtype)
    (by
      constructor
      · intro u v huv
        change paddedCircleFormRestriction m (formGraphEquiv k u.val) =
          paddedCircleFormRestriction m (formGraphEquiv k v.val) at huv
        apply Subtype.ext
        apply (formGraphEquiv k).injective
        rw [← paddedCircleForm_lift_restrict m (formGraphEquiv k u.val) u.property,
          ← paddedCircleForm_lift_restrict m (formGraphEquiv k v.val) v.property, huv]
      · intro u
        let v := paddedCircleFormLift k m u
        refine ⟨⟨(formGraphEquiv k).symm v, ?_⟩, ?_⟩
        · exact paddedCircleValueLift_support m _
        · change paddedCircleFormRestriction m (formGraphEquiv k ((formGraphEquiv k).symm v)) = u
          rw [Equiv.apply_symm_apply]
          exact paddedCircleForm_restrict_lift k m u)

theorem paddedChannelGraphEquiv_apply (k : Phase) (m : ℤ) (u : paddedChannelGraph k m) :
    paddedChannelGraphEquiv k m u = paddedCircleFormRestriction m (formGraphEquiv k u.val) := rfl

/-- Restriction preserves the physical mass pairing in the channel. -/
theorem paddedChannelGraphEquiv_inner (k : Phase) (m : ℤ) (v u : paddedChannelGraph k m) :
    inner ℂ (shiftedCircleValue (k 2) (paddedChannelGraphEquiv k m v))
      (shiftedCircleValue (k 2) (paddedChannelGraphEquiv k m u)) =
    inner ℂ (formGraphValue k v.val) (formGraphValue k u.val) :=
  paddedCircleValue_inner_restrict_right m _ _ v.property

/-- The same channel support holds for every derivative of a form value. -/
theorem paddedChannelSupport_grad {k : Phase} (m : ℤ) (u : FormVector k)
    (hu : PaddedChannelSupport m u.val) (i : Fin 3) : PaddedChannelSupport m (u.grad i) := by
  intro n hn
  rw [u.grad_coeff, hu n hn, mul_zero]

/-- Exact pairing of a potential on each padded fixed Fourier channel. -/
theorem paddedCirclePotential_pairing (m : ℤ) (V : UnitAddCircle → ℝ)
    (hV : Continuous V) (v u : CellL2) (hu : PaddedChannelSupport m u) :
    inner ℂ v (potentialOperator (fun x : Cell => V (x 2))
      (continuous_boundedPotential (hV.comp (continuous_apply 2))) u) =
      inner ℂ (layeredChannelRestriction 0 m 0 v)
        (layeredCirclePotential V hV (layeredChannelRestriction 0 m 0 u)) := by
  let R := layeredChannelRestriction 0 m 0
  let P := potentialOperator (fun x : Cell => V (x 2))
    (continuous_boundedPotential (hV.comp (continuous_apply 2)))
  let Q := layeredCirclePotential V hV
  have hP : P.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (potentialOperator_isSelfAdjoint _ _)
  change inner ℂ v (P u) = inner ℂ (R v) (Q (R u))
  calc
    _ = inner ℂ (P v) u := (hP v u).symm
    _ = inner ℂ (P v) (R.adjoint (R u)) :=
      congrArg (inner ℂ (P v)) (paddedCircleValue_lift_restrict m u hu).symm
    _ = inner ℂ (R (P v)) (R u) := ContinuousLinearMap.adjoint_inner_right R (P v) (R u)
    _ = inner ℂ (Q (R v)) (R u) := by
      rw [show R (P v) = Q (R v) from layeredChannelRestriction_potential V hV 0 m 0 v]
    _ = _ := layeredCirclePotential_symmetric V hV _ _

/-- Exact kinetic pairing for the last-coordinate rank-one field. -/
theorem rankOneLast_weakForm (F : UnitAddCircle → ℝ) (hF : Continuous F)
    {k : Phase} (v u : FormVector k) :
    weakForm (rankOneLastField (fun x : Cell => F (x 2))) v u =
      inner ℂ (v.grad 2) (potentialOperator (fun x : Cell => F (x 2))
        (continuous_boundedPotential (hF.comp (continuous_apply 2))) (u.grad 2)) := by
  let V : Cell → ℝ := fun x => F (x 2)
  let A := rankOneLastField V
  let hV := continuous_boundedPotential (hF.comp (continuous_apply 2))
  have hA : BoundedField A := continuous_boundedField (fun i j => by
    by_cases h : i = 2 ∧ j = 2
    · simp only [A, rankOneLastField, ite_eq_left h]
      exact hF.comp (continuous_apply 2)
    · simp only [A, rankOneLastField, ite_eq_right h]
      exact continuous_const)
  have hEntry (i j : Fin 3) : fieldEntryCLM A hA i j =
      if i = 2 ∧ j = 2 then potentialOperator V hV else 0 := by
    by_cases h : i = 2 ∧ j = 2
    · rw [ite_eq_left h]
      ext1 f
      apply Lp.ext
      filter_upwards [fieldEntryCLM_ae A hA i j f, potentialOperator_ae V hV f] with x hx hy
      rw [hx,hy]
      simp only [A, rankOneLastField, ite_eq_left h]
    · rw [ite_eq_right h]
      ext1 f
      apply Lp.ext
      filter_upwards [fieldEntryCLM_ae A hA i j f,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx hz
      rw [hx]
      simp only [A, rankOneLastField, ite_eq_right h, Complex.ofReal_zero, zero_mul, zero_apply,
        hz, Pi.zero_apply]
  rw [weakForm_eq_fieldEntryCLM A hA]
  simp [hEntry, Fin.sum_univ_three, V]

/-- The exact raw one-dimensional layered form. The formula holds against an
arbitrary physical test, using its restriction to the fixed first channel. -/
theorem paddedCircleForm_layered_weakForm (B F : UnitAddCircle → ℝ)
    (hB : Continuous B) (hF : Continuous F) (d : ℝ) {k : Phase} (hk : k 0 = 0)
    (m : ℤ) (v u : FormVector k) (hu : PaddedChannelSupport m u.val) :
    let q := 2*Real.pi*(m:ℝ)+k 1
    let V := fun z : UnitAddCircle => q^2*B z
    let hV := continuous_const.mul hB
    let vv := paddedCircleFormRestriction m v
    let uu := paddedCircleFormRestriction m u
    weakForm (Class43.stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) v u =
      inner ℂ (shiftedCircleMomentum (k 2) vv)
        (layeredCirclePotential F hF (shiftedCircleMomentum (k 2) uu)) +
      inner ℂ (shiftedCircleValue (k 2) vv)
        (layeredCirclePotential V hV (shiftedCircleValue (k 2) uu)) := by
  dsimp only
  have hu0 : u.grad 0 = 0 := by
    rw [← paddedCircleForm_lift_restrict m u hu]
    simp [paddedCircleFormLift, hk]
  have hu1 : firstChannelL2Projection m u.val = u.val :=
    (firstChannelL2Projection_eq_self_iff _ _).mpr (fun n hn => hu n (Or.inr hn))
  rw [layered_physicalChannel_weakForm_split B F hB hF d m v u hu0 hu1,
    rankOneLast_weakForm F hF]
  exact congrArg₂ (· + ·)
    (paddedCirclePotential_pairing m F hF _ _ (paddedChannelSupport_grad m u hu 2))
    (paddedCirclePotential_pairing m (fun z => (2*Real.pi*(m:ℝ)+k 1)^2*B z)
      (continuous_const.mul hB) v.val u.val hu)

/-- The variational form and the mass pairing can be transported through
the same linear equivalence on the padded channel. -/
theorem paddedChannelGraphEquiv_layered_weakForm (B F : UnitAddCircle → ℝ)
    (hB : Continuous B) (hF : Continuous F) (d : ℝ) {k : Phase} (hk : k 0 = 0)
    (m : ℤ) (v u : paddedChannelGraph k m) :
    let q := 2*Real.pi*(m:ℝ)+k 1
    let V := fun z : UnitAddCircle => q^2*B z
    let hV := continuous_const.mul hB
    let vv := paddedChannelGraphEquiv k m v
    let uu := paddedChannelGraphEquiv k m u
    weakForm (Class43.stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0)
        (formGraphEquiv k v.val) (formGraphEquiv k u.val) =
      inner ℂ (shiftedCircleMomentum (k 2) vv)
        (layeredCirclePotential F hF (shiftedCircleMomentum (k 2) uu)) +
      inner ℂ (shiftedCircleValue (k 2) vv)
        (layeredCirclePotential V hV (shiftedCircleValue (k 2) uu)) :=
  paddedCircleForm_layered_weakForm B F hB hF d hk m _ _ u.property

end PeriodicAcoustic.Class44
