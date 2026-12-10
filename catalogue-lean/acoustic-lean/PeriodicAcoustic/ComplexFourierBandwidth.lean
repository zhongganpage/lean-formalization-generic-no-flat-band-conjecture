import PeriodicAcoustic.ComplexFourierRows
import PeriodicAcoustic.ComplexSchurInterval
import PeriodicAcoustic.ExteriorFourierTrials

/-! A finite Fourier tensor propagates graph support through one layer of
coefficient shifts. This applies on both sides of a complex Schur trial. -/

noncomputable section

open ContinuousLinearMap UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Support of the value coefficients, equivalently of the whole form graph. -/
def FourierGraphSupported (F : Finset Index) (u : formGraph 0) : Prop :=
  ∀ n ∉ F, mFourierCoeff (formGraphValue 0 u) n = 0

theorem FourierGraphSupported.mono {F G : Finset Index} {u : formGraph 0}
    (hu : FourierGraphSupported F u) (hFG : F ⊆ G) : FourierGraphSupported G u :=
  fun n hn => hu n (fun h => hn (hFG h))

theorem FourierGraphSupported.sub {F : Finset Index} {u v : formGraph 0}
    (hu : FourierGraphSupported F u) (hv : FourierGraphSupported F v) :
    FourierGraphSupported F (u-v) := by
  intro n hn
  let L := (coefficientCLM n).comp (formGraphValue 0)
  have hL (w : formGraph 0) : L w = mFourierCoeff (formGraphValue 0 w) n := coefficientCLM_apply _ _
  rw [← hL]
  change L (u-v) = 0
  rw [map_sub, show L u = 0 from (hL u).trans (hu n hn),
    show L v = 0 from (hL v).trans (hv n hn), sub_zero]

private theorem fourierGraphMode_inner_eq_zero_iff (n : Index) (u : formGraph 0) :
    inner ℂ (fourierGraphMode n) u = 0 ↔ mFourierCoeff (formGraphValue 0 u) n = 0 := by
  rw [inner_fourierGraphMode, mul_eq_zero]
  have hpos : 0 < 1 + modeWeight 0 n :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hne : (1 + (modeWeight 0 n : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  simp [hne]

private theorem fourierGraphMode_supported (m : Index) :
    FourierGraphSupported {m} (fourierGraphMode m) := by
  intro n hn
  have hne : n ≠ m := fun h => hn (Finset.mem_singleton.mpr h)
  rw [fourierGraphMode_value, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  change inner ℂ (mFourierBasis n : CellL2) (mFourierBasis m : CellL2) = 0
  rw [orthonormal_iff_ite.mp mFourierBasis.orthonormal]
  simp [hne]

private theorem eq_zero_of_all_graphCoefficients_zero (u : formGraph 0)
    (h : ∀ n, mFourierCoeff (formGraphValue 0 u) n = 0) : u = 0 :=
  eq_zero_of_fourierGraphMode_tests u (fun n => (fourierGraphMode_inner_eq_zero_iff n u).mpr (h n))

private theorem lowGraph_fourierSupported {F : Finset Index} (u : lowGraph 0 F) :
    FourierGraphSupported F u.1 := by
  intro n hn
  have hmode : fourierGraphMode n ∈ exteriorGraph 0 F := by
    apply (mem_exteriorGraph 0 F _).mpr
    intro m hm
    exact fourierGraphMode_supported n m (fun h => hn ((Finset.mem_singleton.mp h) ▸ hm))
  exact (fourierGraphMode_inner_eq_zero_iff n _).mp
    (Submodule.inner_right_of_mem_orthogonal hmode u.property)

/-- The graph projection onto the retained modes is the ordinary Fourier
support constraint, because the graph inner product is mode-diagonal. -/
theorem fourierGraphSupported_iff_mem_lowGraph (F : Finset Index) (u : formGraph 0) :
    FourierGraphSupported F u ↔ u ∈ lowGraph 0 F := by
  refine ⟨fun hu => ?_,fun hu => lowGraph_fourierSupported ⟨u,hu⟩⟩
  obtain ⟨⟨l,h⟩,rfl⟩ := (formGraphSplit 0 F).surjective u
  have hzero : (h : formGraph 0) = 0 := by
    apply eq_zero_of_all_graphCoefficients_zero
    intro n
    by_cases hn : n ∈ F
    · exact (mem_exteriorGraph 0 F _).mp h.property n hn
    · have he := hu n hn
      let L := (coefficientCLM n).comp (formGraphValue 0)
      have hL (w : formGraph 0) : L w = mFourierCoeff (formGraphValue 0 w) n := coefficientCLM_apply _ _
      have hsum : L (formGraphSplit 0 F (l,h)) = 0 := (hL _).trans he
      rw [formGraphSplit_apply, map_add, hL, lowGraph_fourierSupported l n hn, zero_add, hL] at hsum
      exact hsum
  rw [formGraphSplit_apply, hzero, add_zero]
  exact l.property

/-- Removing the retained modes never adds a mode to an exterior trial. -/
theorem exteriorProjection_fourierSupported (S F : Finset Index) (u : formGraph 0)
    (hu : FourierGraphSupported F u) :
    ExteriorFourierSupported F ((exteriorGraph 0 S).orthogonalProjectionOnto u) := by
  obtain ⟨⟨l,h⟩,rfl⟩ := (formGraphSplit 0 S).surjective u
  have hp := congrArg Prod.snd ((formGraphSplit 0 S).symm_apply_apply (l,h))
  rw [formGraphSplit_symm_snd] at hp
  rw [hp]
  intro n hn
  by_cases hs : n ∈ S
  · exact (mem_exteriorGraph 0 S _).mp h.property n hs
  · have he := hu n hn
    let L := (coefficientCLM n).comp (formGraphValue 0)
    have hL (w : formGraph 0) : L w = mFourierCoeff (formGraphValue 0 w) n := coefficientCLM_apply _ _
    have hsum : L (formGraphSplit 0 S (l,h)) = 0 := (hL _).trans he
    rw [formGraphSplit_apply, map_add, hL, lowGraph_fourierSupported l n hs, zero_add, hL] at hsum
    exact hsum

/-- The same finite coefficient shifts describe row and column neighbors. -/
theorem TrigTensor.mem_outgoing_comm (A : TrigTensor) (m n : Index) :
    m ∈ A.outgoing n ↔ n ∈ A.outgoing m := by
  simp only [TrigTensor.outgoing, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor <;> rintro (rfl | ⟨g,hg,he⟩ | ⟨g,hg,he⟩)
  all_goals first | exact Or.inl rfl |
    exact Or.inr (Or.inr ⟨g,hg,by rw [← he]; simp⟩) |
    exact Or.inr (Or.inl ⟨g,hg,by rw [← he]; simp⟩)

/-- One application of the graph-represented pencil adds only the finite
coefficient shifts to the input support. The bound is independent of phase
and energy. -/
theorem TrigTensor.complexFormPencil_fourierSupported (A : TrigTensor) (E : ℝ)
    (z : Fin 3 → ℂ) (F : Finset Index) (u : formGraph 0) (hu : FourierGraphSupported F u) :
    FourierGraphSupported (F.biUnion A.outgoing)
      (complexFormPencil A.field A.boundedField E z u) := by
  intro n hn
  apply (fourierGraphMode_inner_eq_zero_iff n _).mp
  rw [A.inner_complexFormPencil_fourierRow]
  have hnot (m : Index) (hm : m ∈ A.outgoing n) : m ∉ F :=
    fun h => hn (Finset.mem_biUnion.mpr ⟨m,h,(A.mem_outgoing_comm m n).mp hm⟩)
  rw [hu n (hnot n (Finset.mem_insert_self ..)), mul_zero, sub_zero]
  exact Finset.sum_eq_zero fun m hm => by rw [hu m (hnot m hm), mul_zero]

/-- The fixed-graph Hilbert adjoint has the same finite Fourier bandwidth. -/
theorem TrigTensor.complexFormPencil_adjoint_fourierSupported (A : TrigTensor) (E : ℝ)
    (z : Fin 3 → ℂ) (F : Finset Index) (u : formGraph 0) (hu : FourierGraphSupported F u) :
    FourierGraphSupported (F.biUnion A.outgoing)
      ((complexFormPencil A.field A.boundedField E z).adjoint u) := by
  intro n hn
  apply (fourierGraphMode_inner_eq_zero_iff n _).mp
  rw [ContinuousLinearMap.adjoint_inner_right]
  have himage := A.complexFormPencil_fourierSupported E z {n} _ (fourierGraphMode_supported n)
  have hExt : complexFormPencil A.field A.boundedField E z (fourierGraphMode n) ∈ exteriorGraph 0 F := by
    apply (mem_exteriorGraph 0 F _).mpr
    intro m hm
    apply himage m
    intro h
    have hm' : m ∈ A.outgoing n := by simpa only [Finset.singleton_biUnion] using h
    exact hn (Finset.mem_biUnion.mpr ⟨m,hm,(A.mem_outgoing_comm m n).mp hm'⟩)
  exact Submodule.inner_right_of_mem_orthogonal hExt ((fourierGraphSupported_iff_mem_lowGraph F u).mp hu)

namespace ComplexResidual

/-- In the physical form graph, the right residual is the exterior
projection of the pencil applied to the low vector minus the right trial.
For the adjoint of the left residual the pencil is replaced by its adjoint
and the trial is the adjoint left trial. Both projected vectors have the
same finite support bound. -/
theorem twoSidedResiduals_fourierSupported (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ)
    (S F : Finset Index) (v : lowGraph 0 S) (xR xL : exteriorGraph 0 S)
    (hR : ExteriorFourierSupported F xR) (hL : ExteriorFourierSupported F xL) :
    ExteriorFourierSupported ((S ∪ F).biUnion A.outgoing)
      ((exteriorGraph 0 S).orthogonalProjectionOnto
        (complexFormPencil A.field A.boundedField E z (v.1 - xR.1))) ∧
    ExteriorFourierSupported ((S ∪ F).biUnion A.outgoing)
      ((exteriorGraph 0 S).orthogonalProjectionOnto
        ((complexFormPencil A.field A.boundedField E z).adjoint (v.1 - xL.1))) := by
  have hv := (lowGraph_fourierSupported v).mono (Finset.subset_union_left (s₁ := S) (s₂ := F))
  have hR' : FourierGraphSupported F xR.1 := hR
  have hL' : FourierGraphSupported F xL.1 := hL
  exact ⟨exteriorProjection_fourierSupported S _ _
      (A.complexFormPencil_fourierSupported E z _ _ (hv.sub (hR'.mono Finset.subset_union_right))),
    exteriorProjection_fourierSupported S _ _
      (A.complexFormPencil_adjoint_fourierSupported E z _ _ (hv.sub (hL'.mono Finset.subset_union_right)))⟩

private theorem adjoint_projectedResidual_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U V : Submodule ℂ H) [CompleteSpace U] [CompleteSpace V]
    (T : H →L[ℂ] H) (XL : V →L[ℂ] U) (v : U) :
    (adjoint (𝕜 := ℂ) (E := V) (F := U)
      (U.orthogonalProjectionOnto.comp (T.comp V.subtypeL) -
        XL.comp (V.orthogonalProjectionOnto.comp (T.comp V.subtypeL)))) v =
      V.orthogonalProjectionOnto (T.adjoint (v.1 - ((adjoint (𝕜 := ℂ) (E := V) (F := U) XL) v).1)) := by
  simp only [map_sub, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, comp_apply, sub_apply, Submodule.subtypeL_apply]

set_option backward.isDefEq.respectTransparency.types false in
/-- The adjoint of the left residual is the projected adjoint pencil applied
to the low vector minus its adjoint left trial. -/
theorem leftResidualAt_adjoint_apply (A : Field) (hA : BoundedField A) (E : ℝ)
    (z : Fin 3 → ℂ) (S : Finset Index) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (v : lowGraph 0 S) :
    adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := lowGraph 0 S) (leftResidualAt A hA z S XL E) v =
      (exteriorGraph 0 S).orthogonalProjectionOnto
        ((complexFormPencil A hA E z).adjoint (v.1 -
          (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := lowGraph 0 S) XL v).1)) := by
  exact adjoint_projectedResidual_apply (H := formGraph 0) (lowGraph 0 S) (exteriorGraph 0 S)
    (complexFormPencil A hA E z) XL v

set_option backward.isDefEq.respectTransparency.types false in
/-- Finite Fourier trials give a single finite support bound for the
right residual and all adjoint-left residual columns. -/
theorem trialResiduals_fourierSupported (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S F : Finset Index)
    (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S) (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S)
    (v : lowGraph 0 S) (hR : ExteriorFourierSupported F (XR v))
    (hL : ExteriorFourierSupported F
      (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := lowGraph 0 S) XL v)) :
    ExteriorFourierSupported ((S ∪ F).biUnion A.outgoing)
      (rightResidualAt A.field A.boundedField z S XR E v) ∧
    ExteriorFourierSupported ((S ∪ F).biUnion A.outgoing)
      (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := lowGraph 0 S)
        (leftResidualAt A.field A.boundedField z S XL E) v) := by
  let P := complexFormPencil A.field A.boundedField E z
  let Q := (exteriorGraph 0 S).orthogonalProjectionOnto
  let Y := adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := lowGraph 0 S) XL
  have hright : rightResidualAt A.field A.boundedField z S XR E v = Q (P (v.1 - (XR v).1)) := by
    change Q (P v.1) - Q (P (XR v).1) = _
    simp only [map_sub]
  have hleft := leftResidualAt_adjoint_apply A.field A.boundedField E z S XL v
  have hs := twoSidedResiduals_fourierSupported A E z S F v (XR v) (Y v) hR hL
  let M := ExteriorFourierSupported (k := 0) (S := S) ((S ∪ F).biUnion A.outgoing)
  exact ⟨(congrArg M hright).mpr hs.1, (congrArg M hleft).mpr hs.2⟩

end ComplexResidual

end PeriodicAcoustic
