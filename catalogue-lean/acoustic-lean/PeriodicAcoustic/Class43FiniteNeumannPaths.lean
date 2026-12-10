import PeriodicAcoustic.ComplexFourierBandwidth

/-! Exact finite Fourier dependence of the exterior Neumann terms. -/

noncomputable section

open UnitAddTorus ContinuousLinearMap
open scoped BigOperators

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The labels reachable from `F` in at most `m` applications of the
banded graph pencil. Each label belongs to its own outgoing set. -/
def pathLabels (A : TrigTensor) (F : Finset Index) : ℕ → Finset Index
  | 0 => F
  | m+1 => (pathLabels A F m).biUnion A.outgoing

private theorem subset_outgoingUnion (A : TrigTensor) (F : Finset Index) : F ⊆ F.biUnion A.outgoing :=
  fun n hn => Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_insert_self ..⟩

theorem pathLabels_mono (A : TrigTensor) (F : Finset Index) : Monotone (pathLabels A F) :=
  monotone_nat_of_le_succ (fun n => subset_outgoingUnion A (pathLabels A F n))

theorem pathLabels_after_interface (A : TrigTensor) (S : Finset Index) (m : ℕ) :
    pathLabels A (S.biUnion A.outgoing) m = pathLabels A S (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (pathLabels A (S.biUnion A.outgoing) m).biUnion A.outgoing =
      (pathLabels A S (m+1)).biUnion A.outgoing
    exact congrArg (fun F => F.biUnion A.outgoing) ih

/-- A Fourier section imposed on the exterior graph. -/
def exteriorSection (S G : Finset Index) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  (exteriorGraph 0 S).orthogonalProjectionOnto.comp ((lowGraph 0 G).starProjection.comp (exteriorGraph 0 S).subtypeL)

theorem exteriorSection_supported (S G : Finset Index) (v : exteriorGraph 0 S) :
    ExteriorFourierSupported G (exteriorSection S G v) :=
  exteriorProjection_fourierSupported S G _ ((fourierGraphSupported_iff_mem_lowGraph G _).mpr
    ((lowGraph 0 G).starProjection_apply_mem v.1))

theorem exteriorSection_eq_self_of_supported (S G : Finset Index) (v : exteriorGraph 0 S)
    (h : ExteriorFourierSupported G v) : exteriorSection S G v = v := by
  change (exteriorGraph 0 S).orthogonalProjectionOnto ((lowGraph 0 G).starProjection v.1) = v
  rw [(lowGraph 0 G).starProjection_eq_self_iff.mpr ((fourierGraphSupported_iff_mem_lowGraph G _).mp h)]
  exact (exteriorGraph 0 S).orthogonalProjectionOnto_mem_subspace_eq_self v

/-- The exterior step `I−η D` used in the truncated inverse. -/
def exteriorRelaxation (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index) (η : ℂ) :
    exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  1-η • complexExteriorCompression A.field A.boundedField E z S

private theorem exteriorRelaxation_supported (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S F : Finset Index)
    (η : ℂ) (v : exteriorGraph 0 S) (hv : ExteriorFourierSupported F v) :
    ExteriorFourierSupported (F.biUnion A.outgoing) (exteriorRelaxation A E z S η v) := by
  let w := complexExteriorCompression A.field A.boundedField E z S v
  let G := F.biUnion A.outgoing
  have hw : ExteriorFourierSupported G w := exteriorProjection_fourierSupported S G _
    (A.complexFormPencil_fourierSupported E z F v.1 hv)
  have hw₀ := (fourierGraphSupported_iff_mem_lowGraph G w.1).mp hw
  have hw' : FourierGraphSupported G (η • w.1) := (fourierGraphSupported_iff_mem_lowGraph G _).mpr
    ((lowGraph 0 G).smul_mem η hw₀)
  have hv' : FourierGraphSupported G v.1 := FourierGraphSupported.mono hv (subset_outgoingUnion A F)
  change FourierGraphSupported G ((exteriorRelaxation A E z S η v).1)
  simpa only [exteriorRelaxation,sub_apply,one_apply_eq_self,smul_apply,Submodule.coe_sub,Submodule.coe_smul,w] using
    hv'.sub hw'

private theorem exteriorRelaxation_pow_supported (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S F : Finset Index)
    (η : ℂ) (v : exteriorGraph 0 S) (hv : ExteriorFourierSupported F v) (m : ℕ) :
    ExteriorFourierSupported (pathLabels A F m) (((exteriorRelaxation A E z S η)^m) v) := by
  induction m with
  | zero => simpa only [pow_zero,one_apply_eq_self,pathLabels] using hv
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp,pathLabels]
    exact exteriorRelaxation_supported A E z S _ η _ ih

/-- If the finite section contains every visited label, inserting its
projection after each step gives exactly the same Neumann power. -/
theorem exteriorRelaxation_pow_eq_section (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S F G : Finset Index)
    (η : ℂ) (v : exteriorGraph 0 S) (hv : ExteriorFourierSupported F v)
    (m : ℕ) (hG : pathLabels A F m ⊆ G) :
    (((exteriorSection S G).comp (exteriorRelaxation A E z S η))^m) v = ((exteriorRelaxation A E z S η)^m) v := by
  induction m with
  | zero => simp only [pow_zero]
  | succ m ih =>
    have hm : pathLabels A F m ⊆ G := (pathLabels_mono A F (Nat.le_succ m)).trans hG
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,comp_apply,ih hm]
    apply exteriorSection_eq_self_of_supported
    have h := exteriorRelaxation_pow_supported A E z S F η v hv (m+1)
    rw [pow_succ',mul_apply_eq_comp] at h
    exact fun n hn => h n (fun hn' => hn (hG hn'))

/-- A Neumann sum of order `m` applied to any low Fourier input is unchanged
by compressing every exterior step to labels visited in `m+1` steps from
the low set. The first step is the low-to-exterior interface. -/
theorem neumannSum_interface_eq_section (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S G : Finset Index)
    (η : ℂ) (v : lowGraph 0 S) (m : ℕ) (hG : pathLabels A (S.biUnion A.outgoing) m ⊆ G) :
    (∑ j ∈ Finset.range (m+1), (((exteriorSection S G).comp (exteriorRelaxation A E z S η))^j)
      (ComplexResidual.lowerBlock A.field A.boundedField E z S v)) =
    ∑ j ∈ Finset.range (m+1), ((exteriorRelaxation A E z S η)^j)
      (ComplexResidual.lowerBlock A.field A.boundedField E z S v) := by
  let w := ComplexResidual.lowerBlock A.field A.boundedField E z S v
  have hw : ExteriorFourierSupported (S.biUnion A.outgoing) w :=
    exteriorProjection_fourierSupported S _ _ (A.complexFormPencil_fourierSupported E z S v.1
      ((fourierGraphSupported_iff_mem_lowGraph S v.1).mpr v.2))
  apply Finset.sum_congr rfl
  intro j hj
  exact exteriorRelaxation_pow_eq_section A E z S _ G η w hw j
    ((pathLabels_mono A _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans hG)

/-- The Schur approximation obtained by summing through degree `m`. -/
def neumannSchurApply (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index)
    (η : ℂ) (m : ℕ) (v : lowGraph 0 S) : lowGraph 0 S :=
  ComplexResidual.lowBlock A.field A.boundedField E z S v -
    ComplexResidual.upperBlock A.field A.boundedField E z S (η • ∑ j ∈ Finset.range (m+1),
      ((exteriorRelaxation A E z S η)^j) (ComplexResidual.lowerBlock A.field A.boundedField E z S v))

/-- The actual Schur approximation can be evaluated with a finite Fourier
compression at every exterior step. No error is introduced by this second
truncation, beyond truncating the Neumann series itself. -/
theorem neumannSchurApply_eq_section (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ) (S G : Finset Index)
    (η : ℂ) (m : ℕ) (v : lowGraph 0 S) (hG : pathLabels A S (m+1) ⊆ G) :
    neumannSchurApply A E z S η m v = ComplexResidual.lowBlock A.field A.boundedField E z S v -
      ComplexResidual.upperBlock A.field A.boundedField E z S (η • ∑ j ∈ Finset.range (m+1),
        (((exteriorSection S G).comp (exteriorRelaxation A E z S η))^j)
          (ComplexResidual.lowerBlock A.field A.boundedField E z S v)) := by
  have h := neumannSum_interface_eq_section A E z S G η v m
    (by rwa [pathLabels_after_interface])
  rw [h,neumannSchurApply]

end PeriodicAcoustic.Class43
