import PeriodicAcoustic.Class47ProjectionRestriction
import PeriodicAcoustic.Class47TransversePivotDerivative

/-! The actual stationary zero-axial block has a real analytic branch
at a simple transverse crossing of the physical pencil. -/

noncomputable section

open Filter
open scoped InnerProduct InnerProductSpace Topology

namespace PeriodicAcoustic.Class47

open Class43
attribute [local instance] circleHaarMeasureSpace

abbrev stationaryZeroAxialGraph := projectionRange (passiveMeanGraph {0} 0)

/-- The exact real pencil on the zero axial graph sector. -/
def stationaryTransversePencil
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (E : ℝ) :
    stationaryZeroAxialGraph →L[ℂ] stationaryZeroAxialGraph :=
  projectionCompression (passiveMeanGraph {0} 0) (passiveMeanGraph_idempotent {0} 0)
    (formPencil (stationaryField α G c) hA E (linkedPhase b c 0))

private theorem stationary_phase_line_eq (b c e : Fin 2 → ℝ) (t : ℝ) :
    (fun j => (linkedPhase (b+t • e) c 0 j : ℂ)) =
      (fun j => (linkedPhase b c 0 j : ℂ)) + (t : ℂ) • (fun j => (linkedPhase e 0 0 j : ℂ)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [linkedPhase]
  · simp [linkedPhase,smul_eq_mul]

private theorem analyticAt_submodule_coe
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Submodule ℂ H) (v : ℂ → S) (z : ℂ) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => (v w : H)) z :=
  (S.subtypeL.analyticAt (v z)).comp (f := v) hv

set_option maxHeartbeats 1500000 in
/-- The simple kernel in the true zero-axial sector produces an analytic
transverse energy and eigenvector, with the same central graph vector.
The real eigen-equation is the original full physical pencil equation. -/
theorem exists_analytic_stationary_transverse_branch
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (u : stationaryZeroAxialGraph) (hu : u ≠ 0)
    (hSimple : (stationaryTransversePencil α G b c hA E).ker = ℂ ∙ u) :
    ∃ energy : ℝ → ℝ, ∃ vector : ℝ → formGraph 0,
      energy 0 = E ∧ vector 0 = (u : formGraph 0) ∧
      AnalyticAt ℝ energy 0 ∧ AnalyticAt ℝ vector 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        passiveMeanGraph {0} 0 (vector t) = vector t ∧
        vector t ≠ 0 ∧
        formPencil (stationaryField α G c) hA (energy t)
          (stationarySchurPhase b c e (0,t)) (vector t) = 0 := by
  let A := stationaryField α G c
  let R := passiveMeanGraph {0} 0
  let hR := passiveMeanGraph_idempotent {0} 0
  let M := (formGraphValue 0)†.comp (formGraphValue 0)
  let q (t : ℝ) := linkedPhase (b+t • e) c 0
  let p (z : ℂ) :=
    (fun j => (linkedPhase b c 0 j : ℂ)) + z • (fun j => (linkedPhase e 0 0 j : ℂ))
  let P (z : ℂ) := complexFormPencil A hA E (p z)
  let P₀ (t : ℝ) := formPencil A hA E (q t)
  let T (z : ℂ) := projectionCompression R hR (P z)
  let N := projectionCompression R hR M
  have hP : AnalyticAt ℂ P 0 := (analyticAt_complexFormPencil A hA E (p 0)).comp
    (f := p) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hEq (t : ℝ) : P (t : ℂ) = P₀ t := by
    dsimp only [P,P₀,q]
    rw [formPencil_eq_complexFormPencil,stationary_phase_line_eq]
  have hEq₀ : P 0 = P₀ 0 := by simpa only [Complex.ofReal_zero] using hEq 0
  have hComm (F t : ℝ) (v : formGraph 0) :
      R (formPencil A hA F (q t) v) = formPencil A hA F (q t) (R v) :=
    (DFunLike.congr_fun
      (stationaryLinkedPencil_transverseSlice_commutes α G c b e hGsym hA F t) v).symm
  have hPComm : ∀ v, R (P 0 v) = P 0 (R v) := by rw [hEq₀]; exact hComm E 0
  have hMId : formPencil A hA 0 (q 0) - formPencil A hA 1 (q 0) = M := by
    simp [formPencil,M]
  have hMComm (v : formGraph 0) : R (M v) = M (R v) := by
    rw [← hMId,sub_apply,sub_apply,map_sub,hComm 0 0 v,hComm 1 0 v]
  have hSym (t : ℝ) : (P₀ t).toLinearMap.IsSymmetric :=
    Inertia.formPencil_symmetric A hA (stationaryField_symmetric α G c hGsym) E (q t)
  have hSym₀ : (P 0).toLinearMap.IsSymmetric := hEq₀ ▸ hSym 0
  have hClosed₀ : IsClosed ((P 0).range : Set (formGraph 0)) := by
    rw [hEq₀]
    exact (formPencil_finite_ker_closed_range A hA a ha hell E (q 0)).2
  have hKernel : (T 0).ker = ℂ ∙ u := by
    change (projectionCompression R hR (P 0)).ker = _
    rw [hEq₀]
    simpa [stationaryTransversePencil,P₀,q] using hSimple
  have hMass (v : formGraph 0) :
      inner ℂ v (M v) = ((‖formGraphValue 0 v‖^2 : ℝ) : ℂ) := by
    change inner ℂ v (((formGraphValue 0)†) (formGraphValue 0 v)) = _
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have hN : inner ℂ u (N u) ≠ 0 := by
    change inner ℂ (u : formGraph 0) (N u : formGraph 0) ≠ 0
    rw [show (N u : formGraph 0) = M (u : formGraph 0) from
      projectionCompression_apply_of_commutes R hR M hMComm u,hMass]
    refine Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
    intro h
    exact hu (Subtype.ext (formGraph_zero_of_value_zero 0 u h))
  obtain ⟨eig,v,hEig₀,hv₀,hEig,hv,hEv⟩ :=
    exists_analytic_mass_branch_of_simple_kernel T N 0 u
      (analyticAt_projectionCompression R hR hP)
      (projectionCompression_symmetric R hR (P 0) hPComm hSym₀)
      (projectionCompression_closed_range R hR (P 0) hPComm hClosed₀) hKernel hN
  let energy (t : ℝ) := E+(eig (t : ℂ)).re
  let vector (t : ℝ) : formGraph 0 := (v (t : ℂ) : formGraph 0)
  have hinc : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) 0 := Complex.ofRealCLM.analyticAt 0
  have hEigR : AnalyticAt ℝ (fun t : ℝ => eig (t : ℂ)) 0 :=
    (hEig.restrictScalars (𝕜 := ℝ)).comp (f := fun t : ℝ => (t : ℂ)) hinc
  have hvGraph : AnalyticAt ℂ (fun z : ℂ => (v z : formGraph 0)) 0 :=
    analyticAt_submodule_coe stationaryZeroAxialGraph v 0 hv
  have hvec : AnalyticAt ℝ vector 0 :=
    (hvGraph.restrictScalars (𝕜 := ℝ)).comp (f := fun t : ℝ => (t : ℂ)) hinc
  have hreal : AnalyticAt ℝ energy 0 :=
    analyticAt_const.add
      ((Complex.reCLM.analyticAt (eig 0)).comp (f := fun t : ℝ => eig (t : ℂ)) hEigR)
  have hzero : vector 0 = (u : formGraph 0) := by simp [vector,hv₀]
  have hun : (u : formGraph 0) ≠ 0 := fun h => hu (Subtype.ext h)
  have hEmb : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using hinc.continuousAt.tendsto
  refine ⟨energy,vector,by simp [energy,hEig₀],hzero,hreal,hvec,?_⟩
  filter_upwards [hEmb.eventually hEv,hvec.continuousAt.eventually_ne (hzero.symm ▸ hun)] with t ht hne
  have hFull : P₀ t (vector t) = eig (t : ℂ) • M (vector t) := by
    have h := congrArg Subtype.val ht.2
    change (projectionCompression R hR (P (t : ℂ)) (v (t : ℂ)) : formGraph 0) =
      eig (t : ℂ) • (projectionCompression R hR M (v (t : ℂ)) : formGraph 0) at h
    rw [hEq,projectionCompression_apply_of_commutes R hR (P₀ t) (hComm E t),
      projectionCompression_apply_of_commutes R hR M hMComm] at h
    exact h
  have hRealPart : (inner ℂ (vector t) (P₀ t (vector t))).im = 0 := by
    have h := congrArg Complex.im
      ((inner_conj_symm (P₀ t (vector t)) (vector t)).trans (hSym t (vector t) (vector t)))
    change -(inner ℂ (vector t) (P₀ t (vector t))).im =
      (inner ℂ (vector t) (P₀ t (vector t))).im at h
    linarith only [h]
  have hNorm : ‖formGraphValue 0 (vector t)‖^2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (fun hz => hne (formGraph_zero_of_value_zero 0 (vector t) hz)))
  have hIm : (eig (t : ℂ)).im = 0 := by
    have hPair : inner ℂ (vector t) (eig (t : ℂ) • M (vector t)) =
        eig (t : ℂ)*inner ℂ (vector t) (M (vector t)) :=
      inner_smul_right (vector t) (M (vector t)) (eig (t : ℂ))
    rw [hFull,hPair,hMass,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add] at hRealPart
    exact (mul_eq_zero.mp hRealPart).resolve_right hNorm
  have hEigreal : ((eig (t : ℂ)).re : ℂ) = eig (t : ℂ) :=
    Complex.ext rfl (by simpa using hIm.symm)
  have hMassEq : formPencil A hA (energy t) (q t) (vector t) =
      P₀ t (vector t)-(eig (t : ℂ)) • M (vector t) := by
    simp only [energy,P₀,formPencil,Complex.ofReal_add,add_smul,sub_apply,
      smul_apply,add_apply,hEigreal,M]
    abel
  exact ⟨(mem_projectionRange_iff R _).mp (v (t : ℂ)).property,
     hne,hMassEq.trans (sub_eq_zero.mpr hFull)⟩

end PeriodicAcoustic.Class47
