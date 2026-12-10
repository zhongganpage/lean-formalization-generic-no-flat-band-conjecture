import PeriodicAcoustic.Class69PositiveTransverseResolvent
import PeriodicAcoustic.Class69TransverseKineticWeak
import PeriodicAcoustic.Class69CompactEigenBlocks

/-! The shifted compact weighted transverse reference and its exact
weak eigenmodes on the true torus Sobolev graph. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus Set
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

theorem transverseMassSqrt_sq_action (m : C(TransverseCell,ℝ)) (hm : ∀ x, 0 ≤ m x)
    (f : TransverseL2) :
    transverseMassSqrt m (transverseMassSqrt m f) = transversePotential m m.continuous f := by
  apply Lp.ext
  filter_upwards [transversePotential_ae (fun x => Real.sqrt (m x)) m.continuous.sqrt (transverseMassSqrt m f),
    transversePotential_ae (fun x => Real.sqrt (m x)) m.continuous.sqrt f,
    transversePotential_ae m m.continuous f] with x hv hu hw
  change transverseMassSqrt m (transverseMassSqrt m f) x =
    (Real.sqrt (m x):ℂ)*transverseMassSqrt m f x at hv
  change transverseMassSqrt m f x = (Real.sqrt (m x):ℂ)*f x at hu
  rw [hv,hu,hw,← mul_assoc,← Complex.ofReal_mul,Real.mul_self_sqrt (hm x)]

private theorem transversePotential_add_smul_action (m V : C(TransverseCell,ℝ)) (τ : ℝ)
    (f : TransverseL2) :
    transversePotential (fun x => V x+τ*m x) (V.continuous.add (continuous_const.mul m.continuous)) f =
      transversePotential V V.continuous f+(τ:ℂ) • transversePotential m m.continuous f := by
  let U := transversePotential V V.continuous f
  let M := transversePotential m m.continuous f
  apply Lp.ext
  filter_upwards [transversePotential_ae (fun x => V x+τ*m x) (V.continuous.add
    (continuous_const.mul m.continuous)) f,transversePotential_ae V V.continuous f,
    transversePotential_ae m m.continuous f,Lp.coeFn_add U ((τ:ℂ) • M),Lp.coeFn_smul (τ:ℂ) M]
    with x h hU hM hAdd hSc
  change U x = (V x:ℂ)*f x at hU
  change M x = (m x:ℂ)*f x at hM
  rw [h,hAdd]
  change ((V x+τ*m x:ℝ):ℂ)*f x = U x+((τ:ℂ) • M) x
  rw [hSc]
  change _ = U x+(τ:ℂ)*M x
  rw [hU,hM,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem inner_transversePotential_weightedPair (m : C(TransverseCell,ℝ)) (v u : TransverseL2) :
    inner ℂ v (transversePotential m m.continuous u) = transverseWeightedPair m v u := by
  rw [inner_transversePotential,transverseWeightedPair]
  apply integral_congr_ae
  filter_upwards with x
  simp only [RCLike.inner_apply']
  ring

/-- The weak weighted mode with exact source stiffness and potential. -/
def IsWeightedTransverseReferenceMode (m V : C(TransverseCell,ℝ))
    (u : TransverseFormVector 0) (energy : ℝ) : Prop :=
  ∀ v : TransverseFormVector 0,
    transverseWeakForm (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) v u +
      inner ℂ v.val (transversePotential V V.continuous u.val) =
        (energy:ℂ)*transverseWeightedPair m v.val u.val

private theorem complex_real_of_selfAdjoint_eigen (T : TransverseL2 →L[ℂ] TransverseL2)
    (hT : IsSelfAdjoint T) {μ : ℂ} {f : TransverseL2} (hf : f ≠ 0) (h : T f = μ • f) :
    (μ.re:ℂ) = μ := by
  have he := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) f f
  change inner ℂ (T f) f = inner ℂ f (T f) at he
  rw [h,inner_smul_left,inner_smul_right] at he
  have hs : conj μ = μ := mul_right_cancel₀ (fun hz => hf (inner_self_eq_zero.mp hz)) he
  have hi := congrArg Complex.im hs
  simp only [Complex.conj_im] at hi
  exact Complex.ext (by simp) (by simp only [Complex.ofReal_im]; linarith only [hi])

theorem exists_weightedTransverseReferenceCompact (m V : C(TransverseCell,ℝ)) (hm : ∀ x, 0 < m x) :
    ∃ T : TransverseL2 →L[ℂ] TransverseL2,
      IsCompactOperator T ∧ IsSelfAdjoint T ∧ Function.Injective T ∧
        ∀ μ : ℂ, μ ≠ 0 → ∀ w : TransverseL2, w ≠ 0 → T w = μ • w →
          ∃ (u : TransverseFormVector 0) (energy : ℝ),
            transverseMassSqrt m u.val = w ∧ IsWeightedTransverseReferenceMode m V u energy := by
  obtain ⟨x,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set TransverseCell).Nonempty) m.continuous.continuousOn
  let τ := (‖V‖+1)/m x
  have hτ : 0 < τ := div_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one) (hm x)
  have hτx : τ*m x = ‖V‖+1 := div_mul_cancel₀ _ (hm x).ne'
  let U : C(TransverseCell,ℝ) := ⟨fun x => V x+τ*m x,V.continuous.add (continuous_const.mul m.continuous)⟩
  have hU (y : TransverseCell) : 1 ≤ U y := by
    have hv : -‖V‖ ≤ V y := (abs_le.mp (V.norm_coe_le_norm y)).1
    have hz := mul_le_mul_of_nonneg_left (hmin (mem_univ y)) hτ.le
    change 1 ≤ V y+τ*m y
    linarith only [hv,hz,hτx]
  obtain ⟨R,hRC,hRS,hRI,hR⟩ := exists_positive_transverseKineticResolvent 0 U U.continuous 1 ‖U‖
    zero_lt_one hU (fun y => (le_abs_self _).trans (U.norm_coe_le_norm y))
  let S := transverseMassSqrt m
  let e := transverseMassConjugation m hm
  let T := S*(R*S)
  have hSS : star S = S :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transversePotential_isSymmetric _ _)
  have hRstar : star R = R := hRS
  have hTS : IsSelfAdjoint T := by
    change star (S*(R*S)) = S*(R*S)
    simp only [star_mul,hSS,hRstar,mul_assoc]
  have hSI : Function.Injective S := by
    intro f g h
    exact e.injective (by simpa only [e,transverseMassConjugation_apply,S] using h)
  refine ⟨T,(hRC.comp_clm S).clm_comp S,hTS,hSI.comp (hRI.comp hSI),?_⟩
  intro μ hμ w hw heig
  let f := e.symm w
  have hS : S f = w := by
    have h := e.apply_symm_apply w
    simpa only [e,transverseMassConjugation_apply] using h
  have hRes : R (S w) = μ • f := by
    apply hSI
    change T w = S (μ • f)
    rw [map_smul,hS]
    exact heig
  have hMass : S w = transversePotential m m.continuous f := by
    rw [← hS]
    exact transverseMassSqrt_sq_action m (fun x => (hm x).le) f
  let energy := μ.re⁻¹-τ
  have henergy : (energy:ℂ) = μ⁻¹-(τ:ℂ) := by
    rw [show energy = μ.re⁻¹-τ from rfl,Complex.ofReal_sub,Complex.ofReal_inv,
      complex_real_of_selfAdjoint_eigen T hTS hw heig]
  let g := (energy:ℂ) • transversePotential m m.continuous f-transversePotential V V.continuous f
  have hK (n : TransverseFrequency) : (freeTransverseKinetic 0 n:ℂ)*mFourierCoeff f n = mFourierCoeff g n := by
    have h := hR (S w) n
    rw [hRes,hMass] at h
    change _+mFourierCoeff (transversePotential (fun x => V x+τ*m x)
      (V.continuous.add (continuous_const.mul m.continuous)) (μ • f)) n = _ at h
    rw [map_smul,transversePotential_add_smul_action] at h
    simp only [g,← mFourierBasis_repr,map_add,map_sub,map_smul,lp.coeFn_add,lp.coeFn_sub,
      lp.coeFn_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
    rw [henergy]
    apply mul_left_cancel₀ hμ
    field_simp
    linear_combination h
  have hDom := freeTransverseKineticDomain_of_coeff_eq 0 f g hK
  obtain ⟨u,hu⟩ := (transverseFormVector_val_iff_periodicH1 0 f).mpr
    (freeTransverseKineticDomain_periodicH1_zero f hDom)
  have hFree : freeTransverseKineticApply 0 u.val (hu.symm ▸ hDom) = g := by
    apply (mFourierBasis (d := Fin 2)).repr.injective
    apply lp.ext
    funext n
    rw [mFourierBasis_repr,mFourierBasis_repr,freeTransverseKineticApply_coeff,hu]
    exact hK n
  refine ⟨u,energy,by rw [hu]; exact hS,fun v => ?_⟩
  rw [transverseWeakForm_one_kinetic 0 v u (hu.symm ▸ hDom),hFree,hu]
  simp only [g,inner_sub_right,inner_smul_right,inner_transversePotential_weightedPair]
  ring

end PeriodicAcoustic.Class69

