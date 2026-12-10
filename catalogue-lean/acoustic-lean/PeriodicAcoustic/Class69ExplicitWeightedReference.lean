import PeriodicAcoustic.Class69WeightedReferenceConverse

/-! Retain the positive shift and its exact resolvent for identifying
the finite eigenspaces used in the Liouville diagonalization. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

structure WeightedTransverseReferenceData (m V : C(TransverseCell,ℝ)) where
  shift : ℝ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_bound : ∀ x, lower ≤ V x+shift*m x
  upper_bound : ∀ x, V x+shift*m x ≤ upper
  resolvent : TransverseL2 →L[ℂ] TransverseL2
  resolvent_compact : IsCompactOperator resolvent
  resolvent_selfAdjoint : IsSelfAdjoint resolvent
  resolvent_injective : Function.Injective resolvent
  resolved_fourier : ∀ f : TransverseL2, ∀ n : TransverseFrequency,
    (freeTransverseKinetic 0 n:ℂ)*mFourierCoeff (resolvent f) n+
      mFourierCoeff (transversePotential (fun x => V x+shift*m x)
        (V.continuous.add (continuous_const.mul m.continuous)) (resolvent f)) n = mFourierCoeff f n

theorem exists_weightedTransverseReferenceData (m V : C(TransverseCell,ℝ)) (hm : ∀ x, 0 < m x) :
    Nonempty (WeightedTransverseReferenceData m V) := by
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
  have hUpper (y : TransverseCell) : U y ≤ ‖U‖ := (le_abs_self _).trans (U.norm_coe_le_norm y)
  obtain ⟨R,hRC,hRS,hRI,hR⟩ := exists_positive_transverseKineticResolvent 0 U U.continuous 1 ‖U‖
    zero_lt_one hU hUpper
  exact ⟨⟨τ,1,‖U‖,zero_lt_one,hU,hUpper,R,hRC,hRS,hRI,hR⟩⟩

namespace WeightedTransverseReferenceData

variable {m V : C(TransverseCell,ℝ)} (D : WeightedTransverseReferenceData m V)

def compactOperator : TransverseL2 →L[ℂ] TransverseL2 :=
  transverseMassSqrt m * (D.resolvent * transverseMassSqrt m)

theorem compactOperator_compact : IsCompactOperator D.compactOperator :=
  (D.resolvent_compact.comp_clm (transverseMassSqrt m)).clm_comp (transverseMassSqrt m)

theorem compactOperator_selfAdjoint : IsSelfAdjoint D.compactOperator := by
  have hS : star (transverseMassSqrt m) = transverseMassSqrt m :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transversePotential_isSymmetric _ _)
  have hR : star D.resolvent = D.resolvent := D.resolvent_selfAdjoint
  change star _ = _
  simp only [compactOperator,star_mul,hS,hR,mul_assoc]

theorem compactOperator_injective (hm : ∀ x, 0 < m x) : Function.Injective D.compactOperator := by
  have hSI : Function.Injective (transverseMassSqrt m) := by
    intro f g h
    exact (transverseMassConjugation m hm).injective (by simpa only [transverseMassConjugation_apply] using h)
  exact hSI.comp (D.resolvent_injective.comp hSI)

theorem eigenvalue_real {μ : ℂ} {f : TransverseL2} (hf : f ≠ 0) (h : D.compactOperator f = μ • f) :
    (μ.re:ℂ) = μ := by
  have he := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp D.compactOperator_selfAdjoint) f f
  change inner ℂ (D.compactOperator f) f = inner ℂ f (D.compactOperator f) at he
  rw [h,inner_smul_left,inner_smul_right] at he
  have hs : conj μ = μ := mul_right_cancel₀ (fun hz => hf (inner_self_eq_zero.mp hz)) he
  have hi := congrArg Complex.im hs
  simp only [Complex.conj_im] at hi
  exact Complex.ext (by simp) (by simp only [Complex.ofReal_im]; linarith only [hi])

/-- Every nonzero compact eigenvector has an exact weighted weak
representative at the corresponding physical eigenvalue. -/
theorem weakMode_of_compactEigen (hm : ∀ x, 0 < m x) (μ : ℂ) (hμ : μ ≠ 0)
    (w : TransverseL2) (hw : w ≠ 0) (heig : D.compactOperator w = μ • w) :
    ∃ u : TransverseFormVector 0,
      transverseMassSqrt m u.val = w ∧ IsWeightedTransverseReferenceMode m V u (μ.re⁻¹-D.shift) := by
  let S := transverseMassSqrt m
  let e := transverseMassConjugation m hm
  let f := e.symm w
  have hSI : Function.Injective S := by
    intro f g h
    exact e.injective (by simpa only [e,transverseMassConjugation_apply,S] using h)
  have hS : S f = w := by
    have h := e.apply_symm_apply w
    simpa only [e,transverseMassConjugation_apply] using h
  have hRes : D.resolvent (S w) = μ • f := by
    apply hSI
    change D.compactOperator w = S (μ • f)
    rw [map_smul,hS]
    exact heig
  have hMass : S w = transversePotential m m.continuous f := by
    rw [← hS]
    exact transverseMassSqrt_sq_action m (fun x => (hm x).le) f
  let energy := μ.re⁻¹-D.shift
  have henergy : (energy:ℂ) = μ⁻¹-(D.shift:ℂ) := by
    rw [show energy = μ.re⁻¹-D.shift from rfl,Complex.ofReal_sub,Complex.ofReal_inv,D.eigenvalue_real hw heig]
  let g := (energy:ℂ) • transversePotential m m.continuous f-transversePotential V V.continuous f
  have hK (n : TransverseFrequency) : (freeTransverseKinetic 0 n:ℂ)*mFourierCoeff f n = mFourierCoeff g n := by
    have h := D.resolved_fourier (S w) n
    rw [hRes,hMass,map_smul,transversePotential_shift_mass] at h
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
  refine ⟨u,by rw [hu]; exact hS,fun v => ?_⟩
  rw [transverseWeakForm_one_kinetic 0 v u (hu.symm ▸ hDom),hFree,hu]
  simp only [g,inner_sub_right,inner_smul_right,inner_transversePotential_weightedPair]
  ring

theorem compactEigen_of_weakMode (hm : ∀ x, 0 ≤ m x) (μ : ℂ) (hμ : μ ≠ 0)
    (hμReal : (μ.re:ℂ) = μ) (u : TransverseFormVector 0)
    (h : IsWeightedTransverseReferenceMode m V u (μ.re⁻¹-D.shift)) :
    D.compactOperator (transverseMassSqrt m u.val) = μ • transverseMassSqrt m u.val := by
  have hc : μ * (((μ.re⁻¹-D.shift)+D.shift:ℝ):ℂ) = 1 := by
    rw [sub_add_cancel,Complex.ofReal_inv,hμReal,mul_inv_cancel₀ hμ]
  exact h.compact_eigen m V hm D.shift D.lower D.upper D.lower_pos D.lower_bound D.upper_bound
    D.resolvent D.resolved_fourier u _ μ hc

end WeightedTransverseReferenceData

end PeriodicAcoustic.Class69

