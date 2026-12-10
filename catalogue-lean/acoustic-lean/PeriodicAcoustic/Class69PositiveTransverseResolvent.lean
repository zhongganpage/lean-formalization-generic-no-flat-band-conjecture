import PeriodicAcoustic.Class69CompactNeumannResolvent
import PeriodicAcoustic.Class69CompactHilbertDiagonal
import PeriodicAcoustic.Class49DirectEdgeGraphDomain

/-! The transverse Fourier kinetic plus a strictly positive continuous
potential has a compact symmetric injective inverse in the exact
physical value coordinates. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

private theorem freeKinetic_nonneg (β : TransversePhase) (m : TransverseFrequency) :
    0 ≤ freeTransverseKinetic β m := add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem freeKinetic_eq_freeEnergy (β : TransversePhase) (m : TransverseFrequency) :
    freeTransverseKinetic β m = Class37.freeTransverseEnergy 1 (2*Real.pi) β m := by
  simp only [freeTransverseKinetic,transverseMomentum,Class37.freeTransverseEnergy,transverseQuadratic,
    transverseLatticeShift,Fin.sum_univ_two,Matrix.one_apply,ite_true,ite_false,Fin.zero_ne_one,
    Ne.symm Fin.zero_ne_one,zero_mul,one_mul,zero_add,add_zero,Pi.add_apply]
  ring

private theorem shifted_weight_bound (β : TransversePhase) (s : ℝ) (hs : 0 < s) (m : TransverseFrequency) :
    |(freeTransverseKinetic β m+s)⁻¹| ≤ s⁻¹ := by
  have h := add_pos_of_nonneg_of_pos (freeKinetic_nonneg β m) hs
  rw [abs_of_pos (inv_pos.mpr h),inv_le_inv₀ h hs]
  exact le_add_of_nonneg_left (freeKinetic_nonneg β m)

def shiftedTransverseKineticInverse (β : TransversePhase) (s : ℝ) (hs : 0 < s) :
    TransverseL2 →L[ℂ] TransverseL2 :=
  hilbertDiagonal (mFourierBasis (d := Fin 2)) (fun m => (freeTransverseKinetic β m+s)⁻¹)
    s⁻¹ (inv_nonneg.mpr hs.le) (shifted_weight_bound β s hs)

theorem shiftedTransverseKineticInverse_coeff (β : TransversePhase) (s : ℝ) (hs : 0 < s)
    (f : TransverseL2) (m : TransverseFrequency) :
    mFourierCoeff (shiftedTransverseKineticInverse β s hs f) m =
      ((freeTransverseKinetic β m+s : ℝ)⁻¹:ℂ)*mFourierCoeff f m := by
  simp only [← mFourierBasis_repr,shiftedTransverseKineticInverse,hilbertDiagonal_coeff,Complex.ofReal_inv]

theorem shiftedTransverseKineticInverse_scaled_coeff (β : TransversePhase) (s : ℝ) (hs : 0 < s)
    (f : TransverseL2) (m : TransverseFrequency) :
    ((freeTransverseKinetic β m+s:ℝ):ℂ)*mFourierCoeff (shiftedTransverseKineticInverse β s hs f) m =
      mFourierCoeff f m := by
  rw [shiftedTransverseKineticInverse_coeff,← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (freeKinetic_nonneg β m) hs).ne'),
    one_mul]

theorem shiftedTransverseKineticInverse_isCompact (β : TransversePhase) (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (shiftedTransverseKineticInverse β s hs) := by
  classical
  apply hilbertDiagonal_isCompactOperator
  intro ε hε
  let S := Class37.freeTransverseShell 1 (2*Real.pi) 0 ε⁻¹ β
  have hS : S.Finite :=
    Class37.freeTransverseShell_finite 1 (a := 1) (by norm_num) (by positivity)
      (fun x => by
        simp only [transverseQuadratic,Fin.sum_univ_two,Matrix.one_apply,ite_true,ite_false,
          Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,zero_mul,one_mul,zero_add,add_zero,pow_two,le_refl])
      0 ε⁻¹ β
  refine ⟨hS.toFinset,fun m hm => ?_⟩
  have hOut : m ∉ S := by simpa only [Set.Finite.mem_toFinset] using hm
  have hE : ε⁻¹ < freeTransverseKinetic β m := by
    change ¬ |Class37.freeTransverseEnergy 1 (2*Real.pi) β m-0| ≤ ε⁻¹ at hOut
    rw [← freeKinetic_eq_freeEnergy,sub_zero,abs_of_nonneg (freeKinetic_nonneg β m)] at hOut
    exact lt_of_not_ge hOut
  have hB : 0 < freeTransverseKinetic β m+s := add_pos_of_nonneg_of_pos (freeKinetic_nonneg β m) hs
  rw [abs_of_pos (inv_pos.mpr hB),inv_le_iff_one_le_mul₀ hB,mul_comm]
  exact (inv_le_iff_one_le_mul₀ hε).mp (hE.le.trans (le_add_of_nonneg_right hs.le))

private theorem transversePotential_zero :
    transversePotential (fun _ => 0) continuous_const = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  change transversePotential (fun _ => 0) continuous_const f = 0
  apply Lp.ext
  filter_upwards [transversePotential_ae (fun _ => 0) continuous_const f,
    Lp.coeFn_zero ℂ 2 (volume : Measure TransverseCell)] with x hf hx
  rw [hf]
  simpa only [Pi.zero_apply,Complex.ofReal_zero,zero_mul] using hx.symm

private theorem transversePotential_sub_const (U : TransverseCell → ℝ) (hU : Continuous U)
    (c : ℝ) (f : TransverseL2) :
    transversePotential (fun x => U x-c) (hU.sub continuous_const) f =
      transversePotential U hU f-(c:ℂ) • f := by
  apply Lp.ext
  filter_upwards [transversePotential_ae (fun x => U x-c) (hU.sub continuous_const) f,
    transversePotential_ae U hU f,Lp.coeFn_sub (transversePotential U hU f) ((c:ℂ) • f),
    Lp.coeFn_smul (c:ℂ) f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃]
  change ((U x-c:ℝ):ℂ)*f x = transversePotential U hU f x - ((c:ℂ) • f) x
  rw [h₂,h₄,Complex.ofReal_sub]
  change _ = (U x:ℂ)*f x-(c:ℂ)*f x
  ring

/-- The actual Fourier kinetic equation is solved on every right-hand
side. The shift can be made anywhere between a positive lower bound
and the common upper bound for the potential. -/
theorem exists_positive_transverseKineticResolvent (β : TransversePhase)
    (U : TransverseCell → ℝ) (hU : Continuous U) (l c : ℝ) (hl : 0 < l)
    (hlo : ∀ x, l ≤ U x) (hhi : ∀ x, U x ≤ c) :
    ∃ R : TransverseL2 →L[ℂ] TransverseL2,
      IsCompactOperator R ∧ IsSelfAdjoint R ∧ Function.Injective R ∧
      ∀ f : TransverseL2, ∀ m : TransverseFrequency,
        (freeTransverseKinetic β m:ℂ)*mFourierCoeff (R f) m +
          mFourierCoeff (transversePotential U hU (R f)) m = mFourierCoeff f m := by
  have hc : 0 < c := hl.trans_le ((hlo 0).trans (hhi 0))
  let W := transversePotential (fun x => U x-c) (hU.sub continuous_const)
  let P := shiftedTransverseKineticInverse β c hc
  have hW : ‖W‖ ≤ c-l := by
    have h := transversePotential_sub_norm_le (fun x => U x-c) (fun _ => 0) (hU.sub continuous_const)
      continuous_const (sub_nonneg.mpr ((hlo 0).trans (hhi 0)))
      (fun x => by rw [sub_zero,abs_of_nonpos (sub_nonpos.mpr (hhi x))]; linarith only [hlo x])
    simpa only [transversePotential_zero,sub_zero] using h
  have hP : ‖P‖ ≤ c⁻¹ := hilbertDiagonal_opNorm_le _ _ _ _ _
  have hSmall : ‖P‖*‖W‖ < 1 := calc
    _ ≤ c⁻¹*(c-l) := mul_le_mul hP hW (norm_nonneg _) (inv_nonneg.mpr hc.le)
    _ < _ := by rw [inv_mul_eq_div]; exact (div_lt_one hc).mpr (sub_lt_self _ hl)
  have hPInj : Function.Injective P := by
    intro f g he
    apply (mFourierBasis (d := Fin 2)).repr.injective
    apply lp.ext
    funext m
    simp only [mFourierBasis_repr]
    rw [← shiftedTransverseKineticInverse_scaled_coeff β c hc f m,
      ← shiftedTransverseKineticInverse_scaled_coeff β c hc g m]
    rw [show shiftedTransverseKineticInverse β c hc f = shiftedTransverseKineticInverse β c hc g from he]
  obtain ⟨R,hRC,hRS,hRI,hEq⟩ := exists_compact_selfAdjoint_neumann_resolvent P W
    (shiftedTransverseKineticInverse_isCompact β c hc)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hilbertDiagonal_isSymmetric _ _ _ _ _))
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transversePotential_isSymmetric _ _))
    hPInj hSmall
  refine ⟨R,hRC,hRS,hRI,fun f m => ?_⟩
  have hh := shiftedTransverseKineticInverse_scaled_coeff β c hc (f-W (R f)) m
  rw [← hEq f] at hh
  change _ = mFourierCoeff (f-transversePotential (fun x => U x-c) (hU.sub continuous_const) (R f)) m at hh
  rw [transversePotential_sub_const U hU c (R f)] at hh
  simp only [← mFourierBasis_repr,map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Complex.ofReal_add] at hh ⊢
  linear_combination hh

end PeriodicAcoustic.Class69

