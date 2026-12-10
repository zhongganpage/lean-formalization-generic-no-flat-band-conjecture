import PeriodicAcoustic.Class66MatchedPerturbation
import PeriodicAcoustic.Class48SignedGraphLimit
import PeriodicAcoustic.Class39OpticalFamilyCriterion

/-! The finite divided signed row form is exactly the signed pairing
of the matched axial operator on the physical weak graph. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class66

open Class37 Class60

attribute [local instance] circleHaarMeasureSpace

def matchedAxialGraphSign (a : ℝ) (u : formGraph 0) : formGraph 0 :=
  fourierSignGraph 0 (fun n => decide (axialMomentum a (n 0) < 0)) u

theorem matchedAxialGraphSign_coeff (a : ℝ) (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (matchedAxialGraphSign a u)) n =
      (axialMomentumSign a (n 0) : ℂ)*mFourierCoeff (formGraphValue 0 u) n := by
  unfold matchedAxialGraphSign
  rw [fourierSignGraph_value_coeff, axialMomentumSign]
  by_cases h : axialMomentum a (n 0) < 0
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

private theorem graph_eq_of_value_fourier {u v : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 u) n = mFourierCoeff (formGraphValue 0 v) n) :
    u = v := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem matchedAxialGraphSign_isometry (a : ℝ) : Isometry (matchedAxialGraphSign a) := by
  have hSub (u v : formGraph 0) :
      matchedAxialGraphSign a (u-v) = matchedAxialGraphSign a u-matchedAxialGraphSign a v := by
    apply graph_eq_of_value_fourier
    intro n
    have hc (f g : CellL2) : mFourierCoeff (f-g) n = mFourierCoeff f n - mFourierCoeff g n := by
      simp_rw [← coefficientCLM_apply]
      exact map_sub _ _ _
    simp only [map_sub,hc,matchedAxialGraphSign_coeff,mul_sub]
  refine Isometry.of_dist_eq fun u v => ?_
  rw [dist_eq_norm,dist_eq_norm,← hSub]
  exact fourierSignGraph_norm 0 _ _

theorem matchedAxialGraphSign_value_norm (a : ℝ) (u : formGraph 0) :
    ‖formGraphValue 0 (matchedAxialGraphSign a u)‖ = ‖formGraphValue 0 u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← mass_eq_norm, ← mass_eq_norm]
  unfold mass
  apply tsum_congr
  intro n
  rw [matchedAxialGraphSign_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : 0 ≤ axialMomentum a (n 0) <;> simp [axialMomentumSign,h]

theorem finiteAxialGraphSum (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    ∑ n ∈ J, axialProjection n u = u := by
  apply graph_eq_of_value_fourier
  intro n
  rw [← coefficientCLM_apply]
  simp only [map_sum, coefficientCLM_apply, axialProjection_value_coeff]
  by_cases hn : n 0 ∈ J
  · simp [hn]
  · rw [hu n hn]
    exact Finset.sum_eq_zero (fun r _ => by simp)

theorem matchedAxialGraphSign_finite (a : ℝ) (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    matchedAxialGraphSign a u = ∑ n ∈ J, (axialMomentumSign a n : ℂ) • axialProjection n u := by
  apply graph_eq_of_value_fourier
  intro n
  rw [matchedAxialGraphSign_coeff]
  simp_rw [← coefficientCLM_apply]
  simp only [map_sum,map_smul,coefficientCLM_apply,axialProjection_value_coeff,smul_eq_mul]
  by_cases hn : n 0 ∈ J
  · rw [Finset.sum_eq_single_of_mem (n 0) hn]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
  · rw [hu n hn,mul_zero]
    symm
    exact Finset.sum_eq_zero (fun r hr => by simp [show n 0 ≠ r from fun h => hn (h.symm ▸ hr)])

/-- The graph momentum divided by (2pi), plus the normalized real
axial phase. -/
def matchedNormalizedGraphMomentum (a : ℝ) : formGraph 0 →L[ℂ] CellL2 :=
  ((2*Real.pi : ℝ) : ℂ)⁻¹ • formGraphGrad 0 0 + (a : ℂ) • formGraphValue 0

theorem matchedNormalizedGraphMomentum_proj (a : ℝ) (u : formGraph 0) (n : ℤ) :
    matchedNormalizedGraphMomentum a (axialProjection n u) =
      (axialMomentum a n : ℂ) • formGraphValue 0 (axialProjection n u) := by
  rw [matchedNormalizedGraphMomentum,add_apply,smul_apply,smul_apply,axialProjection_first_grad]
  simp only [Pi.zero_apply,add_zero,Complex.ofReal_mul,Complex.ofReal_ofNat,
    smul_smul,← add_smul,axialMomentum,Complex.ofReal_add]
  have h : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The real axial square is frozen at the reference height while the
imaginary axial anticommutator keeps the actual height. -/
def matchedAxialGraphOperator (a θ₀ θ : ℝ) (T : CellL2 →L[ℂ] CellL2) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  let P := matchedNormalizedGraphMomentum a
  let V := formGraphValue 0
  P.adjoint.comp (T.comp P) - ((θ₀^2 : ℝ) : ℂ) • V.adjoint.comp (T.comp V) +
    (Complex.I * (θ : ℂ)) • (P.adjoint.comp (T.comp V) + V.adjoint.comp (T.comp P))

theorem matchedAxialGraphOperator_projected_pair (a θ₀ θ : ℝ) (T : CellL2 →L[ℂ] CellL2)
    (n m : ℤ) (v u : formGraph 0) :
    inner ℂ (axialProjection n v) (matchedAxialGraphOperator a θ₀ θ T (axialProjection m u)) =
      matchedAxialProduct (axialMomentum a n) (axialMomentum a m) θ₀ θ *
        inner ℂ (axialL2Projection n (formGraphValue 0 v)) (T (axialL2Projection m (formGraphValue 0 u))) := by
  have h₁ (c : ℂ) (x y : formGraph 0) : inner ℂ x (c • y) = c * inner ℂ x y :=
    inner_smul_right x y c
  have h₃ (c : ℂ) (x y : CellL2) : inner ℂ (c • x) y = conj c * inner ℂ x y :=
    inner_smul_left x y c
  simp only [matchedAxialGraphOperator, add_apply,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    inner_add_right,inner_sub_right,h₁,ContinuousLinearMap.adjoint_inner_right,
    matchedNormalizedGraphMomentum_proj,map_smul,h₃,Complex.conj_ofReal,axialProjection_value,
    matchedAxialProduct]
  push_cast
  ring

def matchedPhysicalSignedAxialForm (a θ₀ θ : ℝ) (T : CellL2 →L[ℂ] CellL2) (u : formGraph 0) : ℝ :=
  (inner ℂ (matchedAxialGraphSign a u) (matchedAxialGraphOperator a θ₀ θ T u)).im / θ

theorem matchedPhysicalSignedAxialForm_continuous (a θ₀ θ : ℝ) (T : CellL2 →L[ℂ] CellL2) :
    Continuous (matchedPhysicalSignedAxialForm a θ₀ θ T) :=
  (Complex.continuous_im.comp ((matchedAxialGraphSign_isometry a).continuous.inner
    (matchedAxialGraphOperator a θ₀ θ T).continuous)).div_const θ

private theorem divided_im_eq_real_polarization (θ : ℝ) (hθ : θ ≠ 0) (z : ℂ) :
    z.im/θ = ((z-conj z)/(2*Complex.I*(θ : ℂ))).re := by
  rw [Complex.div_re,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,
    Complex.re_ofNat,Complex.im_ofNat]
  field_simp
  ring

theorem matchedPhysicalSignedAxialForm_eq_finite (a θ₀ θ : ℝ) (hθ : θ ≠ 0)
    (T : CellL2 →L[ℂ] CellL2) (hT : IsSelfAdjoint T)
    (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    matchedPhysicalSignedAxialForm a θ₀ θ T u =
      matchedSignedAxialPairing a θ₀ θ J (fun n m => inner ℂ (axialL2Projection n (formGraphValue 0 u))
        (T (axialL2Projection m (formGraphValue 0 u)))) := by
  let P := matchedAxialGraphOperator a θ₀ θ T
  let Z (n m : ℤ) := (axialMomentumSign a n : ℂ)*inner ℂ (axialProjection n u) (P (axialProjection m u))
  let W := inner ℂ (matchedAxialGraphSign a u) (P u)
  have hW : W = ∑ n ∈ J, ∑ m ∈ J, Z n m := by
    change inner ℂ (matchedAxialGraphSign a u) (P u) = _
    rw [matchedAxialGraphSign_finite a J u hu]
    nth_rw 2 [← finiteAxialGraphSum J u hu]
    simp only [inner_sum,map_sum]
    calc
      _ = ∑ m ∈ J, ∑ n ∈ J, Z n m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [sum_inner J (fun n => (axialMomentumSign a n : ℂ) • axialProjection n u)
          (P (axialProjection m u))]
        apply Finset.sum_congr rfl
        intro n _
        simpa only [Complex.conj_ofReal,Z] using
          (inner_smul_left (𝕜 := ℂ) (axialProjection n u) (P (axialProjection m u)) (axialMomentumSign a n : ℂ))
      _ = _ := Finset.sum_comm
  have hWC : conj W = ∑ n ∈ J, ∑ m ∈ J, conj (Z m n) := by
    rw [hW,map_sum]
    simp only [map_sum]
    exact Finset.sum_comm
  have hEntry (n m : ℤ) :
      (Z n m-conj (Z m n))/(2*Complex.I*(θ : ℂ)) =
        matchedSignedFactor (axialMomentumSign a n) (axialMomentumSign a m)
          (axialMomentum a n) (axialMomentum a m) θ₀ θ *
        inner ℂ (axialL2Projection n (formGraphValue 0 u))
          (T (axialL2Projection m (formGraphValue 0 u))) := by
    let x := axialL2Projection n (formGraphValue 0 u)
    let y := axialL2Projection m (formGraphValue 0 u)
    have hSelf : T.adjoint = T := hT
    have hConj : conj (inner ℂ y (T x)) = inner ℂ x (T y) := by
      rw [inner_conj_symm, ← T.adjoint_inner_right, hSelf]
    have hm : matchedAxialProduct (axialMomentum a m) (axialMomentum a n) θ₀ θ =
        matchedAxialProduct (axialMomentum a n) (axialMomentum a m) θ₀ θ := by
      unfold matchedAxialProduct
      rw [mul_comm (axialMomentum a m),add_comm (axialMomentum a m)]
    dsimp only [Z,P]
    rw [matchedAxialGraphOperator_projected_pair, matchedAxialGraphOperator_projected_pair, hm]
    change (_-conj ((axialMomentumSign a m : ℂ)*(_*inner ℂ y (T x))))/_ = _
    simp only [map_mul,Complex.conj_ofReal,hConj,matchedSignedFactor]
    rw [← mul_div_right_comm, sub_mul]
    ring
  change W.im/θ = _
  rw [divided_im_eq_real_polarization θ hθ]
  unfold matchedSignedAxialPairing
  simp_rw [← hEntry,← Complex.re_sum,← Finset.sum_div,Finset.sum_sub_distrib,← hW,← hWC]

end PeriodicAcoustic.Class66
