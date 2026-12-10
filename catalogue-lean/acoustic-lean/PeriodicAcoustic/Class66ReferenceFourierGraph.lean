import PeriodicAcoustic.Class66MatchedPhysicalSigned
import PeriodicAcoustic.Class66MatchedLocalization
import PeriodicAcoustic.Class60CentralSupport
import PeriodicAcoustic.Class53RetainedExterior
import Mathlib.Analysis.Normed.Group.Tannery

/-! The matched reference Fourier form is the exact divided signed
form of the physical graph operator. -/

noncomputable section

open Filter UnitAddTorus
open scoped BigOperators Topology ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class66

open Class60

attribute [local instance] circleHaarMeasureSpace

theorem matchedReferenceSignedFourierForm_eq_finite_of_support (A : TrigTensor) (a θ₀ θ : ℝ)
    (F : Finset Index) (f : Index → ℂ) (hf : ∀ n ∉ F, f n = 0) :
    matchedReferenceSignedFourierForm A a θ₀ θ f = matchedReferenceSignedFiniteForm A a θ₀ θ F f := by
  classical
  let q (n m : Index) := (conj (f n)*matchedReferenceSignedEntry A a θ₀ θ n m*f m).re
  change (∑ g ∈ stationaryShifts A, ∑' n : Index, q n (n-g)) = ∑ n ∈ F, ∑ m ∈ F, q n m
  have hzero (n m : Index) (h : m ∉ A.outgoing n) : q n m = 0 := by
    have hg : n-m ∉ stationaryShifts A := by
      intro hg
      apply h
      rw [← stationaryShifts_image]
      exact Finset.mem_image.mpr ⟨n-m,hg,sub_sub_cancel _ _⟩
    simp only [q,matchedReferenceSignedEntry,stationaryCoefficient_eq_zero_outside A _ hg,
      mul_zero,zero_mul,Complex.zero_re]
  calc
    _ = ∑ g ∈ stationaryShifts A, ∑ n ∈ F, q n (n-g) := by
      apply Finset.sum_congr rfl
      intro g _
      apply tsum_eq_sum
      intro n hn
      simp only [q,hf n hn,map_zero,zero_mul,Complex.zero_re]
    _ = ∑ n ∈ F, ∑ g ∈ stationaryShifts A, q n (n-g) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      have h₀ : (∑ g ∈ stationaryShifts A, q n (n-g)) = ∑ m ∈ A.outgoing n, q n m := by
        rw [← stationaryShifts_image,Finset.sum_image (fun _ _ _ _ h => sub_right_inj.mp h)]
      have h₁ : (∑ m ∈ A.outgoing n ∩ F, q n m) = ∑ m ∈ A.outgoing n, q n m := by
        apply Finset.sum_subset Finset.inter_subset_left
        intro m hm hmf
        have hm' : m ∉ F := fun he => hmf (Finset.mem_inter.mpr ⟨hm,he⟩)
        simp only [q,hf m hm',mul_zero,Complex.zero_re]
      have h₂ : (∑ m ∈ A.outgoing n ∩ F, q n m) = ∑ m ∈ F, q n m :=
        Finset.sum_subset Finset.inter_subset_right (fun m hm hmf =>
          hzero n m (fun ha => hmf (Finset.mem_inter.mpr ⟨ha,hm⟩)))
      exact h₀.trans (h₁.symm.trans h₂)

private theorem matchedReferenceTerm_norm_le (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (f : Index → ℂ) (n g : Index) :
    ‖matchedReferenceSignedFourierTerm A a θ₀ θ f n g‖ ≤ ‖stationarySignedFourierTerm A a θ₀ f n g‖ := by
  have hp := hθ₀.trans_le hθ
  unfold matchedReferenceSignedFourierTerm stationarySignedFourierTerm
  rw [matchedReferenceSignedEntry_eq_mul A a θ₀ θ hθ₀.ne' hp.ne']
  by_cases h : axialMomentumSign a (n 0) = axialMomentumSign a ((n-g) 0)
  · rw [ite_eq_left h,Complex.ofReal_one,one_mul]
  · rw [ite_eq_right h]
    let z := conj (f n)*stationarySignedFourierEntry A a θ₀ n (n-g)*f (n-g)
    have he : conj (f n) * (((θ₀ : ℂ)/(θ : ℂ))*stationarySignedFourierEntry A a θ₀ n (n-g))*
        f (n-g) = ((θ₀/θ : ℝ) : ℂ)*z := by
      rw [Complex.ofReal_div]
      dsimp only [z]
      ring
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_mul,
      Real.norm_of_nonneg (div_nonneg hθ₀.le hp.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr hθ)

theorem tendsto_matchedReferenceSignedFiniteForm (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (u : formGraph 0) :
    let f := mFourierCoeff (formGraphValue 0 u)
    Tendsto (fun F : Finset Index => matchedReferenceSignedFiniteForm A a θ₀ θ F f) atTop
      (𝓝 (matchedReferenceSignedFourierForm A a θ₀ θ f)) := by
  classical
  let f := mFourierCoeff (formGraphValue 0 u)
  let c (F : Finset Index) (n : Index) := if n ∈ F then f n else 0
  have hEq (F : Finset Index) :
      matchedReferenceSignedFiniteForm A a θ₀ θ F f = matchedReferenceSignedFourierForm A a θ₀ θ (c F) := by
    rw [matchedReferenceSignedFourierForm_eq_finite_of_support A a θ₀ θ F (c F) (fun n hn => by simp [c,hn])]
    unfold matchedReferenceSignedFiniteForm
    exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => by
      simp only [c,ite_eq_left hn,ite_eq_left hm]
  change Tendsto (fun F : Finset Index => matchedReferenceSignedFiniteForm A a θ₀ θ F f) atTop
    (𝓝 (matchedReferenceSignedFourierForm A a θ₀ θ f))
  simp_rw [hEq,matchedReferenceSignedFourierForm]
  apply tendsto_finsetSum
  intro g _
  have hs : Summable fun n => ‖matchedReferenceSignedFourierTerm A a θ₀ θ f n g‖ :=
    (stationarySignedFourierTerm_summable_norm A a θ₀ hθ₀.ne' u g).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => matchedReferenceTerm_norm_le A a θ₀ θ hθ₀ hθ f n g)
  apply tendsto_tsum_of_dominated_convergence hs
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({n,n-g} : Finset Index)] with F hF
    have hn : n ∈ F := hF (by simp)
    have hm : n-g ∈ F := hF (by simp)
    simp only [matchedReferenceSignedFourierTerm,c,ite_eq_left hn,ite_eq_left hm]
  · apply Eventually.of_forall
    intro F n
    by_cases hn : n ∈ F <;> by_cases hm : n-g ∈ F <;>
      simp only [matchedReferenceSignedFourierTerm,c,hn,hm,ite_true,ite_false,map_zero,
        zero_mul,mul_zero,Complex.zero_re,norm_zero,norm_nonneg,le_refl]

private theorem matchedNormalizedGraphMomentum_mode (a : ℝ) (n : Index) :
    matchedNormalizedGraphMomentum a (phaseGraphMode 0 n) =
      (axialMomentum a (n 0) : ℂ) • mFourierBasis n := by
  rw [matchedNormalizedGraphMomentum,add_apply,smul_apply,smul_apply,phaseGraphMode_grad,phaseGraphMode_value]
  simp only [momentum,Pi.zero_apply,add_zero,Complex.ofReal_mul,Complex.ofReal_ofNat,
    smul_smul,← add_smul,axialMomentum,Complex.ofReal_add]
  have h : (2 : ℂ)*(Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]

private theorem matchedAxialGraphOperator_mode_pair (A : TrigTensor) (a θ₀ θ : ℝ) (n m : Index) :
    let α := fun x => A.field x 0 0
    inner ℂ (phaseGraphMode 0 n)
      (matchedAxialGraphOperator a θ₀ θ (Class43.axialProfileMultiplier α (A.field_continuous 0 0))
        (phaseGraphMode 0 m)) =
      matchedAxialProduct (axialMomentum a (n 0)) (axialMomentum a (m 0)) θ₀ θ * A.coefficient (n-m) 0 0 := by
  dsimp only
  rw [matchedAxialGraphOperator_pair]
  have h₂ (c : ℂ) (x y : CellL2) : inner ℂ x (c • y) = c*inner ℂ x y := inner_smul_right x y c
  have h₃ (c : ℂ) (x y : CellL2) : inner ℂ (c • x) y = conj c*inner ℂ x y := inner_smul_left x y c
  simp only [matchedNormalizedGraphMomentum_mode,phaseGraphMode_value,map_smul,h₂,h₃,
    Complex.conj_ofReal,Class43.inner_axialProfileMultiplier_modes,matchedAxialProduct]
  unfold Class43.axialProfileCoeff
  rw [A.coefficient_eq_integral]
  push_cast
  ring

private theorem modeSum_value_coeff (F : Finset Index) (v : Index → ℂ) (n : Index) :
    mFourierCoeff (formGraphValue 0 (∑ m ∈ F, v m • phaseGraphMode 0 m)) n =
      if n ∈ F then v n else 0 := by
  rw [← coefficientCLM_apply]
  simp only [map_sum,map_smul,coefficientCLM_apply,smul_eq_mul]
  simp_rw [show ∀ m : Index, mFourierCoeff (formGraphValue 0 (phaseGraphMode 0 m)) n =
    if n = m then 1 else 0 by
      intro m
      rw [phaseGraphMode_value,← mFourierBasis_repr,HilbertBasis.repr_self]
      simp [lp.single_apply,Pi.single,Function.update_apply]]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]

private theorem matchedAxialGraphSign_modeSum (a : ℝ) (F : Finset Index) (v : Index → ℂ) :
    matchedAxialGraphSign a (∑ n ∈ F, v n • phaseGraphMode 0 n) =
      ∑ n ∈ F, ((axialMomentumSign a (n 0) : ℂ)*v n) • phaseGraphMode 0 n := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,matchedAxialGraphSign_coeff,modeSum_value_coeff,mul_ite,mul_zero]

private theorem finite_matchedGraphSign_pair_eq (A : TrigTensor) (a θ₀ θ : ℝ) (hθ : θ ≠ 0)
    (F : Finset Index) (f : Index → ℂ) :
    let α := fun x => A.field x 0 0
    matchedPhysicalSignedAxialForm a θ₀ θ (Class43.axialProfileMultiplier α (A.field_continuous 0 0))
      (∑ n ∈ F, f n • phaseGraphMode 0 n) = matchedReferenceSignedFiniteForm A a θ₀ θ F f := by
  let α := fun x => A.field x 0 0
  let P := matchedAxialGraphOperator a θ₀ θ (Class43.axialProfileMultiplier α (A.field_continuous 0 0))
  let u := ∑ n ∈ F, f n • phaseGraphMode 0 n
  let Z (n m : Index) := (axialMomentumSign a (n 0) : ℂ)*conj (f n)*
    inner ℂ (phaseGraphMode 0 n) (P (phaseGraphMode 0 m))*f m
  let W := inner ℂ (matchedAxialGraphSign a u) (P u)
  have hW : W = ∑ n ∈ F, ∑ m ∈ F, Z n m := by
    change inner ℂ (matchedAxialGraphSign a u) (P u) = _
    rw [show matchedAxialGraphSign a u =
      ∑ n ∈ F, ((axialMomentumSign a (n 0) : ℂ)*f n) • phaseGraphMode 0 n from
        matchedAxialGraphSign_modeSum a F f]
    simp only [u,map_sum,map_smul,inner_sum]
    calc
      _ = ∑ m ∈ F, ∑ n ∈ F, Z n m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro n _
        rw [inner_smul_left (𝕜 := ℂ) (phaseGraphMode 0 n) (f m • P (phaseGraphMode 0 m))
            ((axialMomentumSign a (n 0) : ℂ)*f n),
          inner_smul_right (𝕜 := ℂ) (phaseGraphMode 0 n) (P (phaseGraphMode 0 m)) (f m)]
        simp only [Z,map_mul,Complex.conj_ofReal]
        ring
      _ = _ := Finset.sum_comm
  have hWC : conj W = ∑ n ∈ F, ∑ m ∈ F, conj (Z m n) := by
    rw [hW,map_sum]
    simp only [map_sum]
    exact Finset.sum_comm
  have hEntry (n m : Index) :
      (Z n m-conj (Z m n))/(2*Complex.I*(θ : ℂ)) =
        conj (f n)*matchedReferenceSignedEntry A a θ₀ θ n m*f m := by
    dsimp only [Z,P,α]
    rw [matchedAxialGraphOperator_mode_pair,matchedAxialGraphOperator_mode_pair]
    rw [show m-n = -(n-m) by abel,A.coefficient_neg,
      show matchedAxialProduct (axialMomentum a (m 0)) (axialMomentum a (n 0)) θ₀ θ =
        matchedAxialProduct (axialMomentum a (n 0)) (axialMomentum a (m 0)) θ₀ θ by
          unfold matchedAxialProduct
          rw [mul_comm (axialMomentum a (m 0)),add_comm (axialMomentum a (m 0))]]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj,matchedReferenceSignedEntry,matchedSignedFactor]
    have hden : 2*Complex.I*(θ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hθ)
    field_simp [hden]
  have hImag (z : ℂ) : z.im/θ = ((z-conj z)/(2*Complex.I*(θ : ℂ))).re := by
    rw [Complex.div_re,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,
      Complex.re_ofNat,Complex.im_ofNat]
    field_simp
    ring
  change W.im/θ = _
  rw [hImag]
  unfold matchedReferenceSignedFiniteForm
  simp_rw [← hEntry,← Complex.re_sum,← Finset.sum_div,Finset.sum_sub_distrib,← hW,← hWC]

/-- The full shift sum and the normalized physical graph form agree
at every matching height, with no assumption of finite Fourier support. -/
theorem matchedPhysicalSignedAxialForm_eq_referenceFourier (A : TrigTensor) (a θ₀ θ : ℝ)
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (u : formGraph 0) :
    let α := fun x => A.field x 0 0
    matchedPhysicalSignedAxialForm a θ₀ θ (Class43.axialProfileMultiplier α (A.field_continuous 0 0)) u =
      matchedReferenceSignedFourierForm A a θ₀ θ (mFourierCoeff (formGraphValue 0 u)) := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let T := Class43.axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0)
  let U (F : Finset Index) := ∑ n ∈ F, f n • phaseGraphMode 0 n
  have hU : Tendsto U atTop (𝓝 u) := hasSum_phaseGraphMode 0 u
  have hF : Tendsto (fun F : Finset Index => matchedReferenceSignedFiniteForm A a θ₀ θ F f) atTop
      (𝓝 (matchedPhysicalSignedAxialForm a θ₀ θ T u)) := by
    apply ((matchedPhysicalSignedAxialForm_continuous a θ₀ θ T).continuousAt.tendsto.comp hU).congr
    intro F
    exact finite_matchedGraphSign_pair_eq A a θ₀ θ (hθ₀.trans_le hθ).ne' F f
  exact tendsto_nhds_unique hF (tendsto_matchedReferenceSignedFiniteForm A a θ₀ θ hθ₀ hθ u)

end PeriodicAcoustic.Class66
