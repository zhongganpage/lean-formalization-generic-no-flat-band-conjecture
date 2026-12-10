import PeriodicAcoustic.Class71WeightedSignThreshold
import PeriodicAcoustic.Class67StationaryMatchedGap

/-! The fixed Fourier sign gives the sharp weighted axial supply in
optical coordinates, with the genuine stationary weight on the graph. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class43 Class66

attribute [local instance] circleHaarMeasureSpace

private theorem opticalL2_ext {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem realProfileMul_commutes_axialProjection (b : C(Cell,ℝ))
    (hb : AxiallyStationary b) (n : ℤ) (f : CellL2) :
    realProfileMul b (axialL2Projection n f) = axialL2Projection n (realProfileMul b f) := by
  let A : Field := fun x _ _ => b x
  let hA := continuous_boundedField (fun _ _ => b.continuous)
  have hs : AxiallyInvariant A := by
    intro t
    obtain ⟨r,rfl⟩ := Quotient.exists_rep t
    exact Eventually.of_forall fun x _ _ => hb x r
  have hEq (v : CellL2) : realProfileMul b v = fieldEntryCLM A hA 0 0 v := by
    apply Lp.ext
    filter_upwards [realProfileMul_ae b v,fieldEntryCLM_ae A hA 0 0 v] with x hL hR
    exact hL.trans hR.symm
  simp only [hEq,fieldEntryCLM_commutes_axial A hA hs]

private def opticalHalfMomentum (n : ℤ) : ℝ :=
  (2*Real.pi) * Class60.axialMomentum (1/2) n

private theorem opticalHalfMomentum_abs_lower (n : ℤ) : Real.pi ≤ |opticalHalfMomentum n| := by
  rw [opticalHalfMomentum,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have h := mul_le_mul_of_nonneg_left (Class67.abs_axialMomentum_half_le n) (by positivity : 0 ≤ 2*Real.pi)
  linarith only [h]

private theorem opticalHalfMomentum_sign_mul (n : ℤ) :
    Class60.axialMomentumSign (1/2) n * opticalHalfMomentum n = |opticalHalfMomentum n| := by
  unfold opticalHalfMomentum Class60.axialMomentumSign
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  by_cases h : 0 ≤ Class60.axialMomentum (1/2) n
  · rw [ite_eq_left h,one_mul,abs_of_nonneg h]
  · rw [ite_eq_right h,abs_of_nonpos (le_of_not_ge h)]
    ring

private theorem opticalAxialMomentum_coeff (u : formGraph 0) (n : Index) :
    mFourierCoeff (opticalAxialMomentum u) n =
      (opticalHalfMomentum (n 0) : ℂ) * mFourierCoeff (formGraphValue 0 u) n := by
  rw [← coefficientCLM_apply,opticalAxialMomentum,map_add,map_smul]
  simp only [coefficientCLM_apply,smul_eq_mul]
  have h : mFourierCoeff (formGraphGrad 0 0 u) n =
    (momentum 0 n 0 : ℂ) * mFourierCoeff (formGraphValue 0 u) n :=
    (mem_formGraph 0 _).mp u.property 0 n
  rw [h]
  simp only [momentum,Pi.zero_apply,add_zero,opticalHalfMomentum,Class60.axialMomentum,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_div,Complex.ofReal_one]
  ring

private theorem projected_opticalAxialMomentum (u : formGraph 0) (r : ℤ) :
    axialL2Projection r (opticalAxialMomentum u) =
      (opticalHalfMomentum r : ℂ) • axialL2Projection r (formGraphValue 0 u) := by
  apply opticalL2_ext
  intro n
  simp_rw [← coefficientCLM_apply]
  rw [map_smul]
  simp only [coefficientCLM_apply,axialL2Projection_coeff,opticalAxialMomentum_coeff,smul_eq_mul]
  by_cases h : n 0 = r <;> simp [h]

private theorem projected_opticalAxialSign (u : formGraph 0) (r : ℤ) :
    axialL2Projection r (formGraphValue 0 (matchedAxialGraphSign (1/2) u)) =
      (Class60.axialMomentumSign (1/2) r : ℂ) • axialL2Projection r (formGraphValue 0 u) := by
  apply opticalL2_ext
  intro n
  simp_rw [← coefficientCLM_apply]
  rw [map_smul]
  simp only [coefficientCLM_apply,axialL2Projection_coeff,matchedAxialGraphSign_coeff,smul_eq_mul]
  by_cases h : n 0 = r <;> simp [h]

/-- The signed axial anticommutator projected onto optical Fourier
coordinates supplies the exact local mass times (2\pi). -/
theorem opticalAxialTransportPairing_fourierSign_lower
    (bbar : C(Cell,ℝ)) (hb : AxiallyStationary bbar) (hbpos : ∀ x, 0 ≤ bbar x)
    (u : formGraph 0) :
    2*Real.pi*opticalWeightedMass bbar (formGraphValue 0 u) ≤
      (opticalAxialTransportPairing bbar (matchedAxialGraphSign (1/2) u) u).re := by
  let v := matchedAxialGraphSign (1/2) u
  let V := formGraphValue 0
  let P := opticalAxialMomentum
  let T := realProfileMul bbar
  let m (r : ℤ) := opticalWeightedMass bbar (axialL2Projection r (V u))
  have hp := axialL2Projection_operator_inner_hasSum T (realProfileMul_commutes_axialProjection bbar hb)
  have hM : HasSum m (opticalWeightedMass bbar (V u)) := by
    simpa only [m,T,inner_realProfileMul_self,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.hasSum (hp (V u) (V u))
  have hV : HasSum (fun r : ℤ => |opticalHalfMomentum r| * m r)
      (inner ℂ (P v) (T (V u))).re := by
    refine (Complex.reCLM.hasSum (hp (P v) (V u))).congr_fun (fun r => ?_)
    symm
    change (inner ℂ (axialL2Projection r (P v)) (T (axialL2Projection r (V u)))).re = _
    dsimp only [P,V,v]
    rw [projected_opticalAxialMomentum,projected_opticalAxialSign]
    simp only [inner_smul_left,Complex.conj_ofReal,T,inner_realProfileMul_self,
      Complex.mul_re,Complex.ofReal_re,Complex.mul_im,Complex.ofReal_im,zero_mul,sub_zero,add_zero,m]
    rw [← mul_assoc,mul_comm (opticalHalfMomentum r),opticalHalfMomentum_sign_mul]
  have hP : HasSum (fun r : ℤ => |opticalHalfMomentum r| * m r)
      (inner ℂ (V v) (T (P u))).re := by
    refine (Complex.reCLM.hasSum (hp (V v) (P u))).congr_fun (fun r => ?_)
    symm
    change (inner ℂ (axialL2Projection r (V v)) (T (axialL2Projection r (P u)))).re = _
    dsimp only [P,V,v]
    rw [projected_opticalAxialSign,projected_opticalAxialMomentum]
    simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,T,inner_realProfileMul_self,
      Complex.mul_re,Complex.ofReal_re,Complex.mul_im,Complex.ofReal_im,zero_mul,sub_zero,add_zero,m]
    rw [← mul_assoc,mul_comm (opticalHalfMomentum r),opticalHalfMomentum_sign_mul]
  have hLower (r : ℤ) : (2*Real.pi)*m r ≤ |opticalHalfMomentum r| * m r+|opticalHalfMomentum r| * m r := by
    have h := mul_le_mul_of_nonneg_right (opticalHalfMomentum_abs_lower r)
      (opticalWeightedMass_nonneg bbar hbpos (axialL2Projection r (V u)))
    linarith only [h]
  have hL := (hM.mul_left (2*Real.pi)).tsum_eq
  have hR := (hV.add hP).tsum_eq
  rw [opticalAxialTransportPairing,Complex.add_re,← hL,← hR]
  exact (hM.mul_left (2*Real.pi)).summable.tsum_le_tsum hLower (hV.add hP).summable

end PeriodicAcoustic.Class71
