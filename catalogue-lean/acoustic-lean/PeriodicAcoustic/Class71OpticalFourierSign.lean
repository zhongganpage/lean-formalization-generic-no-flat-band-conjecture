import PeriodicAcoustic.Class71WeightedSignThreshold
import PeriodicAcoustic.Class66MatchedAxialGraph

/-! The bounded Fourier sign on (L^2) and on the weak graph uses the
same axial half-period multiplier. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class66

attribute [local instance] circleHaarMeasureSpace

private def opticalSignWeight (n : ℤ) : ℝ := Class60.axialMomentumSign (1/2) n

private theorem abs_opticalSignWeight (n : ℤ) : |opticalSignWeight n| = 1 := by
  unfold opticalSignWeight Class60.axialMomentumSign
  split <;> norm_num

private theorem opticalSignL2_ext {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private def opticalSignL2Value (f : CellL2) : CellL2 :=
  synthesizeL2 (fun n => (opticalSignWeight (n 0) : ℂ)*mFourierCoeff f n) (by
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_opticalSignWeight,one_mul] using
      (hasSum_sq_mFourierCoeff f).summable)

private theorem opticalSignL2Value_coeff (f : CellL2) (n : Index) :
    mFourierCoeff (opticalSignL2Value f) n =
      (opticalSignWeight (n 0) : ℂ)*mFourierCoeff f n :=
  fourierCoeff_synthesizeL2 ..

private theorem opticalSignL2Value_norm (f : CellL2) : ‖opticalSignL2Value f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← mass_eq_norm,mass,opticalSignL2Value_coeff,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_opticalSignWeight,one_mul]

def opticalFourierSignL2 : CellL2 →L[ℂ] CellL2 := by
  let L : CellL2 →ₗ[ℂ] CellL2 :=
    { toFun := opticalSignL2Value
      map_add' := by
        intro f g
        apply opticalSignL2_ext
        intro n
        change mFourierCoeff (opticalSignL2Value (f+g)) n =
          mFourierCoeff (opticalSignL2Value f+opticalSignL2Value g) n
        have hAdd (u v : CellL2) :
            mFourierCoeff (u+v) n = mFourierCoeff u n+mFourierCoeff v n := by
          simpa only [coefficientCLM_apply] using (coefficientCLM n).map_add u v
        simp only [opticalSignL2Value_coeff,hAdd,mul_add]
      map_smul' := by
        intro a f
        apply opticalSignL2_ext
        intro n
        change mFourierCoeff (opticalSignL2Value (a • f)) n =
          mFourierCoeff (a • opticalSignL2Value f) n
        have hSmul (u : CellL2) : mFourierCoeff (a • u) n = a*mFourierCoeff u n :=
          by simpa only [coefficientCLM_apply,smul_eq_mul] using (coefficientCLM n).map_smul a u
        simp only [opticalSignL2Value_coeff,hSmul,mul_left_comm] }
  exact L.mkContinuous 1 (fun f => by simpa only [L,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using
    (opticalSignL2Value_norm f).le)

theorem opticalFourierSignL2_coeff (f : CellL2) (n : Index) :
    mFourierCoeff (opticalFourierSignL2 f) n = (Class60.axialMomentumSign (1/2) (n 0) : ℂ)*mFourierCoeff f n :=
  opticalSignL2Value_coeff f n

theorem opticalFourierSignL2_norm (f : CellL2) : ‖opticalFourierSignL2 f‖ = ‖f‖ :=
  opticalSignL2Value_norm f

theorem opticalFourierSignL2_isSymmetric :
    opticalFourierSignL2.toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (opticalFourierSignL2 u) v = inner ℂ u (opticalFourierSignL2 v)
  let e := (mFourierBasis (d := Fin 3)).repr
  rw [← e.inner_map_map,← e.inner_map_map,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [e,mFourierBasis_repr,opticalFourierSignL2_coeff,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

theorem opticalFourierSign_matches_value (u : formGraph 0) :
    formGraphValue 0 (matchedAxialGraphSign (1/2) u) = opticalFourierSignL2 (formGraphValue 0 u) := by
  apply opticalSignL2_ext
  intro n
  rw [matchedAxialGraphSign_coeff,opticalFourierSignL2_coeff]

def opticalFourierSignGraph : formGraph 0 →L[ℂ] formGraph 0 := by
  let L : formGraph 0 →ₗ[ℂ] formGraph 0 :=
    { toFun := matchedAxialGraphSign (1/2)
      map_add' := by
        intro u v
        apply sub_eq_zero.mp
        apply formGraph_zero_of_value_zero 0
        change formGraphValue 0 (matchedAxialGraphSign (1/2) (u+v) -
          (matchedAxialGraphSign (1/2) u+matchedAxialGraphSign (1/2) v)) = 0
        simp only [map_sub,map_add,opticalFourierSign_matches_value,sub_self]
      map_smul' := by
        intro a u
        apply sub_eq_zero.mp
        apply formGraph_zero_of_value_zero 0
        change formGraphValue 0 (matchedAxialGraphSign (1/2) (a • u) -
          a • matchedAxialGraphSign (1/2) u) = 0
        simp only [map_sub,map_smul,opticalFourierSign_matches_value,sub_self] }
  exact L.mkContinuous 1 (fun u => by
    change ‖matchedAxialGraphSign (1/2) u‖ ≤ 1*‖u‖
    rw [one_mul]
    exact (fourierSignGraph_norm 0 _ u).le)

theorem opticalFourierSignGraph_apply (u : formGraph 0) :
    opticalFourierSignGraph u = matchedAxialGraphSign (1/2) u := rfl

end PeriodicAcoustic.Class71
