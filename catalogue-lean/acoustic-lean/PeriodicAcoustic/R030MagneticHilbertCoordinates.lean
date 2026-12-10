import PeriodicAcoustic.R030FourierFactorGraph
import PeriodicAcoustic.R030TorusDifferentiation
import PeriodicAcoustic.R053DistributionalRegularization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Physical two-channel L² and its flattened joint channel/Fourier coordinates. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic.Remark030

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev ScalarMagneticL2 := Remark053.TorusL2 (Fin 2)
abbrev MagneticL2 := PiLp 2 (fun _ : Fin 2 => ScalarMagneticL2)
abbrev MagneticFourierIndex := (Fin 2 → ℤ) × Fin 2
abbrev MagneticFourierL2 := FourierL2 MagneticFourierIndex

private theorem scalarFourier_summable (f : ScalarMagneticL2) :
    Summable (fun n : Fin 2 → ℤ => ‖mFourierCoeff f n‖ ^ 2) :=
  (hasSum_sq_mFourierCoeff f).summable

private theorem flatMagneticCoefficients_memLp (u : MagneticL2) :
    Memℓp (fun v : MagneticFourierIndex => mFourierCoeff (u v.2) v.1) 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  constructor
  · intro n
    exact (hasSum_fintype _).summable
  · simpa only [tsum_fintype] using summable_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
      scalarFourier_summable (u i))

private theorem flatMagneticCoefficients_channel_memLp (u : MagneticFourierL2) (i : Fin 2) :
    Memℓp (fun n : Fin 2 → ℤ => u (n,i)) 2 := by
  apply memℓp_gen
  exact (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    |>.comp_injective (fun _ _ h => congrArg Prod.fst h)

private def flatMagneticChannel (u : MagneticFourierL2) (i : Fin 2) : FourierL2 (Fin 2 → ℤ) :=
  ⟨fun n => u (n,i), flatMagneticCoefficients_channel_memLp u i⟩

private theorem scalarFourier_norm_sq (f : ScalarMagneticL2) :
    ∑' n : Fin 2 → ℤ, ‖mFourierCoeff f n‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, mFourierBasis.repr.norm_map,
    mFourierBasis_repr] using (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (mFourierBasis.repr f)).tsum_eq

private theorem magneticL2_norm_sq (u : MagneticL2) :
    ‖u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [PiLp.norm_eq_sum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The exact unitary Fourier map, with one coefficient for each channel
and lattice mode of the ordinary two-torus. -/
def magneticFourierEquiv : MagneticL2 ≃ₗᵢ[ℂ] MagneticFourierL2 where
  toFun u := ⟨fun v => mFourierCoeff (u v.2) v.1, flatMagneticCoefficients_memLp u⟩
  invFun u := WithLp.toLp 2 fun i => mFourierBasis.repr.symm (flatMagneticChannel u i)
  left_inv u := by
    ext i : 1
    apply mFourierBasis.repr.injective
    ext n
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (mFourierBasis_repr (u i) n).symm
  right_inv u := by
    ext v
    change mFourierCoeff (mFourierBasis.repr.symm (flatMagneticChannel u v.2)) v.1 = _
    rw [← mFourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
    rfl
  map_add' u v := by
    ext a
    exact Remark053.torusFourier_add (u a.2) (v a.2) a.1
  map_smul' c v := by
    ext a
    exact Remark053.torusFourier_smul c (v a.2) a.1
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let v : MagneticFourierL2 := ⟨fun a => mFourierCoeff (u a.2) a.1, flatMagneticCoefficients_memLp u⟩
    change ‖v‖ ^ 2 = ‖u‖ ^ 2
    have hsum : HasSum (fun a : MagneticFourierIndex => ‖v a‖ ^ 2) (‖v‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
    rw [← hsum.tsum_eq, magneticL2_norm_sq]
    rw [hsum.summable.tsum_prod]
    have hInner (n : Fin 2 → ℤ) :
        (∑' i : Fin 2, ‖v (n,i)‖ ^ 2) = ∑ i : Fin 2, ‖v (n,i)‖ ^ 2 := tsum_fintype _
    simp_rw [hInner]
    rw [Summable.tsum_finsetSum (fun i _ => scalarFourier_summable (u i))]
    exact Finset.sum_congr rfl fun i _ => scalarFourier_norm_sq (u i)

@[simp]
theorem magneticFourierEquiv_apply (u : MagneticL2) (a : MagneticFourierIndex) :
    magneticFourierEquiv u a = mFourierCoeff (u a.2) a.1 := rfl

end PeriodicAcoustic.Remark030
