import PeriodicAcoustic.WeightedComplexExterior
import PeriodicAcoustic.ComplexFourierBandwidth

/-! The norm of a tested exterior row in the normalized Hilbert chart is
the dual Fourier norm with reciprocal physical weights. -/

noncomputable section

open UnitAddTorus ContinuousLinearMap
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem fourierGraphMode_coeff (n m : Index) :
    mFourierCoeff (formGraphValue 0 (fourierGraphMode m)) n = if n = m then 1 else 0 := by
  classical
  rw [fourierGraphMode_value,← mFourierBasis_repr,HilbertBasis.repr_apply_apply]
  exact (orthonormal_iff_ite.mp mFourierBasis.orthonormal) n m

theorem formGraph_eq_of_fourierCoefficients {u v : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 u) n = mFourierCoeff (formGraphValue 0 v) n) : u = v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_fourierGraphMode_tests
  intro n
  rw [inner_sub_right,inner_fourierGraphMode,inner_fourierGraphMode,h,sub_self]

theorem fourierGraphMode_mem_exteriorGraph (S : Finset Index) (n : Index) (hn : n ∉ S) :
    fourierGraphMode n ∈ exteriorGraph 0 S := by
  apply (mem_exteriorGraph 0 S _).mpr
  intro m hm
  change mFourierCoeff (formGraphValue 0 (fourierGraphMode n)) m = 0
  have hmn : m ≠ n := fun h => hn (h ▸ hm)
  rw [fourierGraphMode_coeff,ite_eq_right hmn]

namespace ComparableFourierWeight

variable (W : ComparableFourierWeight) (S : Finset Index)

private theorem exteriorChart_mode (n : Index) (hn : n ∉ S) :
    W.exteriorChart S ⟨fourierGraphMode n,fourierGraphMode_mem_exteriorGraph S n hn⟩ =
      (W.decodeFactor n : ℂ) • (⟨fourierGraphMode n,fourierGraphMode_mem_exteriorGraph S n hn⟩ : exteriorGraph 0 S) := by
  apply Subtype.ext
  apply formGraph_eq_of_fourierCoefficients
  intro m
  let u : exteriorGraph 0 S := ⟨fourierGraphMode n,fourierGraphMode_mem_exteriorGraph S n hn⟩
  let C := (coefficientCLM m).comp (formGraphValue 0)
  have he (y : formGraph 0) : C y = mFourierCoeff (formGraphValue 0 y) m := coefficientCLM_apply _ _
  change mFourierCoeff (formGraphValue 0 (W.exteriorChart S u).1) m =
    mFourierCoeff (formGraphValue 0 ((W.decodeFactor n : ℂ) • u.1)) m
  have hmul : mFourierCoeff (formGraphValue 0 ((W.decodeFactor n : ℂ) • u.1)) m =
      (W.decodeFactor n : ℂ) * mFourierCoeff (formGraphValue 0 u.1) m :=
    (he _).symm.trans (by rw [map_smul,he,smul_eq_mul])
  rw [W.exteriorChart_coeff,hmul]
  change (W.decodeFactor m : ℂ) * mFourierCoeff (formGraphValue 0 (fourierGraphMode n)) m =
    (W.decodeFactor n : ℂ) * mFourierCoeff (formGraphValue 0 (fourierGraphMode n)) m
  rw [fourierGraphMode_coeff]
  by_cases hm : m = n <;> simp [hm]

/-- The weighted exterior chart adjoint applied to the exterior projection
of a vector of raw tested rows. -/
def exteriorTestVector (w : formGraph 0) : exteriorGraph 0 S :=
  let J := (W.exteriorChart S).toContinuousLinearMap
  (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S) J)
    ((exteriorGraph 0 S).orthogonalProjectionOnto w)

private theorem tested_inner_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : H →L[ℂ] H) (u v : H) :
    inner ℂ u (J.adjoint v) = inner ℂ (J u) v := adjoint_inner_right J u v

private theorem tested_inner_real_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : ℝ) (u v : H) : inner ℂ ((r : ℂ) • u) v = (r : ℂ)*inner ℂ u v := by
  rw [inner_smul_left,Complex.conj_ofReal]

set_option maxHeartbeats 1800000 in
/-- Acting on a tested exterior vector by the chart adjoint multiplies
each tested row by the positive decoding factor. -/
theorem exteriorAdjoint_tested_row (n : Index) (hn : n ∉ S) (w : formGraph 0) :
    (referenceFourierWeight n : ℂ) * mFourierCoeff (formGraphValue 0 (W.exteriorTestVector S w).1) n =
      (W.decodeFactor n : ℂ) * inner ℂ (fourierGraphMode n) w := by
  let J := (W.exteriorChart S).toContinuousLinearMap
  let u : exteriorGraph 0 S := ⟨fourierGraphMode n,fourierGraphMode_mem_exteriorGraph S n hn⟩
  let v := (exteriorGraph 0 S).orthogonalProjectionOnto w
  calc
    _ = inner ℂ u (W.exteriorTestVector S w) := by
      change _ = inner ℂ (fourierGraphMode n) (W.exteriorTestVector S w).1
      rw [inner_fourierGraphMode,referenceFourierWeight,Complex.ofReal_add,Complex.ofReal_one]
    _ = inner ℂ (J u) v := @tested_inner_adjoint (exteriorGraph 0 S) _
      (Submodule.innerProductSpace (exteriorGraph 0 S)) _ J u v
    _ = _ := by
      rw [show J u = (W.decodeFactor n : ℂ) • u from W.exteriorChart_mode S n hn,
        @tested_inner_real_smul (exteriorGraph 0 S) _ (Submodule.innerProductSpace (exteriorGraph 0 S))]
      have hv : inner ℂ u v = inner ℂ (fourierGraphMode n) w := by
        rw [show v = (exteriorGraph 0 S).orthogonalProjectionOnto w from rfl,
          (exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
      rw [hv]

private theorem reference_weight_energy_of_tested_row (n : Index) (c g : ℂ)
    (heq : (referenceFourierWeight n : ℂ)*c = (W.decodeFactor n : ℂ)*g) :
    referenceFourierWeight n * ‖c‖^2 = ‖g‖^2 / W.weight n := by
  let d := referenceFourierWeight n
  have hd : 0 < d := referenceFourierWeight_pos n
  have hw := W.weight_pos n
  have hdW : 0 ≤ W.decodeFactor n := Real.sqrt_nonneg _
  have hdecode : W.decodeFactor n ^ 2 = d / W.weight n :=
    Real.sq_sqrt (div_nonneg hd.le hw.le)
  have hnorm := congrArg (fun z : ℂ => ‖z‖^2) heq
  change ‖(d : ℂ)*c‖^2 = ‖(W.decodeFactor n : ℂ)*g‖^2 at hnorm
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hd.le,Real.norm_of_nonneg hdW,mul_pow,mul_pow,hdecode] at hnorm
  change d*‖c‖^2 = _
  calc
    d*‖c‖^2 = (d^2 * ‖c‖^2) / d := by field_simp
    _ = (d/W.weight n * ‖g‖^2) / d := by rw [hnorm]
    _ = _ := by field_simp

/-- The physical exterior test rows carry the reciprocal weights in the
dual norm. This identity holds for the full, possibly infinite row set. -/
theorem exteriorAdjoint_norm_sq_tested_rows (w : formGraph 0) :
    ‖W.exteriorTestVector S w‖ ^ 2 =
      ∑' n : {n : Index // n ∉ S}, ‖inner ℂ (fourierGraphMode n.1) w‖ ^ 2 / W.weight n.1 := by
  rw [exteriorGraph_norm_sq_eq_fourier_weight]
  exact tsum_congr fun n => W.reference_weight_energy_of_tested_row n.1 _ _
    (W.exteriorAdjoint_tested_row S n.1 n.2 w)

/-- A finite support bound reduces the exterior dual norm to the finite
sum of tested rows outside the retained set. -/
theorem exteriorAdjoint_norm_sq_finset (w : formGraph 0) (F : Finset Index) (hF : FourierGraphSupported F w) :
    ‖W.exteriorTestVector S w‖ ^ 2 =
      ∑ n ∈ F \ S, ‖inner ℂ (fourierGraphMode n) w‖ ^ 2 / W.weight n := by
  rw [W.exteriorAdjoint_norm_sq_tested_rows]
  let g (n : Index) := ‖inner ℂ (fourierGraphMode n) w‖ ^ 2 / W.weight n
  change (∑' n : {n : Index // n ∉ S}, g n.1) = ∑ n ∈ F \ S, g n
  let D := {n : Index | n ∉ S}
  calc
    _ = ∑' n, Set.indicator D g n := tsum_subtype D g
    _ = ∑ n ∈ F \ S, Set.indicator D g n := by
      apply tsum_eq_sum
      intro n hn
      by_cases hs : n ∈ S
      · simp [D,hs]
      · have hf : n ∉ F := fun h => hn (Finset.mem_sdiff.mpr ⟨h,hs⟩)
        have hz : inner ℂ (fourierGraphMode n) w = 0 := by rw [inner_fourierGraphMode,hF n hf,mul_zero]
        rw [Set.indicator_of_mem (show n ∈ D from hs)]
        change ‖inner ℂ (fourierGraphMode n) w‖ ^ 2 / W.weight n = 0
        rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    _ = _ := Finset.sum_congr rfl (fun n hn => Set.indicator_of_mem (Finset.mem_sdiff.mp hn).2 _)

end ComparableFourierWeight

end PeriodicAcoustic
