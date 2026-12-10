import PeriodicAcoustic.Class39RepetitionFiniteFourier
import PeriodicAcoustic.Class37PotentialApproximation

/-! Uniform approximation of the winding profile by a finite sum with no
zero fast frequency. The same error bound survives every winding degree. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class41

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Prepend the fast circle to the three marked slow coordinates. -/
def fastCirclePoint (x : Cell) (u : UnitAddCircle) : UnitAddTorus (Fin 4) :=
  Fin.cases u x

private theorem continuous_fastCirclePoint (x : Cell) : Continuous (fastCirclePoint x) := by
  apply continuous_pi
  exact Fin.cases continuous_id (fun _ => continuous_const)

private theorem integral_fourier_fast_nonzero {m : ℤ} (hm : m ≠ 0) :
    (∫ u : UnitAddCircle, (fourier m u : ℂ)) = 0 := by
  change (∫ u, (fourier (T := 1) m u : ℂ) ∂AddCircle.haarAddCircle) = 0
  have h := congrFun (fourierCoeff_fourier (T := 1) m) 0
  simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,
    one_smul,Pi.single_eq_of_ne (Ne.symm hm)] using h

theorem mFourier_fastCirclePoint (n : Fin 4 → ℤ) (x : Cell) (u : UnitAddCircle) :
    mFourier n (fastCirclePoint x u) =
      fourier (n 0) u * mFourier (fun j : Fin 3 => n j.succ) x := by
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_succ,fastCirclePoint,
    Fin.cases_zero,Fin.cases_succ]

/-- Taking out the average of a trigonometric approximant simply
deletes the zero fast modes. This holds uniformly in the slow variables. -/
theorem exists_uniform_fastMeanZero_character_approximation
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → ℂ),
      (∀ n ∈ S, n 0 ≠ 0) ∧
      ∀ (x : Cell) (u : UnitAddCircle),
        ‖(β (fastCirclePoint x u) : ℂ) - ∑ n ∈ S, a n*mFourier n (fastCirclePoint x u)‖ < δ := by
  classical
  let U : C(UnitAddTorus (Fin 4),ℂ) := ⟨fun x => (β x : ℂ), Complex.continuous_ofReal.comp hβ⟩
  have hU : U ∈ closure (Submodule.span ℂ (range (mFourier (d := Fin 4))) :
      Set C(UnitAddTorus (Fin 4),ℂ)) := by
    change U ∈ (Submodule.span ℂ (range (mFourier (d := Fin 4)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨T,hT,hdist⟩ := Metric.mem_closure_iff.mp hU (δ/3) (by positivity)
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hT
  let S := a.support.filter (fun n => n 0 ≠ 0)
  have hsum (y : UnitAddTorus (Fin 4)) : T y = ∑ n ∈ a.support, a n*mFourier n y := by
    rw [← ha,Finsupp.sum,ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
  have hpoint (y : UnitAddTorus (Fin 4)) : ‖U y-T y‖ < δ/3 := by
    rw [dist_eq_norm] at hdist
    exact ((U-T).norm_coe_le_norm y).trans_lt hdist
  have hnorm (x : Cell) : ‖∫ u : UnitAddCircle, T (fastCirclePoint x u)‖ ≤ δ/3 := by
    have hIntU : (∫ u : UnitAddCircle, U (fastCirclePoint x u)) = 0 := by
      change (∫ u : UnitAddCircle, (β (fastCirclePoint x u) : ℂ)) = 0
      rw [integral_complex_ofReal,hMean,Complex.ofReal_zero]
    have hIntT : Integrable (fun u => T (fastCirclePoint x u)) (volume : Measure UnitAddCircle) :=
      (T.continuous.comp (continuous_fastCirclePoint x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hIntU' : Integrable (fun u => U (fastCirclePoint x u)) (volume : Measure UnitAddCircle) :=
      (U.continuous.comp (continuous_fastCirclePoint x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle))
      (Filter.Eventually.of_forall fun u => (hpoint (fastCirclePoint x u)).le)
    simpa only [integral_sub hIntU' hIntT,hIntU,zero_sub,norm_neg,probReal_univ,one_mul,mul_one] using h
  have haverage (x : Cell) (u : UnitAddCircle) :
      T (fastCirclePoint x u) - (∑ n ∈ S, a n*mFourier n (fastCirclePoint x u)) =
        ∫ w : UnitAddCircle, T (fastCirclePoint x w) := by
    simp_rw [hsum]
    rw [integral_finsetSum a.support (f := fun n w => a n*mFourier n (fastCirclePoint x w))
      (fun n _ => ((mFourier n).continuous.comp
      (continuous_fastCirclePoint x) |>.const_mul (a n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hTerm (n : Fin 4 → ℤ) :
        (∫ w : UnitAddCircle, a n*mFourier n (fastCirclePoint x w)) =
        if n 0 ≠ 0 then 0 else a n*mFourier n (fastCirclePoint x u) := by
      simp only [mFourier_fastCirclePoint]
      by_cases hn : n 0 ≠ 0
      · simp only [ite_eq_left hn,integral_const_mul,integral_mul_const,
          integral_fourier_fast_nonzero hn,zero_mul,mul_zero]
      · simp only [not_ne_iff.mp hn,fourier_zero,one_mul,integral_const,
          probReal_univ,one_smul,ne_eq,not_true_eq_false,ite_false]
    rw [show (∑ n ∈ a.support, ∫ w : UnitAddCircle, a n*mFourier n (fastCirclePoint x w)) =
        ∑ n ∈ a.support, if n 0 ≠ 0 then 0 else a n*mFourier n (fastCirclePoint x u) from
      Finset.sum_congr rfl (fun n _ => hTerm n)]
    rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
    have hpartition := Finset.sum_filter_add_sum_filter_not a.support (fun n => n 0 ≠ 0)
      (fun n => a n*mFourier n (fastCirclePoint x u))
    dsimp only [S]
    rw [← hpartition]
    abel
  refine ⟨S,a,fun n hn => (Finset.mem_filter.mp hn).2,fun x u => ?_⟩
  let F := ∑ n ∈ S, a n*mFourier n (fastCirclePoint x u)
  change ‖U (fastCirclePoint x u)-F‖ < δ
  calc
    _ = ‖(U (fastCirclePoint x u)-T (fastCirclePoint x u))+(T (fastCirclePoint x u)-F)‖ := by
      congr 1
      abel
    _ ≤ ‖U (fastCirclePoint x u)-T (fastCirclePoint x u)‖ + ‖T (fastCirclePoint x u)-F‖ := by
      exact norm_add_le _ _
    _ < δ := by
      rw [haverage]
      linarith only [hpoint (fastCirclePoint x u),hnorm x,hδ]

/-- A fast label winds into the first transverse coordinate. The axial
and second transverse labels are left at their original values. -/
def windingCharacterIndex (N : ℕ) (n : Fin 4 → ℤ) : Index :=
  Pi.single 1 ((N : ℤ)*n 0)+(fun j => n j.succ)

theorem mFourier_fastWinding (N : ℕ) (n : Fin 4 → ℤ) (x : Cell) :
    mFourier n (fastCirclePoint x (N • x 1)) = mFourier (windingCharacterIndex N n) x := by
  have hSingle (k : ℤ) : mFourier (Pi.single (1 : Fin 3) k) x = fourier k (x 1) := by
    simp [mFourier,Fin.prod_univ_three,Pi.single_apply]
  rw [mFourier_fastCirclePoint,windingCharacterIndex,mFourier_add,hSingle]
  congr 1
  rw [fourier_apply,fourier_apply,mul_comm (N : ℤ),mul_smul,natCast_zsmul]

/-- A single finite set of nonzero fast labels works at every winding
degree. Each first transverse frequency has the form r + Nℓ with ℓ nonzero. -/
theorem exists_uniform_winding_character_approximation
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → ℂ),
      (∀ n ∈ S, n 0 ≠ 0) ∧
      ∀ (N : ℕ) (x : Cell),
        ‖(β (fastCirclePoint x (N • x 1)) : ℂ) - ∑ n ∈ S, a n*mFourier (windingCharacterIndex N n) x‖ < δ := by
  obtain ⟨S,a,hS,h⟩ := exists_uniform_fastMeanZero_character_approximation β hβ hMean hδ
  exact ⟨S,a,hS,fun N x => by simpa only [mFourier_fastWinding] using h x (N • x 1)⟩

/-- The transverse displacements of any retained finite set have a
common linear lower and upper bound in the winding degree. -/
theorem eventually_linear_windingCharacterIndex_bounds (S : Finset (Fin 4 → ℤ))
    (hS : ∀ n ∈ S, n 0 ≠ 0) :
    ∃ A > (0:ℝ), ∀ᶠ N : ℕ in Filter.atTop, ∀ n ∈ S,
      (N:ℝ)/2 ≤ |(windingCharacterIndex N n 1 : ℝ)| ∧
      |(windingCharacterIndex N n 1 : ℝ)| ≤ A*N := by
  let M := S.sup (fun n => (n 0).natAbs+(n 2).natAbs)
  refine ⟨2*(M:ℝ)+1,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2*M+1)] with N hN n hn
  have hMNat : (n 0).natAbs+(n 2).natAbs ≤ M :=
    Finset.le_sup (f := fun i : Fin 4 → ℤ => (i 0).natAbs+(i 2).natAbs) hn
  have hCast (j : ℤ) : |(j:ℝ)| = (j.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hM0 : |(n 0:ℝ)| ≤ (M:ℝ) := by
    rw [hCast]
    exact_mod_cast (Nat.le_add_right _ _).trans hMNat
  have hM2 : |(n 2:ℝ)| ≤ (M:ℝ) := by
    rw [hCast]
    exact_mod_cast (Nat.le_add_left _ _).trans hMNat
  have hFastNat : 1 ≤ (n 0).natAbs := Int.natAbs_pos.mpr (hS n hn)
  have hFast : (1:ℝ) ≤ |(n 0:ℝ)| := by
    rw [hCast]
    exact_mod_cast hFastNat
  have hMN : 2*(M:ℝ)+1 ≤ N := by exact_mod_cast hN
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have he : (windingCharacterIndex N n 1 : ℝ) = (N:ℝ)*(n 0:ℝ)+(n 2:ℝ) := by
    simp [windingCharacterIndex,show (1 : Fin 3).succ = (2 : Fin 4) from rfl]
  have hmul : |(N:ℝ)*(n 0:ℝ)| = (N:ℝ)*|(n 0:ℝ)| := by
    rw [abs_mul,abs_of_nonneg hN0]
  rw [he]
  constructor
  · have htri :
        |(N:ℝ)*(n 0:ℝ)| ≤ |(N:ℝ)*(n 0:ℝ)+(n 2:ℝ)|+|(n 2:ℝ)| := by
      simpa only [add_neg_cancel_right,abs_neg] using
        abs_add_le ((N:ℝ)*(n 0:ℝ)+(n 2:ℝ)) (-(n 2:ℝ))
    rw [hmul] at htri
    have hprod := mul_le_mul_of_nonneg_left hFast hN0
    linarith only [htri,hprod,hMN,hM2]
  · refine (abs_add_le _ _).trans ?_
    rw [hmul]
    have hprod := mul_le_mul_of_nonneg_left hM0 hN0
    have hN1 : (1:ℝ) ≤ N := by linarith only [hMN,Nat.cast_nonneg (α := ℝ) M]
    have hprod' := mul_le_mul_of_nonneg_right hN1 (Nat.cast_nonneg (α := ℝ) M)
    nlinarith only [hprod,hprod',hN0,hM2]

end PeriodicAcoustic.Class41
