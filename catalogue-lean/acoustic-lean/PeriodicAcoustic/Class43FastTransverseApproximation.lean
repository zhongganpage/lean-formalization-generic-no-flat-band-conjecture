import PeriodicAcoustic.Class43FastTransverseShell
import PeriodicAcoustic.Class41FastWindingApproximation

/-! Zero-fast-mean approximation with two independent transverse fast
coordinates. The finite list of nonzero fast labels works for every
winding degree. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev TransverseFastCell := UnitAddTorus (Fin 2 ⊕ Fin 3)
abbrev TransverseFastIndex := (Fin 2 ⊕ Fin 3) → ℤ

/-- Prepend both fast variables to the three slow ones. -/
def transverseFastPoint (x : Cell) (u : TransverseCell) : TransverseFastCell := Sum.elim u x

private theorem continuous_transverseFastPoint (x : Cell) : Continuous (transverseFastPoint x) := by
  apply continuous_pi
  intro i
  cases i
  · exact continuous_apply _
  · exact continuous_const

private theorem mFourier_transverseFastPoint (n : TransverseFastIndex) (x : Cell) (u : TransverseCell) :
    mFourier n (transverseFastPoint x u) =
      mFourier (n ∘ Sum.inl) u * mFourier (n ∘ Sum.inr) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_sum_type, transverseFastPoint,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

private theorem integral_transverse_mFourier (n : TransverseIndex) :
    (∫ x : TransverseCell, mFourier n x) = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 n
  simpa only [ContinuousMap.inner_toLp,mFourierLp,← mFourier_neg,neg_zero,mFourier_zero,
    ContinuousMap.one_apply,map_one,mul_one,one_mul,eq_comm] using h

/-- Trigonometric approximation on the complete slow and fast torus
can be chosen with every retained fast label nonzero. -/
theorem exists_uniform_twoFastMeanZero_character_approximation
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset TransverseFastIndex) (a : TransverseFastIndex → ℂ),
      (∀ n ∈ S, n ∘ Sum.inl ≠ (0 : TransverseIndex)) ∧
      ∀ (x : Cell) (u : TransverseCell),
        ‖(β (transverseFastPoint x u) : ℂ) - ∑ n ∈ S,
          a n * (mFourier (n ∘ Sum.inl) u * mFourier (n ∘ Sum.inr) x)‖ < δ := by
  let U : C(TransverseFastCell,ℂ) := ⟨fun x => (β x : ℂ), Complex.continuous_ofReal.comp hβ⟩
  have hU : U ∈ closure (Submodule.span ℂ (range (mFourier (d := Fin 2 ⊕ Fin 3))) :
      Set C(TransverseFastCell,ℂ)) := by
    change U ∈ (Submodule.span ℂ (range (mFourier (d := Fin 2 ⊕ Fin 3)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨T,hT,hdist⟩ := Metric.mem_closure_iff.mp hU (δ/3) (by positivity)
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hT
  let S := a.support.filter (fun n => n ∘ Sum.inl ≠ (0 : TransverseIndex))
  have hsum (y : TransverseFastCell) : T y = ∑ n ∈ a.support, a n*mFourier n y := by
    rw [← ha,Finsupp.sum,ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
  have hpoint (y : TransverseFastCell) : ‖U y-T y‖ < δ/3 := by
    rw [dist_eq_norm] at hdist
    exact ((U-T).norm_coe_le_norm y).trans_lt hdist
  have hnorm (x : Cell) : ‖∫ u : TransverseCell, T (transverseFastPoint x u)‖ ≤ δ/3 := by
    have hIntU : (∫ u : TransverseCell, U (transverseFastPoint x u)) = 0 := by
      change (∫ u : TransverseCell, (β (transverseFastPoint x u) : ℂ)) = 0
      rw [integral_complex_ofReal,hMean,Complex.ofReal_zero]
    have hIntT : Integrable (fun u => T (transverseFastPoint x u)) (volume : Measure TransverseCell) :=
      (T.continuous.comp (continuous_transverseFastPoint x)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hIntU' : Integrable (fun u => U (transverseFastPoint x u)) (volume : Measure TransverseCell) :=
      (U.continuous.comp (continuous_transverseFastPoint x)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure TransverseCell))
      (Filter.Eventually.of_forall fun u => (hpoint (transverseFastPoint x u)).le)
    simpa only [integral_sub hIntU' hIntT,hIntU,zero_sub,norm_neg,probReal_univ,mul_one] using h
  have haverage (x : Cell) (u : TransverseCell) :
      T (transverseFastPoint x u) - (∑ n ∈ S, a n*mFourier n (transverseFastPoint x u)) =
        ∫ w : TransverseCell, T (transverseFastPoint x w) := by
    simp_rw [hsum]
    rw [integral_finsetSum a.support (f := fun n w => a n*mFourier n (transverseFastPoint x w))
      (fun n _ => ((mFourier n).continuous.comp
      (continuous_transverseFastPoint x) |>.const_mul (a n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hTerm (n : TransverseFastIndex) :
        (∫ w : TransverseCell, a n*mFourier n (transverseFastPoint x w)) =
        if n ∘ Sum.inl ≠ (0 : TransverseIndex) then 0 else a n*mFourier n (transverseFastPoint x u) := by
      simp only [mFourier_transverseFastPoint]
      by_cases hn : n ∘ Sum.inl = (0 : TransverseIndex)
      · simp only [hn,mFourier_zero,ContinuousMap.one_apply,one_mul,integral_const,
          probReal_univ,one_smul,ne_eq,not_true_eq_false,ite_false]
      · simp only [ite_eq_left hn,integral_const_mul,integral_mul_const,integral_transverse_mFourier,
          ite_eq_right hn,zero_mul,mul_zero]
    rw [show (∑ n ∈ a.support, ∫ w : TransverseCell, a n*mFourier n (transverseFastPoint x w)) =
        ∑ n ∈ a.support, if n ∘ Sum.inl ≠ (0 : TransverseIndex)
          then 0 else a n*mFourier n (transverseFastPoint x u) from
      Finset.sum_congr rfl (fun n _ => hTerm n)]
    rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
    have hpartition := Finset.sum_filter_add_sum_filter_not a.support
      (fun n => n ∘ Sum.inl ≠ (0 : TransverseIndex)) (fun n => a n*mFourier n (transverseFastPoint x u))
    dsimp only [S]
    rw [← hpartition]
    abel
  refine ⟨S,a,fun n hn => (Finset.mem_filter.mp hn).2,fun x u => ?_⟩
  simp_rw [← mFourier_transverseFastPoint]
  let F := ∑ n ∈ S, a n*mFourier n (transverseFastPoint x u)
  change ‖U (transverseFastPoint x u)-F‖ < δ
  calc
    _ = ‖(U (transverseFastPoint x u)-T (transverseFastPoint x u))+(T (transverseFastPoint x u)-F)‖ := by
      congr 1
      abel
    _ ≤ ‖U (transverseFastPoint x u)-T (transverseFastPoint x u)‖ +
        ‖T (transverseFastPoint x u)-F‖ := norm_add_le _ _
    _ < δ := by
      rw [haverage]
      linarith only [hpoint (transverseFastPoint x u),hnorm x,hδ]

private theorem mFourier_transverseCarrier (q : TransverseIndex) (x : Cell) :
    mFourier (transverseCarrier q) x = mFourier q (transversePoint x) := by
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_succ,transverseCarrier,
    Fin.cases_zero,Fin.cases_succ,fourier_zero,one_mul,transversePoint]

private theorem mFourier_transverse_winding (q : TransverseIndex) (N : ℕ) (x : Cell) :
    mFourier q (N • transversePoint x) = mFourier ((N : ℤ) • transverseCarrier q) x := by
  have hsc : (N : ℤ) • transverseCarrier q = transverseCarrier ((N : ℤ) • q) := by
    funext i
    exact Fin.cases (by simp [transverseCarrier]) (fun _ => rfl) i
  rw [hsc,mFourier_transverseCarrier]
  simp only [mFourier,ContinuousMap.coe_mk,Pi.smul_apply,fourier_apply,Int.zsmul_eq_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm (N : ℤ),mul_smul,natCast_zsmul]

/-- Uniform approximation after simultaneous winding in x and z. Each
summand keeps its fixed slow envelope and an exact nonzero fast
transverse carrier. -/
theorem exists_uniform_twoFastWinding_character_approximation
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset TransverseFastIndex) (a : TransverseFastIndex → ℂ),
      (∀ n ∈ S, n ∘ Sum.inl ≠ (0 : TransverseIndex)) ∧
      ∀ (N : ℕ) (x : Cell),
        ‖(β (transverseFastPoint x (N • transversePoint x)) : ℂ) - ∑ n ∈ S,
          a n * (mFourier ((N : ℤ) • transverseCarrier (n ∘ Sum.inl)) x *
            mFourier (n ∘ Sum.inr) x)‖ < δ := by
  obtain ⟨S,a,hS,h⟩ := exists_uniform_twoFastMeanZero_character_approximation β hβ hMean hδ
  exact ⟨S,a,hS,fun N x => by
    simpa only [mFourier_transverse_winding] using h x (N • transversePoint x)⟩

end PeriodicAcoustic.Class43