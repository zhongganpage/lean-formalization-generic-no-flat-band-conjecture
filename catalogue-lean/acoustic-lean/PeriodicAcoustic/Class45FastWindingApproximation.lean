import PeriodicAcoustic.Class45WindingCharacters

/-! For Class 45, every retained fast horizontal label is nonzero
because averaging is performed in the first fast circle at each fixed
value of the second fast coordinate. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical

namespace PeriodicAcoustic.Class45

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def firstFastPoint (x : Cell) (v u : UnitAddCircle) : TransverseFastCell :=
  transverseFastPoint x ![u,v]

private theorem continuous_firstFastPoint (x : Cell) (v : UnitAddCircle) :
    Continuous (firstFastPoint x v) := by
  apply continuous_pi
  intro i
  cases i with
  | inr j => exact continuous_const
  | inl j => fin_cases j
             · exact continuous_id
             · exact continuous_const

private theorem integral_firstFast_character_nonzero {m : ℤ} (hm : m ≠ 0) :
    (∫ u : UnitAddCircle, (fourier m u : ℂ)) = 0 := by
  change (∫ u, (fourier (T := 1) m u : ℂ) ∂AddCircle.haarAddCircle) = 0
  have h := congrFun (fourierCoeff_fourier (T := 1) m) 0
  simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,
    one_smul,Pi.single_eq_of_ne (Ne.symm hm)] using h

private theorem mFourier_firstFastPoint (n : TransverseFastIndex)
    (x : Cell) (u v : UnitAddCircle) :
    mFourier n (firstFastPoint x v u) =
      fourier (n (Sum.inl 0)) u *
        (fourier (n (Sum.inl 1)) v * mFourier (n ∘ Sum.inr) x) := by
  simp only [firstFastPoint,mFourier, ContinuousMap.coe_mk, Fintype.prod_sum_type,
    Fin.prod_univ_two,transverseFastPoint,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_assoc]

/-- Uniform trigonometric approximation where only the first fast
circle is averaged out and the second one is kept arbitrary. -/
theorem exists_uniform_firstFastMeanZero_character_approximation
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle,
      β (transverseFastPoint x ![u,v])) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset TransverseFastIndex) (a : TransverseFastIndex → ℂ),
      (∀ n ∈ S, n (Sum.inl 0) ≠ 0) ∧
      ∀ (x : Cell) (u v : UnitAddCircle),
        ‖(β (transverseFastPoint x ![u,v]) : ℂ) -
          ∑ n ∈ S, a n * mFourier n (transverseFastPoint x ![u,v])‖ < δ := by
  let U : C(TransverseFastCell,ℂ) := ⟨fun x => (β x : ℂ), Complex.continuous_ofReal.comp hβ⟩
  have hU : U ∈ closure (Submodule.span ℂ (range (mFourier (d := Fin 2 ⊕ Fin 3))) :
      Set C(TransverseFastCell,ℂ)) := by
    change U ∈ (Submodule.span ℂ (range (mFourier (d := Fin 2 ⊕ Fin 3)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨T,hT,hdist⟩ := Metric.mem_closure_iff.mp hU (δ/3) (by positivity)
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hT
  let S := a.support.filter (fun n => n (Sum.inl 0) ≠ 0)
  have hsum (y : TransverseFastCell) : T y = ∑ n ∈ a.support, a n*mFourier n y := by
    rw [← ha,Finsupp.sum,ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
  have hpoint (y : TransverseFastCell) : ‖U y-T y‖ < δ/3 := by
    rw [dist_eq_norm] at hdist
    exact ((U-T).norm_coe_le_norm y).trans_lt hdist
  have hnorm (x : Cell) (v : UnitAddCircle) :
      ‖∫ u : UnitAddCircle, T (firstFastPoint x v u)‖ ≤ δ/3 := by
    have hIntU : (∫ u : UnitAddCircle, U (firstFastPoint x v u)) = 0 := by
      change (∫ u : UnitAddCircle, (β (transverseFastPoint x ![u,v]) : ℂ)) = 0
      rw [integral_complex_ofReal,hMean,Complex.ofReal_zero]
    have hIntT : Integrable (fun u => T (firstFastPoint x v u)) (volume : Measure UnitAddCircle) :=
      (T.continuous.comp (continuous_firstFastPoint x v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hIntU' : Integrable (fun u => U (firstFastPoint x v u)) (volume : Measure UnitAddCircle) :=
      (U.continuous.comp (continuous_firstFastPoint x v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle))
      (Filter.Eventually.of_forall fun u => (hpoint (firstFastPoint x v u)).le)
    simpa only [integral_sub hIntU' hIntT,hIntU,zero_sub,norm_neg,probReal_univ,one_mul,mul_one] using h
  have haverage (x : Cell) (u v : UnitAddCircle) :
      T (firstFastPoint x v u) - (∑ n ∈ S, a n*mFourier n (firstFastPoint x v u)) =
        ∫ w : UnitAddCircle, T (firstFastPoint x v w) := by
    simp_rw [hsum]
    rw [integral_finsetSum a.support (f := fun n w => a n*mFourier n (firstFastPoint x v w))
      (fun n _ => ((mFourier n).continuous.comp
      (continuous_firstFastPoint x v) |>.const_mul (a n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hTerm (n : TransverseFastIndex) :
        (∫ w : UnitAddCircle, a n*mFourier n (firstFastPoint x v w)) =
        if n (Sum.inl 0) ≠ 0 then 0 else a n*mFourier n (firstFastPoint x v u) := by
      simp only [mFourier_firstFastPoint]
      by_cases hn : n (Sum.inl 0) ≠ 0
      · simp only [ite_eq_left hn,integral_const_mul,integral_mul_const,
          integral_firstFast_character_nonzero hn,zero_mul,mul_zero]
      · simp only [not_ne_iff.mp hn,fourier_zero,one_mul,integral_const,
          probReal_univ,one_smul,ne_eq,not_true_eq_false,ite_false]
    rw [show (∑ n ∈ a.support, ∫ w : UnitAddCircle, a n*mFourier n (firstFastPoint x v w)) =
        ∑ n ∈ a.support, if n (Sum.inl 0) ≠ 0 then 0 else a n*mFourier n (firstFastPoint x v u) from
      Finset.sum_congr rfl (fun n _ => hTerm n)]
    rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
    have hpartition := Finset.sum_filter_add_sum_filter_not a.support
      (fun n => n (Sum.inl 0) ≠ 0) (fun n => a n*mFourier n (firstFastPoint x v u))
    dsimp only [S]
    rw [← hpartition]
    abel
  refine ⟨S,a,fun n hn => (Finset.mem_filter.mp hn).2,fun x u v => ?_⟩
  let F := ∑ n ∈ S, a n*mFourier n (firstFastPoint x v u)
  change ‖U (firstFastPoint x v u)-F‖ < δ
  calc
    _ = ‖(U (firstFastPoint x v u)-T (firstFastPoint x v u))+
        (T (firstFastPoint x v u)-F)‖ := by congr 1; abel
    _ ≤ ‖U (firstFastPoint x v u)-T (firstFastPoint x v u)‖ +
        ‖T (firstFastPoint x v u)-F‖ := norm_add_le _ _
    _ < δ := by
      rw [haverage]
      linarith only [hpoint (firstFastPoint x v u),hnorm x v,hδ]

/-- One list of nonzero horizontal fast labels approximates the sampled
profiles uniformly for all the two rates and every compensating integer. -/
theorem exists_uniform_compensatedWinding_character_approximation
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ (x : Cell) (v : UnitAddCircle), (∫ u : UnitAddCircle,
      β (transverseFastPoint x ![u,v])) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset TransverseFastIndex) (a : TransverseFastIndex → ℂ),
      (∀ n ∈ S, n (Sum.inl 0) ≠ 0) ∧
      ∀ (N M : ℕ) (k : ℤ) (x : Cell),
        ‖(β (compensatedFastPoint N M k x) : ℂ) -
          ∑ n ∈ S, a n * mFourier (compensatedCharacterIndex N M k n) x‖ < δ := by
  obtain ⟨S,a,hS,h⟩ := exists_uniform_firstFastMeanZero_character_approximation β hβ hMean hδ
  refine ⟨S,a,hS,fun N M k x => ?_⟩
  simpa only [← mFourier_compensatedFastPoint,compensatedFastPoint] using
    h x (N • x 1+k • x 2) (M • x 2)

end PeriodicAcoustic.Class45

