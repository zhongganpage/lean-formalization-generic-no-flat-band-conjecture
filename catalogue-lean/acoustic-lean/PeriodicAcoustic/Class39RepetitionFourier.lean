import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Fixed-weight Fourier convergence for fast integer repetition on a torus.
The uniformity is over all continuous profiles with a common supremum bound. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class39

local instance repetitionCircleHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance repetitionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

private theorem integrable_continuous {f : UnitAddTorus d → ℂ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem repetition_norm_integral_le {f : UnitAddTorus d → ℂ} {B : ℝ}
    (h : ∀ x, ‖f x‖ ≤ B) : ‖∫ x, f x‖ ≤ B := by
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := volume) (Eventually.of_forall h))

private def centeredRepetition (j : ℕ) (f : C(UnitAddTorus d, ℂ)) (x : UnitAddTorus d) : ℂ :=
  f (j • x) - ∫ y, f y

private theorem centeredRepetition_continuous (j : ℕ) (f : C(UnitAddTorus d, ℂ)) :
    Continuous (centeredRepetition j f) :=
  (f.continuous.comp (continuous_nsmul j)).sub continuous_const

private theorem centeredRepetition_norm_le (j : ℕ) (f : C(UnitAddTorus d, ℂ))
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (x : UnitAddTorus d) :
    ‖centeredRepetition j f x‖ ≤ 2 * B := by
  unfold centeredRepetition
  calc
    _ ≤ ‖f (j • x)‖ + ‖∫ y, f y‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hB _) (repetition_norm_integral_le hB)
    _ = _ := by ring

private def repetitionTest (j : ℕ) (w : C(UnitAddTorus d, ℂ)) : C(UnitAddTorus d, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, w x * centeredRepetition j f x
      map_add' := by
        intro f g
        have h (z : C(UnitAddTorus d, ℂ)) : Integrable (fun x => w x * centeredRepetition j z x) :=
          integrable_continuous (w.continuous.mul (centeredRepetition_continuous j z))
        rw [← integral_add (h f) (h g)]
        apply integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [centeredRepetition,ContinuousMap.add_apply,
          integral_add (integrable_continuous f.continuous) (integrable_continuous g.continuous)]
        ring
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [centeredRepetition,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
        ring }
    (‖w‖ * 2) (fun f => by
      apply repetition_norm_integral_le
      intro x
      rw [norm_mul,mul_assoc]
      exact mul_le_mul (w.norm_coe_le_norm x)
        (centeredRepetition_norm_le j f f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

private theorem integral_mFourier_eq (n : d → ℤ) :
    (∫ x, mFourier n x) = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) 0 n
  simpa only [ContinuousMap.inner_toLp,mFourierLp,← mFourier_neg,neg_zero,mFourier_zero,
    ContinuousMap.one_apply,map_one,mul_one,one_mul,eq_comm] using h

private theorem mFourier_repetition (j : ℕ) (n : d → ℤ) (x : UnitAddTorus d) :
    mFourier n (j • x) = mFourier (j • n) x := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.smul_apply,fourier_apply,Int.nsmul_eq_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm (j : ℤ),mul_smul,natCast_zsmul]

omit [Fintype d] in
private theorem nonresonance {j : ℕ} {q n : d → ℤ}
    (hq : ∀ i, (q i).natAbs < j) (hn : n ≠ 0) : q + j • n ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change n i ≠ 0 at hi
  have hcoord : q i + (j : ℤ) * n i = 0 := congrFun h i
  have heq : q i = -((j : ℤ) * n i) := by linarith
  have hj : j ≤ (q i).natAbs := by
    rw [heq,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right j (Int.natAbs_pos.mpr hi)
  exact (not_lt_of_ge hj) (hq i)

/-- Above the absolute values of the test frequency, every centered repeated
continuous profile is exactly orthogonal to that character. -/
theorem integral_mFourier_centered_repetition_eq_zero (q : d → ℤ) {j : ℕ}
    (hq : ∀ i, (q i).natAbs < j) (f : C(UnitAddTorus d, ℂ)) :
    (∫ x, mFourier q x * (f (j • x) - ∫ y, f y)) = 0 := by
  have hdense : Dense (Submodule.span ℂ (range (mFourier (d := d))) : Set C(UnitAddTorus d, ℂ)) := by
    intro g
    change g ∈ (Submodule.span ℂ (range (mFourier (d := d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  have hz : repetitionTest j (mFourier q) = 0 := by
    apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨n,rfl⟩
    change (∫ x, mFourier q x * (mFourier n (j • x) - ∫ y, mFourier n y)) = 0
    by_cases hn : n = 0
    · simp [hn,mFourier_zero]
    · simp only [integral_mFourier_eq,ite_eq_right hn,sub_zero,mFourier_repetition,← mFourier_add]
      exact ite_eq_right (nonresonance hq hn)
  exact DFunLike.congr_fun hz f

/-- Every continuous test weight has vanishing centered average against
integer repetition, uniformly over the bounded continuous profile family. -/
theorem weightedRepetition_uniform {X : Type*} (F : X → C(UnitAddTorus d, ℂ))
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ t x, ‖F t x‖ ≤ B) (w : C(UnitAddTorus d, ℂ)) :
    TendstoUniformly (fun (j : ℕ) t => ∫ x, w x * (F t (j • x) - ∫ y, F t y)) 0 atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ := ε / (2 * B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hw : w ∈ closure (Submodule.span ℂ (range (mFourier (d := d))) : Set C(UnitAddTorus d,ℂ)) := by
    change w ∈ (Submodule.span ℂ (range (mFourier (d := d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨p,hp,hdist⟩ := Metric.mem_closure_iff.mp hw δ hδ
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  let S := c.support
  let J := S.sup (fun q => Finset.univ.sup (fun i => (q i).natAbs))
  have hpoly (x : UnitAddTorus d) : p x = ∑ q ∈ S, c q * mFourier q x := by
    rw [← hc,Finsupp.sum,ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,S]
  filter_upwards [eventually_ge_atTop (J+1)] with j hj
  intro t
  have hpzero : (∫ x, p x * centeredRepetition j (F t) x) = 0 := by
    simp_rw [hpoly,Finset.sum_mul,mul_assoc]
    have hf (q : d → ℤ) : Integrable (fun x => c q * (mFourier q x * centeredRepetition j (F t) x)) :=
      (integrable_continuous ((mFourier q).continuous.mul
        (centeredRepetition_continuous j (F t)))).const_mul (c q)
    rw [integral_finsetSum S (fun q _ => hf q)]
    apply Finset.sum_eq_zero
    intro q hq
    have hfreq (i : d) : (q i).natAbs < j := by
      calc
        _ ≤ Finset.univ.sup (fun l => (q l).natAbs) := Finset.le_sup (Finset.mem_univ i)
        _ ≤ J := Finset.le_sup (f := fun r => Finset.univ.sup (fun l => (r l).natAbs)) hq
        _ < j := lt_of_lt_of_le (Nat.lt_succ_self J) hj
    rw [integral_const_mul]
    change c q * (∫ x, mFourier q x * (F t (j • x) - ∫ y, F t y)) = 0
    rw [integral_mFourier_centered_repetition_eq_zero q hfreq (F t),mul_zero]
  have hdiff : (∫ x, w x * centeredRepetition j (F t) x) =
      ∫ x, (w-p) x * centeredRepetition j (F t) x := by
    have hf (z : C(UnitAddTorus d, ℂ)) : Integrable (fun x => z x * centeredRepetition j (F t) x) :=
      integrable_continuous (z.continuous.mul (centeredRepetition_continuous j (F t)))
    simp_rw [ContinuousMap.sub_apply,sub_mul]
    rw [integral_sub (hf w) (hf p),hpzero,sub_zero]
  rw [Pi.zero_apply,dist_zero_left]
  change ‖∫ x, w x * centeredRepetition j (F t) x‖ < ε
  rw [hdiff]
  calc
    _ ≤ δ * (2 * B) := by
      apply repetition_norm_integral_le
      intro x
      rw [norm_mul]
      have hx : ‖(w-p) x‖ ≤ δ := ((w-p).norm_coe_le_norm x).trans
        (le_of_lt (by simpa only [dist_eq_norm] using hdist))
      exact mul_le_mul hx (centeredRepetition_norm_le j (F t) (hF t) x) (norm_nonneg _) hδ.le
    _ < ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity : 0 < 2 * B + 1)).mpr (by linarith)

end PeriodicAcoustic.Class39
