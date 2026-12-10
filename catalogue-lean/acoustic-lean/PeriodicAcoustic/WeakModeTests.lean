import PeriodicAcoustic.FourierDomain
import PeriodicAcoustic.FreeFibre

/-! For a bounded measurable tensor, testing the weak equation against each
Fourier mode suffices. All limits here are in L² for the value and gradients. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped BigOperators ComplexConjugate Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem multiplier_memLp {A : Field} (hA : BoundedField A) (i j : Fin 3)
    (f : CellL2) :
    MemLp (fun x => (A x i j : ℂ) * f x) 2 (volume : Measure Cell) := by
  obtain ⟨b, hb⟩ := hA.bound
  have hc : MemLp (fun x => (A x i j : ℂ)) ⊤ (volume : Measure Cell) :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hA.measurable i j)) b (by simpa using hb i j)
  exact (Lp.memLp f).mul' hc

/-- With the right argument fixed, the form is a sum of nine L² inner products.
The representing vectors are the entries of A times the corresponding gradients. -/
theorem weakForm_left_representation {A : Field} (hA : BoundedField A) {k : Phase}
    (u : FormVector k) :
    ∃ G : Fin 3 → Fin 3 → CellL2,
      ∀ v : FormVector k, weakForm A v u = ∑ i, ∑ j, inner ℂ (v.grad i) (G i j) := by
  let G (i j : Fin 3) := (multiplier_memLp hA i j (u.grad j)).toLp _
  have hG : ∀ᵐ x ∂(volume : Measure Cell), ∀ i j, G i j x = (A x i j : ℂ) * u.grad j x := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (multiplier_memLp hA i j (u.grad j)).coeFn_toLp
  refine ⟨G, fun v => ?_⟩
  have hI (i j : Fin 3) := L2.integrable_inner (𝕜 := ℂ) (v.grad i) (G i j)
  calc
    weakForm A v u = ∫ x, ∑ i, ∑ j, inner ℂ (v.grad i x) (G i j x) := by
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      simp only [pairing, hx, RCLike.inner_apply, mul_assoc]
    _ = ∑ i, ∑ j, inner ℂ (v.grad i) (G i j) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hI i j)]
      simp only [L2.inner_def]

private theorem mode_grad_inner_hasSum (k : Phase) (v : FormVector k) (i : Fin 3) (G : CellL2) :
    HasSum (fun n => conj (mFourierCoeff v.val n) * inner ℂ ((modeVector k n).grad i) G)
      (inner ℂ (v.grad i) G) := by
  have ht := (tendsto_truncate_grad k v i).inner
    (𝕜 := ℂ) (tendsto_const_nhds (x := G))
  have hterm (n : Index) :
      conj (mFourierCoeff v.val n) * inner ℂ ((modeVector k n).grad i) G =
        conj (mFourierCoeff (v.grad i) n) * inner ℂ (mFourierBasis n) G := by
    change _ * inner ℂ ((momentum k n i : ℂ) • mFourierBasis n) G = _
    rw [inner_smul_left, v.grad_coeff, map_mul]
    ring
  simp_rw [hterm]
  change Tendsto (fun S : Finset Index => ∑ n ∈ S, _) atTop (𝓝 _)
  simpa only [truncateFormVector, fourierPolynomial, sum_inner, inner_smul_left] using ht

/-- The weak form with an arbitrary left test equals the Fourier expansion
in that test. The sum converges unconditionally. -/
theorem weakForm_mode_hasSum {A : Field} (hA : BoundedField A) {k : Phase}
    (v u : FormVector k) :
    HasSum (fun n => conj (mFourierCoeff v.val n) * weakForm A (modeVector k n) u)
      (weakForm A v u) := by
  obtain ⟨G, hG⟩ := weakForm_left_representation hA u
  have h := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => mode_grad_inner_hasSum k v i (G i j)
  simpa only [hG, Finset.mul_sum] using h

/-- A finitely supported left test gives an exact finite sum of plane-wave tests. -/
theorem weakForm_eq_sum_of_fourier_support {A : Field} (hA : BoundedField A) {k : Phase}
    (v u : FormVector k) (S : Finset Index) (hoff : ∀ n ∉ S, mFourierCoeff v.val n = 0) :
    weakForm A v u = ∑ n ∈ S, conj (mFourierCoeff v.val n) * weakForm A (modeVector k n) u := by
  rw [← (weakForm_mode_hasSum hA v u).tsum_eq]
  exact tsum_eq_sum fun n hn => by simp [hoff n hn]

/-- The weak eigen-equation for a bounded measurable field is determined by
testing its left argument on individual plane waves. -/
theorem weak_equation_of_mode_tests {A : Field} (hA : BoundedField A) {k : Phase} (E : ℝ)
    (u : FormVector k)
    (hm : ∀ n, weakForm A (modeVector k n) u = (E : ℂ) * inner ℂ (modeVector k n).val u.val)
    (v : FormVector k) :
    weakForm A v u = (E : ℂ) * inner ℂ v.val u.val := by
  have h := weakForm_mode_hasSum hA v u
  have ht := (tendsto_truncate_val k v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := u.val))
  have hmass : HasSum (fun n => conj (mFourierCoeff v.val n) *
      inner ℂ (modeVector k n).val u.val) (inner ℂ v.val u.val) := by
    change Tendsto (fun S : Finset Index => ∑ n ∈ S, _) atTop (𝓝 _)
    simpa only [truncateFormVector, fourierPolynomial, sum_inner, inner_smul_left, modeVector]
      using ht
  apply h.unique
  simpa only [hm, mul_left_comm] using hmass.mul_left (E : ℂ)

end PeriodicAcoustic
