import PeriodicAcoustic.ScalarConductivityLimit

/-! The local potential from scalar congruence, identified by its actual
pointwise multiplier when the limiting Fourier Hessian has a real symbol. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter Set
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The contracted Hessian h is expressed with D = −i∂. -/
def scalarLiouvillePotential (f h : Cell → ℝ) (E : ℝ) (x : Cell) : ℝ :=
  - h x / f x - E / f x ^ 2

theorem scalarLiouvillePotential_bounded (f h : Cell → ℝ) (E : ℝ)
    (hf : Continuous f) (hh : Continuous h) (hn : ∀ x, f x ≠ 0) :
    BoundedPotential (scalarLiouvillePotential f h E) := by
  have hV : Continuous (scalarLiouvillePotential f h E) :=
    (hh.neg.div hf hn).sub (continuous_const.div (hf.pow 2) (fun x => pow_ne_zero 2 (hn x)))
  refine ⟨hV.aestronglyMeasurable, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_range hV.abs).bddAbove
  exact ⟨C, Eventually.of_forall fun x => hC (mem_range_self x)⟩

private theorem liouville_pair (f h : Cell → ℝ) (E : ℝ)
    (hn : ∀ x, f x ≠ 0) (hV : BoundedPotential (scalarLiouvillePotential f h E))
    (F H : CellL2 →L[ℂ] CellL2)
    (hF : ∀ g, ∀ᵐ x ∂(volume : Measure Cell), F g x = (f x : ℂ) * g x)
    (hH : ∀ g, ∀ᵐ x ∂(volume : Measure Cell), H g x = (h x : ℂ) * g x)
    (v u : CellL2) :
    inner ℂ (F v) (potentialOperator (scalarLiouvillePotential f h E) hV (F u)) =
      -inner ℂ (F v) (H u) - (E : ℂ) * inner ℂ v u := by
  simp only [L2.inner_def, ← integral_neg, ← integral_const_mul]
  have hi : Integrable (fun x : Cell => -inner ℂ (F v x) (H u x)) :=
    (L2.integrable_inner (𝕜 := ℂ) (F v) (H u)).neg
  have he : Integrable (fun x : Cell => (E : ℂ) * inner ℂ (v x) (u x)) :=
    (L2.integrable_inner (𝕜 := ℂ) v u).const_mul (E : ℂ)
  rw [← integral_sub hi he]
  apply integral_congr_ae
  filter_upwards [hF v, hF u, hH u, potentialOperator_ae (scalarLiouvillePotential f h E) hV (F u)]
    with x hv hu hess hw
  simp only [hw, hv, hu, hess, RCLike.inner_apply, map_mul, Complex.conj_ofReal, scalarLiouvillePotential]
  have hx : (f x : ℂ) ≠ 0 := by exact_mod_cast hn x
  push_cast
  field_simp

/-- The weak fibre at energy E corresponds at every phase to the constant
principal matrix with potential −h/f−E/f² at energy zero. -/
theorem ScalarMultiplierApproximation.present_iff_hessianPotential {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (f_cont : Continuous f) (h : Cell → ℝ) (h_cont : Continuous h)
    (hessian_ae : ∀ g, ∀ᵐ x ∂(volume : Measure Cell), p.hessian g x = (h x : ℂ) * g x)
    (m : ℝ) (hm : 0 < m) (floor : ∀ x, m ≤ f x) (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = B i j * f x ^ 2) (E : ℝ) (k : Phase) :
    Present A k E ↔ PresentWithPotential (constantTensor B hB).field
      (potentialOperator (scalarLiouvillePotential f h E)
        (scalarLiouvillePotential_bounded f h E f_cont h_cont (fun x => (hm.trans_le (floor x)).ne'))) k 0 := by
  let hn : ∀ x, f x ≠ 0 := fun x => (hm.trans_le (floor x)).ne'
  let hV := scalarLiouvillePotential_bounded f h E f_cont h_cont hn
  let W := potentialOperator (scalarLiouvillePotential f h E) hV
  let hco := physical_scalar_coercive f p.value p.value_ae m (Eventually.of_forall floor)
  obtain ⟨G, hG, hGt⟩ := exists_graphMultiplier_of_fourier_approx k p.supports p.coeff
    p.value p.derivative p.value_limit p.derivative_limit
  rw [← presentWithPotential_zero]
  apply potential_present_congr A (constantTensor B hB).field k k E 0 W G (graphMultiplier_bijective hG hm hco)
  intro v u
  rw [scalar_congruence_of_strong_limits B hB p.supports p.coeff p.realValue p.imaginaryDerivative
    f p.value p.hessian p.value_ae p.value_limit p.hessian_limit A hA hs k G hGt,
    hG.value, hG.value, liouville_pair f h E hn hV p.value p.hessian p.value_ae hessian_ae]
  simp only [zero_apply, inner_zero_right, add_zero]
  ring

end PeriodicAcoustic
