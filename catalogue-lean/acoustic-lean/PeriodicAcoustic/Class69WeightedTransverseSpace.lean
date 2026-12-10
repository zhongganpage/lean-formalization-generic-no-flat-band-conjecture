import PeriodicAcoustic.Class69WeightedModalValues
import PeriodicAcoustic.Class37TransversePotential

/-! Positive transverse mass is realized by an exact square-root
identification with ordinary transverse L². -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem weightedTransverseTest_ae (m : C(TransverseCell,ℝ)) (f : TransverseL2) :
    ∀ᵐ x ∂(volume : Measure TransverseCell), weightedTransverseTest m f x = (m x:ℂ)*f x := by
  unfold weightedTransverseTest
  exact MemLp.coeFn_toLp _

theorem transversePotential_ae (m : TransverseCell → ℝ) (hm : Continuous m) (f : TransverseL2) :
    ∀ᵐ x ∂(volume : Measure TransverseCell), transversePotential m hm f x = (m x:ℂ)*f x := by
  let m' : C(TransverseCell,ℝ) := ⟨m,hm⟩
  have h : transversePotential m hm f = weightedTransverseTest m' f := by
    apply ext_inner_left ℂ
    intro v
    rw [inner_transversePotential,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedTransverseTest_ae m' f] with x hx
    rw [hx]
    rfl
  rw [h]
  exact weightedTransverseTest_ae m' f

theorem transversePotential_isSymmetric (m : TransverseCell → ℝ) (hm : Continuous m) :
    (transversePotential m hm).toLinearMap.IsSymmetric := by
  intro f g
  change inner ℂ (transversePotential m hm f) g = inner ℂ f (transversePotential m hm g)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [transversePotential_ae m hm f,transversePotential_ae m hm g] with x hf hg
  rw [hf,hg,RCLike.inner_apply',RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

def transverseMassSqrt (m : C(TransverseCell,ℝ)) : TransverseL2 →L[ℂ] TransverseL2 :=
  transversePotential (fun x => Real.sqrt (m x)) m.continuous.sqrt

private theorem transversePotential_leftInverse
    (a b : TransverseCell → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ x, a x*b x = 1) :
    Function.LeftInverse (transversePotential a ha) (transversePotential b hb) := by
  intro f
  apply Lp.ext
  filter_upwards [transversePotential_ae a ha (transversePotential b hb f),
    transversePotential_ae b hb f] with x h₁ h₂
  rw [h₁,h₂,← mul_assoc,← Complex.ofReal_mul,hab,Complex.ofReal_one,one_mul]

/-- Multiplication by the positive square root of mass is an invertible
bounded map on the transverse value space. -/
def transverseMassConjugation (m : C(TransverseCell,ℝ)) (hm : ∀ x, 0 < m x) :
    TransverseL2 ≃L[ℂ] TransverseL2 := by
  let a (x : TransverseCell) := Real.sqrt (m x)
  have ha : Continuous a := m.continuous.sqrt
  have ha₀ (x : TransverseCell) : a x ≠ 0 := (Real.sqrt_pos.mpr (hm x)).ne'
  let U := transversePotential (fun x => (a x)⁻¹) (ha.inv₀ ha₀)
  have hl : Function.LeftInverse U (transverseMassSqrt m) :=
    transversePotential_leftInverse _ _ _ _ (fun x => inv_mul_cancel₀ (ha₀ x))
  have hr : Function.RightInverse U (transverseMassSqrt m) :=
    transversePotential_leftInverse _ _ _ _ (fun x => mul_inv_cancel₀ (ha₀ x))
  exact
    { toLinearEquiv :=
        { (transverseMassSqrt m).toLinearMap with
          invFun := U
          left_inv := hl
          right_inv := hr }
      continuous_toFun := (transverseMassSqrt m).continuous
      continuous_invFun := U.continuous }

@[simp] theorem transverseMassConjugation_apply (m : C(TransverseCell,ℝ)) (hm : ∀ x, 0 < m x)
    (f : TransverseL2) : transverseMassConjugation m hm f = transverseMassSqrt m f :=
  rfl

theorem inner_transverseMassSqrt (m : C(TransverseCell,ℝ)) (hm : ∀ x, 0 ≤ m x)
    (v u : TransverseL2) :
    inner ℂ (transverseMassSqrt m v) (transverseMassSqrt m u) = transverseWeightedPair m v u := by
  rw [L2.inner_def,transverseWeightedPair]
  apply integral_congr_ae
  filter_upwards [transversePotential_ae (fun x => Real.sqrt (m x)) m.continuous.sqrt v,
    transversePotential_ae (fun x => Real.sqrt (m x)) m.continuous.sqrt u] with x hv hu
  change transverseMassSqrt m v x = (Real.sqrt (m x):ℂ)*v x at hv
  change transverseMassSqrt m u x = (Real.sqrt (m x):ℂ)*u x at hu
  rw [hv,hu]
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  have hs : (Real.sqrt (m x):ℂ)*(Real.sqrt (m x):ℂ) = (m x:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hm x)]
  linear_combination (conj (v x)*u x)*hs

/-- Totality in ordinary value-space coordinates transfers to the exact
weighted completeness hypothesis in the modal fibre proof. -/
theorem transverseWeighted_complete_of_massSqrt {ι : Type*}
    (m : C(TransverseCell,ℝ)) (hm : ∀ x, 0 < m x) (ψ : ι → TransverseL2)
    (hψ : ∀ f : TransverseL2, (∀ i, inner ℂ (transverseMassSqrt m (ψ i)) f = 0) → f = 0) :
    ∀ f : TransverseL2, (∀ i, transverseWeightedPair m (ψ i) f = 0) → f = 0 := by
  intro f hf
  have h0 : transverseMassSqrt m f = 0 := hψ _ (fun i => by
    rw [inner_transverseMassSqrt m (fun x => (hm x).le)]
    exact hf i)
  exact (transverseMassConjugation m hm).injective (by
    rw [map_zero,transverseMassConjugation_apply]
    exact h0)

end PeriodicAcoustic.Class69

