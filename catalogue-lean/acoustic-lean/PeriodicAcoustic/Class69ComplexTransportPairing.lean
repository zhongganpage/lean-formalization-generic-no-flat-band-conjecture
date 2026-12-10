import PeriodicAcoustic.Class69ComplexCoordinatePullback
import PeriodicAcoustic.Class69MassTransportExclusion

/-! Exact complex weak-form transport with the two opposite-conjugate
gauges in the test and trial variables. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

private theorem integral_pairing_eq_sum_entry (A : Field) (hA : BoundedField A)
    (v u : Fin 3 → CellL2) :
    (∫ x, pairing A x (fun i => v i x) (fun j => u j x)) =
      ∑ i, ∑ j, inner ℂ (v i) (fieldEntryCLM A hA i j (u j)) := by
  let G (i j : Fin 3) := fieldEntryCLM A hA i j (u j)
  have hG : ∀ᵐ x ∂(volume : Measure Cell), ∀ i j, G i j x = (A x i j:ℂ)*u j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => fieldEntryCLM_ae A hA i j (u j)
  have hI (i j : Fin 3) := L2.integrable_inner (𝕜 := ℂ) (v i) (G i j)
  calc
    _ = ∫ x, ∑ i, ∑ j, inner ℂ (v i x) (G i j x) := by
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      simp only [pairing,hx,RCLike.inner_apply,mul_assoc]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hI i j)]
      simp only [L2.inner_def,G]

private theorem two_gauges_inner {η θ : ℂ} (h : conj η*θ = 1) (v u : ℂ) :
    inner ℂ (η*v) (θ*u) = inner ℂ v u := by
  simp only [RCLike.inner_apply,map_mul]
  calc
    _ = (u*conj v)*(conj η*θ) := by ring
    _ = _ := by rw [h,mul_one]

set_option maxHeartbeats 4000000 in
private theorem two_gauges_transformed_pairing
    (F : Cell → Cell) (D A C : Field) (jac : Cell → ℝ) (x : Cell)
    {η θ : ℂ} (h : conj η*θ = 1)
    (hm : ∀ i j, jac x*C (F x) i j = ∑ p, ∑ r, D x i p*A x p r*D x j r)
    (v u : Fin 3 → ℂ) :
    pairing A x (fun p => η*∑ i, (D x i p:ℂ)*v i) (fun r => θ*∑ j, (D x j r:ℂ)*u j) =
      (jac x:ℂ)*pairing C (F x) v u := by
  have hc (i j : Fin 3) : (jac x:ℂ)*(C (F x) i j:ℂ) =
      ∑ p, ∑ r, (D x i p:ℂ)*(A x p r:ℂ)*(D x j r:ℂ) := by exact_mod_cast hm i j
  simp only [pairing,two_gauges_inner h]
  conv_rhs => simp only [Finset.mul_sum]
  simp_rw [← mul_assoc (jac x:ℂ),hc]
  simp only [RCLike.inner_apply,map_sum,map_mul,Complex.conj_ofReal]
  simp only [Fin.sum_univ_three]
  ring

theorem conductivityChange_complexPairing
    {F : Cell → Cell} {D A C : Field} {jac density : Cell → ℝ}
    (h : ConductivityChange F D A C jac density)
    (hA : BoundedField A) (hC : BoundedField C) (hr : BoundedPotential density)
    (z : Fin 3 → ℂ) (E : ℝ)
    (P : ComplexFibreCoordinatePullback F D z)
    (Q : ComplexFibreCoordinatePullback F D (fun i => conj (z i)))
    (hCancel : ∀ᵐ x ∂(volume : Measure Cell), conj (Q.gauge x)*P.gauge x = 1)
    (v u : formGraph 0) :
    inner ℂ (Q.map v) (complexFormPencil A hA E z (P.map u)) =
      inner ℂ v (complexPencilWithPotential C hC 0 (-(E:ℂ) • potentialOperator density hr) z u) := by
  rw [inner_complexFormPencil,inner_complexPencilWithPotential,inner_complexFormPencil]
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,smul_apply,inner_smul_right]
  have hMass : inner ℂ (formGraphValue 0 (Q.map v)) (formGraphValue 0 (P.map u)) =
      inner ℂ (formGraphValue 0 v) (potentialOperator density hr (formGraphValue 0 u)) := by
    rw [inner_potentialOperator,h.integrate,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Q.value_ae v,P.value_ae u,hCancel,h.inverseJacobian] with x hv hu hc hj
    rw [hv,hu,two_gauges_inner hc]
    have hj' : (jac x:ℂ)*(density (F x):ℂ) = 1 := by exact_mod_cast hj
    simp only [RCLike.inner_apply]
    linear_combination -(formGraphValue 0 u (F x)*conj (formGraphValue 0 v (F x)))*hj'
  rw [hMass]
  let z' (i : Fin 3) := conj (z i)
  have hSums : (∑ i, ∑ j, inner ℂ (complexCoordinateGradient z' i (Q.map v))
      (fieldEntryCLM A hA i j (complexCoordinateGradient z j (P.map u)))) =
      ∑ i, ∑ j, inner ℂ (complexCoordinateGradient z' i v)
        (fieldEntryCLM C hC i j (complexCoordinateGradient z j u)) := by
    rw [← integral_pairing_eq_sum_entry A hA,← integral_pairing_eq_sum_entry C hC]
    conv_rhs => rw [h.integrate]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (Q.grad_ae v),ae_all_iff.mpr (P.grad_ae u),hCancel,h.matrix]
      with x hv hu hc hm
    change pairing A x (fun i => complexCoordinateGradient (fun i => conj (z i)) i (Q.map v) x)
      (fun j => complexCoordinateGradient z j (P.map u) x) =
      (jac x:ℂ)*pairing C (F x) (fun i => complexCoordinateGradient (fun i => conj (z i)) i v (F x))
        (fun j => complexCoordinateGradient z j u (F x))
    simp only [hv,hu]
    exact two_gauges_transformed_pairing F D A C jac x hc hm _ _
  change (∑ i, ∑ j, inner ℂ (complexCoordinateGradient z' i (Q.map v))
      (fieldEntryCLM A hA i j (complexCoordinateGradient z j (P.map u)))) - _ =
      (∑ i, ∑ j, inner ℂ (complexCoordinateGradient z' i v)
        (fieldEntryCLM C hC i j (complexCoordinateGradient z j u))) + _
  rw [hSums]
  ring

theorem conductivityChange_complexInjective_iff
    {F : Cell → Cell} {D A C : Field} {jac density : Cell → ℝ}
    (h : ConductivityChange F D A C jac density)
    (hA : BoundedField A) (hC : BoundedField C) (hr : BoundedPotential density)
    (z : Fin 3 → ℂ) (E : ℝ)
    (P : ComplexFibreCoordinatePullback F D z)
    (Q : ComplexFibreCoordinatePullback F D (fun i => conj (z i)))
    (hCancel : ∀ᵐ x ∂(volume : Measure Cell), conj (Q.gauge x)*P.gauge x = 1) :
    Function.Injective (complexFormPencil A hA E z) ↔
      Function.Injective (complexPencilWithPotential C hC 0 (-(E:ℂ) • potentialOperator density hr) z) := by
  let A' := complexFormPencil A hA E z
  let C' := complexPencilWithPotential C hC 0 (-(E:ℂ) • potentialOperator density hr) z
  have hP (v u : formGraph 0) := conductivityChange_complexPairing h hA hC hr z E P Q hCancel v u
  rw [injective_iff_map_eq_zero A',injective_iff_map_eq_zero C']
  constructor
  · intro hi u hu
    have hz : A' (P.map u) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      obtain ⟨v,hv⟩ := Q.bijective.surjective (A' (P.map u))
      have hh := hP v u
      change inner ℂ (Q.map v) (A' (P.map u)) = inner ℂ v (C' u) at hh
      rwa [hv,hu,inner_zero_right] at hh
    exact P.bijective.injective ((hi _ hz).trans P.map_zero.symm)
  · intro hi u hu
    obtain ⟨w,hw⟩ := P.bijective.surjective u
    have hz : C' w = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      have hh := hP (C' w) w
      change inner ℂ (Q.map (C' w)) (A' (P.map w)) = inner ℂ (C' w) (C' w) at hh
      rw [hw,hu,inner_zero_right] at hh
      exact hh.symm
    rw [← hw,hi _ hz,P.map_zero]

end PeriodicAcoustic.Class69

