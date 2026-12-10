import PeriodicAcoustic.Class227FiniteCore
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Joining the literal finite and exterior comparisons in the full
periodic weak fibre. -/

noncomputable section

open UnitAddTorus Matrix Set
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace ComplexOrder

namespace PeriodicAcoustic.Inertia.R159

open Class49 Class52
attribute [local instance] circleHaarMeasureSpace

def Class227ExteriorBound (g : ℝ) : Prop :=
  ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ u : FormVector (etaAngularCornerPhase 0), Class227PlaneComplement u.val →
      (g*Real.pi^2) * (∑' r : {r // r ∉ class227Core}, ‖mFourierCoeff u.val r‖^2) ≤
        (∑' r : {r // r ∉ class227Core}, endpointDiagonalTerm u.val r) +
          (∑' r : class227OuterAngular, angularSquareTerm ε u.val r)

private theorem scaled_coreForm_eq (s e : ℝ) (f : CellL2) :
    Real.pi^2 * class227CoreForm s e (fun r => mFourierCoeff f r) =
      ((∑ r ∈ class227Core, endpointDiagonalTerm f r) -
        (e*Real.pi^2) * (∑ r ∈ class227Core, ‖mFourierCoeff f r‖^2)) +
      (∑ r ∈ class227AngularOutputs, angularSquareTerm s f r) +
      (∑ j : Fin 5, ∑ r ∈ class227AxialOutputs j,
        Real.pi^2 * ((squareWeightNumerator j : ℝ)/50) *
          ‖restrictedNormalizedStencilOutput (squareStencil j) class227Core f r‖^2) := by
  have hD : Real.pi^2 * (∑ r : class227Core, (class227CoreDiagonal r-e)*‖mFourierCoeff f r‖^2) =
      (∑ r ∈ class227Core, endpointDiagonalTerm f r) -
        (e*Real.pi^2) * (∑ r ∈ class227Core, ‖mFourierCoeff f r‖^2) := by
    rw [Finset.sum_coe_sort class227Core
      (fun r : Index => (class227CoreDiagonal r-e)*‖mFourierCoeff f r‖^2)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    unfold endpointDiagonalTerm class227CoreDiagonal
    ring
  have hA : Real.pi^2 * (∑ r ∈ class227AngularOutputs,
        (|angularCornerDifference r|/2) * ‖class227AngularRow s r (fun q => mFourierCoeff f q)‖^2) =
      ∑ r ∈ class227AngularOutputs, angularSquareTerm s f r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [class227AngularRow_eq s r hr f, angularSquareTerm]
    ring
  have hX : Real.pi^2 * (∑ j : Fin 5, ∑ r ∈ class227AxialOutputs j,
        ((squareWeightNumerator j : ℝ)/50)*‖finiteStencilRow (squareStencil j) class227Core r
          (fun q => mFourierCoeff f q)‖^2) =
      ∑ j : Fin 5, ∑ r ∈ class227AxialOutputs j, Real.pi^2 * ((squareWeightNumerator j : ℝ)/50) *
        ‖restrictedNormalizedStencilOutput (squareStencil j) class227Core f r‖^2 := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro r _
    rw [finiteStencilRow_eq_restricted]
    ring
  unfold class227CoreForm
  rw [mul_add, mul_add, hD, hA, hX]

theorem class227_endpoint_gap_of_core_and_exterior (s e g : ℝ)
    (hs : s = 1 ∨ s = -1) (hge : e < g)
    (hCore : (class227CoreMatrix s e).PosDef) (hExterior : Class227ExteriorBound g)
    (u : FormVector (etaAngularCornerPhase 0)) (hn : u.val ≠ 0)
    (hz : Class227PlaneComplement u.val) :
    (e*Real.pi^2) * ‖u.val‖^2 < (weakForm (etaField s) u u).re := by
  let v : class227Core → ℂ := fun r => mFourierCoeff u.val r
  let Mc := ∑ r ∈ class227Core, ‖mFourierCoeff u.val r‖^2
  let Me := ∑' r : {r // r ∉ class227Core}, ‖mFourierCoeff u.val r‖^2
  have hM : Mc + Me = ‖u.val‖^2 :=
    ((hasSum_sq_mFourierCoeff u.val).summable.sum_add_tsum_subtype_compl class227Core).trans
      (mass_eq_norm u.val)
  have hMe : 0 ≤ Me := tsum_nonneg (fun _ => sq_nonneg _)
  have hDiag := (endpointDiagonalTerm_hasSum u).summable.sum_add_tsum_subtype_compl class227Core
  have hlower := retained_eta_endpoint_fourierSquares_le hs u class227Core class227AngularOutputs
    class227OuterAngular class227AngularOutputs_disjoint_outer _ class227AxialOutputs_retained
  rw [← hDiag] at hlower
  have hvEq := scaled_coreForm_eq s e u.val
  change Real.pi^2 * class227CoreForm s e v = _ at hvEq
  have hExt := hExterior s hs u hz
  change (g*Real.pi^2)*Me ≤ _ at hExt
  have hscale : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have hjoin : (e*Real.pi^2)*Mc + Real.pi^2 * class227CoreForm s e v + (g*Real.pi^2)*Me ≤
      (weakForm (etaField s) u u).re := by
    unfold Mc
    linarith only [hlower, hvEq, hExt]
  have hextdiff : 0 < (g-e)*Real.pi^2 := mul_pos (sub_pos.mpr hge) hscale
  have hsum : 0 < Real.pi^2 * class227CoreForm s e v + ((g-e)*Real.pi^2)*Me := by
    by_cases hv0 : v = 0
    · have hvForm0 : class227CoreForm s e v = 0 := by
        rw [← class227CoreMatrix_quadratic, hv0]
        simp
      have hMc0 : Mc = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have h := congrFun hv0 ⟨r,hr⟩
        change mFourierCoeff u.val r = 0 at h
        simp [h]
      have hMePos : 0 < Me := by
        rw [hMc0, zero_add] at hM
        rw [hM]
        exact sq_pos_of_pos (norm_pos_iff.mpr hn)
      rw [hvForm0, mul_zero, zero_add]
      exact mul_pos hextdiff hMePos
    · have hPos : 0 < class227CoreForm s e v := by
        rw [← class227CoreMatrix_quadratic]
        exact (Complex.pos_iff.mp (hCore.dotProduct_mulVec_pos hv0)).1
      exact add_pos_of_pos_of_nonneg (mul_pos hscale hPos) (mul_nonneg hextdiff.le hMe)
  calc
    _ = (e*Real.pi^2)*(Mc+Me) := by rw [hM]
    _ < (e*Real.pi^2)*Mc + Real.pi^2 * class227CoreForm s e v + (g*Real.pi^2)*Me := by
      linarith only [hsum]
    _ ≤ _ := hjoin

/-- Both literal finite positive-definiteness certificates and the
exterior bound imply omission for the entire closed interval. -/
theorem noFlatOn_class227_of_finite_and_exterior (ε : ℝ) (hε : |ε| < 1)
    (g : ℝ) (hge : (104/25 : ℝ) < g) (hExterior : Class227ExteriorBound g)
    (hCore : ∀ s : ℝ, (s = 1 ∨ s = -1) → (class227CoreMatrix s (104/25)).PosDef) :
    NoFlatOn (etaField ε) (Icc 0 ((104/25 : ℝ)*Real.pi^2)) := by
  apply noFlatOn_class227_of_two_endpoint_gaps ε hε
  intro s hs u hn hz
  exact class227_endpoint_gap_of_core_and_exterior s (104/25) g hs hge (hCore s hs)
    hExterior u hn hz

end PeriodicAcoustic.Inertia.R159
