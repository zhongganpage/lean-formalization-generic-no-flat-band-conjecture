import PeriodicAcoustic.Class37SignedSchur
import PeriodicAcoustic.Class37SmoothAxialCoupling

/-! The linked complex pencil of Class 37 satisfies all the bounded
block hypotheses of the signed weak Schur criterion. The remaining
inputs are the reference central gap and the outer signed estimate. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A common bound on the central axial term and the two cross maps.
There is no dependence on energy, transverse phase, or constant slope. -/
def smoothAxialCouplingBudget (N : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) : ℝ :=
  let d := 2*Real.pi*N+‖s‖
  ‖axialProfileMultiplier α hα‖*d^2 +
    ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)‖*d

/-- Exact Class 37 linked-pencil Schur closure. The transverse stiffness
may be included in `G`. The central inverse enters via the estimate with
gap `R*g`; the only outer input is the signed estimate at the same phase. -/
theorem stationaryField_not_flat_of_smoothAxialSchur
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : Fin 2 → ℝ) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c))
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (stationaryField α G c) a)
    (E : ℝ) (s : ℂ) (N : ℕ) (S : formGraph 0 → formGraph 0)
    {R g κ : ℝ} (hκ : 0 < κ)
    (hsmall : let M := smoothAxialCouplingBudget N s α hα hs; M+M^2/κ < R*g)
    (hgap : ∀ x, axialBandGraphProjection N x = x → ∀ f : CellL2,
      (∀ p, axialBandGraphProjection N p = p →
        inner ℂ p (formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0) x) =
          inner ℂ (formGraphValue 0 p) f) →
      (R*g)*‖formGraphValue 0 x‖ ≤ ‖f‖)
    (hS : ∀ y, axialBandGraphProjection N y = 0 →
      axialBandGraphProjection N (S y) = 0 ∧ ‖formGraphValue 0 (S y)‖ ≤ ‖formGraphValue 0 y‖)
    (hsign : ∀ y, axialBandGraphProjection N y = 0 →
      κ*‖formGraphValue 0 y‖^2 ≤ (inner ℂ (S y)
        (complexFormPencil (stationaryField α G c) hA E
          (alignedShift (linkedPhase b c 0) (linkedDirection c) s) y)).im) :
    ¬ Flat (stationaryField α G c) E := by
  let A := stationaryField α G c
  let z := alignedShift (linkedPhase b c 0) (linkedDirection c) s
  let T := complexFormPencil A hA E z
  let T₀ := formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0)
  let V := formGraphValue 0
  let P := axialBandGraphProjection N
  let L := smoothAxialCoupling N s α hα hs
  let L' := (smoothAxialCoupling N (conj s) α hα hs).adjoint
  let M := smoothAxialCouplingBudget N s α hα hs
  have hL : ‖L‖ ≤ M := smoothAxialCoupling_opNorm_le N s α hα hs
  have hL' : ‖L'‖ ≤ M := smoothAxialCoupling_conj_adjoint_opNorm_le N s α hα hs
  have hnorm : ‖L‖ + ‖L'‖*‖L‖/κ < R*g := by
    have hprod : ‖L'‖*‖L‖ ≤ M^2 := by
      rw [pow_two]
      exact mul_le_mul hL' hL (norm_nonneg L) ((norm_nonneg L').trans hL')
    exact (add_le_add hL (div_le_div_of_nonneg_right hprod hκ.le)).trans_lt hsmall
  have hfrom (v u : formGraph 0) (hu : P u = u) :
      inner ℂ v (T u) = inner ℂ v (T₀ u) + inner ℂ (V v) (L (V u)) := by
    change inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) = _
    rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s v u]
    rw [smoothAxialCoupling_from_center_pairing s hα hs
      ((axialBandGraphProjection_fixed_iff N u).mp hu) v]
  have hto (v u : formGraph 0) (hv : P v = v) :
      inner ℂ v (T u) = inner ℂ v (T₀ u) + inner ℂ (V v) (L' (V u)) := by
    change inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) = _
    rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s v u]
    rw [smoothAxialCoupling_to_center_pairing s hα hs
      ((axialBandGraphProjection_fixed_iff N v).mp hv) u]
  have hreduce (v u : formGraph 0) :
      inner ℂ (P v) (T₀ u) = inner ℂ v (T₀ (P u)) :=
    transverseReference_axialBandProjection_pairing G c (linkedPhase b c 0) hB E N v u
  have hcenter (p x y : formGraph 0) (hp : P p = p) (hx : P x = x) (hy : P y = 0) :
      inner ℂ p (T (x+y)) = inner ℂ p (T₀ x) + inner ℂ (V p) (L (V x)+L' (V y)) := by
    have hz := hreduce p y
    rw [hp,hy,map_zero,inner_zero_right] at hz
    rw [map_add,inner_add_right,hfrom p x hx,hto p y hp,hz,zero_add,inner_add_right]
    abel
  have houter (p x y : formGraph 0) (hp : P p = 0) (hx : P x = x) :
      inner ℂ p (T (x+y)) = inner ℂ p (T y) + inner ℂ (V p) (L (V x)) := by
    have hz := hreduce p x
    rw [hp,hx,inner_zero_left] at hz
    rw [map_add,inner_add_right,hfrom p x hx,← hz,zero_add,add_comm]
  exact not_flat_of_signedWeakSchur A hA a ha hell E z P (axialBandGraphProjection_idempotent N)
    S (fun p x => inner ℂ p (T₀ x)) (fun p y => inner ℂ p (T y)) L L' L hκ hnorm
    hgap hS hsign hcenter (fun p x y hp hx _ => houter p x y hp hx)

end PeriodicAcoustic.Class37
