import PeriodicAcoustic.Class38FiniteReferenceInverse
import PeriodicAcoustic.Class38FiniteReferenceSigned
import PeriodicAcoustic.Class38ConjugateOuterReference

/-! The finite-degree physical reference inverse at both conjugate
heights. The zero axial block is left for its separate transverse gap. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

structure IsFiniteReferenceWeakInverse (N : ℕ) (T : formGraph 0 →L[ℂ] formGraph 0)
    (Y : CellL2 →L[ℂ] formGraph 0) : Prop where
  noZero : ∀ f : CellL2, axialProjection 0 (Y f) = 0
  weak : ∀ (f : CellL2) (v : formGraph 0), axialProjection 0 v = 0 →
    finiteReferenceDiagonalPairing N T v (Y f) = inner ℂ (formGraphValue 0 v) f
  unique : ∀ (f : CellL2) (u : formGraph 0), axialProjection 0 u = 0 →
    (∀ v : formGraph 0, axialProjection 0 v = 0 →
      finiteReferenceDiagonalPairing N T v u = inner ℂ (formGraphValue 0 v) f) →
    u = Y f

/-- The two exterior sign blocks and every nonzero retained row are
invertible at either height. The direct-sum physical norm has no factor
depending on the number of retained rows. -/
theorem exists_stationaryFiniteReferenceInverse_of_cutoff
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    let U := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) (((-τ : ℝ) : ℂ)*Complex.I))
    let ρ := (τ*(2*Real.pi*a))⁻¹
    ∃ Y Y' : CellL2 →L[ℂ] formGraph 0,
      let R := (formGraphValue 0).comp Y
      let R' := (formGraphValue 0).comp Y'
      IsFiniteReferenceWeakInverse N T Y ∧ IsFiniteReferenceWeakInverse N U Y' ∧
      ‖R‖ ≤ ρ ∧ R.adjoint = R' ∧ HasFiniteReferenceRows T R ρ ∧ HasFiniteReferenceRows U R' ρ := by
  dsimp only
  let z := alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)
  let z' := fun i => conj (z i)
  let T := complexFormPencil (stationaryField α G c) hA E z
  let U := complexFormPencil (stationaryField α G c) hA E z'
  let γ := τ*(2*Real.pi*a)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hc := stationaryField_continuous α G c hα hG
  have hs := stationaryField_symmetric α G c hGsym
  obtain ⟨d,hd,hell⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive α G c (fun x => ha.trans_le (hfloor x)) hGpos)
  obtain ⟨dT,hdT,BT,hBT,hReT⟩ := physicalGarding (stationaryField α G c) hA hc hs hd hell E z
  obtain ⟨dU,hdU,BU,hBU,hReU⟩ := physicalGarding (stationaryField α G c) hA hc hs hd hell E z'
  have hAdj (v u : formGraph 0) : inner ℂ v (T u) = star (inner ℂ u (U v)) :=
    complexFormPencil_conjugate_pairing _ hA hs E z v u
  have himEq (v : formGraph 0) : (inner ℂ v (T v)).im = -(inner ℂ v (U v)).im := by
    have h := congrArg Complex.im (hAdj v v)
    change (inner ℂ v (T v)).im = (conj (inner ℂ v (U v))).im at h
    simpa only [Complex.conj_im] using h
  have hImT (r : FiniteReferenceBlock N) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ finiteReferenceOrientation r*(inner ℂ u.1 (T u.1)).im :=
    stationaryFiniteReference_signedGap α hα ha hfloor G hGsym b c hA hB E hτ.le hdegree hMN r u
  have hImU (r : FiniteReferenceBlock N) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ (-finiteReferenceOrientation r)*(inner ℂ u.1 (U u.1)).im := by
    rw [neg_mul,← mul_neg,← himEq]
    exact hImT r u
  choose S hS hNormS hUniqueS using fun r : FiniteReferenceBlock N =>
    exists_finiteBlockWeakInverse_signed N r T hdT hBT hγ (abs_finiteReferenceOrientation r) hReT (hImT r)
  choose Q hQ hNormQ hUniqueQ using fun r : FiniteReferenceBlock N =>
    exists_finiteBlockWeakInverse_signed N r U hdU hBU hγ
      (by rw [abs_neg,abs_finiteReferenceOrientation]) hReU (hImU r)
  have hSref : IsFiniteReferenceWeakInverse N T (finiteReferenceGraphSum S) :=
    ⟨finiteReferenceGraphSum_noZero S,finiteReferenceGraphSum_weak T S hS,
      finiteReferenceGraphSum_unique T S hUniqueS⟩
  have hQref : IsFiniteReferenceWeakInverse N U (finiteReferenceGraphSum Q) :=
    ⟨finiteReferenceGraphSum_noZero Q,finiteReferenceGraphSum_weak U Q hQ,
      finiteReferenceGraphSum_unique U Q hUniqueQ⟩
  have hSrow := finiteReferenceValueSum_hasRows T S hS hNormS
  have hQrow := finiteReferenceValueSum_hasRows U Q hQ hNormQ
  have hNorm := finiteReferenceValueSum_norm_le T S hS hγ
    (fun r => finiteReferenceOrientation r) (fun r => abs_finiteReferenceOrientation r) hImT
  have hAdj' := finiteReferenceValueSum_adjoint T U hAdj S Q hS hQ
  rw [← conj_alignedShift_imaginary]
  exact ⟨finiteReferenceGraphSum S,finiteReferenceGraphSum Q,hSref,hQref,hNorm,hAdj',hSrow,hQrow⟩

end PeriodicAcoustic.Class38
