import PeriodicAcoustic.Class61WindowData
import PeriodicAcoustic.Class54SparseOrderedReplay

/-! The literal Class 61 endpoint matrices and their certified stable
minimum-degree interval replay. -/

open UnitAddTorus Matrix

namespace PeriodicAcoustic.Class61

open Class52 Class52.SparseReplay

/-- The executable source endpoint. Cache the two finite supports before
evaluating its sparse entries. -/
def sourceEndpoint (r : WideWindowRow) (lower : Bool) : Endpoint :=
  let F := coreIndices r
  if lower then
    let G := lowerIndices r
    ⟨G, r.gamma1, r.gamma2, scaledGaussianHybridEntry r.gamma1 r.gamma2 r.upper F G⟩
  else
    ⟨F, r.gamma1, r.gamma2, scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower F false⟩

theorem sourceEndpoint_zero_outside (r : WideWindowRow) (lower : Bool) (i j : Index)
    (hne : i ≠ j) (hd : j - i ∉ class52StencilDifferences) :
    (sourceEndpoint r lower).scaledEntry i j = (0, 0) := by
  cases lower
  · exact scaledGaussianMatrixEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd
  · exact scaledGaussianHybridEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd

/-- The literal endpoint order is exactly the source initial order
followed by minimum-current-degree symbolic fill with stable ties. -/
theorem sourceEndpoint_pivotLabels_eq (r : WideWindowRow) (lower : Bool) :
    let p := sourceEndpoint r lower
    p.pivotLabels =
      SparseFill.order (SparseFill.ofAdjacency (class52OrderedLabels p.gamma1 p.gamma2 p.support)
        (fun i j => decide (p.scaledEntry i j ≠ (0, 0)))) :=
  minimumDegreeLabels_eq_source _ _ _ _ (sourceEndpoint_zero_outside r lower)

noncomputable def endpointMatrix (r : WideWindowRow) (lower : Bool) :
    Matrix (sourceEndpoint r lower).support (sourceEndpoint r lower).support ℂ :=
  match lower with
  | false => upperMatrix r
  | true => lowerMatrix r

theorem endpointMatrix_isHermitian (r : WideWindowRow) (lower : Bool) :
    (endpointMatrix r lower).IsHermitian := by
  cases lower
  · exact upperMatrix_isHermitian r
  · exact lowerMatrix_isHermitian r

theorem sourceEndpoint_scaledEntry_eq (r : WideWindowRow) (lower : Bool)
    (i j : (sourceEndpoint r lower).support) :
    let q := (sourceEndpoint r lower).scaledEntry i j
    (⟨(q.1 : ℝ), (q.2 : ℝ)⟩ : ℂ) = (50 : ℂ) * endpointMatrix r lower i j := by
  cases lower
  · exact scaledUpperEntry_cast r i j
  · exact scaledLowerEntry_cast r i j

def endpointReport (r : WideWindowRow) (lower : Bool) : Except ℕ IntervalReplay.PanelReport :=
  (sourceEndpoint r lower).runReport

/-- In addition to successful interval arithmetic, require the source
size, negative count, and strict bound on the least absolute pivot. -/
def endpointAccepted (r : WideWindowRow) (lower : Bool) : Bool :=
  (sourceEndpoint r lower).accepts (if lower then r.lowerSize else r.upperSize)
    r.negativeCount (if lower then r.lowerPivotThousandth else r.upperPivotThousandth)

theorem endpointSpectral_of_accepted (r : WideWindowRow) (lower : Bool)
    (h : endpointAccepted r lower = true) :
    let hM := endpointMatrix_isHermitian r lower
    {j | hM.eigenvalues j < 0}.ncard = r.negativeCount ∧ ∀ j, hM.eigenvalues j ≠ 0 :=
  Endpoint.inertia_of_accepts _ (endpointMatrix_isHermitian r lower)
    (sourceEndpoint_zero_outside r lower) (sourceEndpoint_scaledEntry_eq r lower) h

/-- Both accepted replays prove the exact hypotheses of the physical
dominant-extended bracket, on its two distinct finite input sets. -/
theorem endpointInertia_of_replay (r : WideWindowRow)
    (hu : endpointAccepted r false = true) (hl : endpointAccepted r true = true) :
    EndpointInertia r := by
  have hU := endpointSpectral_of_accepted r false hu
  have hL := endpointSpectral_of_accepted r true hl
  exact ⟨hU.1, hL.1, hU.2, hL.2⟩

theorem noFlatOn_Class61_of_replay
    (h58 : NoFlatOn Class49.tensor.field (Set.Icc 0 (((2614 : ℝ) / 100) * Real.pi^2)))
    (h : ∀ i : Fin 9, endpointAccepted (windowRow i) false = true ∧
      endpointAccepted (windowRow i) true = true) :
    NoFlatOn Class49.tensor.field (Set.Icc 0 (((2943 : ℝ) / 100) * Real.pi^2)) :=
  noFlatOn_Class61_of_endpointInertia h58
    (fun i => endpointInertia_of_replay (windowRow i) (h i).1 (h i).2)

end PeriodicAcoustic.Class61
