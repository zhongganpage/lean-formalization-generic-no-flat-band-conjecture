import PeriodicAcoustic.Class58Neighborhood
import PeriodicAcoustic.Class54SparseHashReplay
import PeriodicAcoustic.Class55CachedGaussianEntries

/-! The exact sparse replay for the six wider real-fibre comparisons. -/

noncomputable section

open UnitAddTorus Matrix

namespace PeriodicAcoustic.Class58

open Class52 Class52.SparseReplay

private def sourceEndpoint (r : WideWindowRow) (lower : Bool) : Endpoint :=
  let F := coreIndices r
  if lower then
    let G := lowerIndices r
    ⟨G, r.gamma1, r.gamma2, scaledGaussianHybridEntry r.gamma1 r.gamma2 r.upper F G⟩
  else
    ⟨F, r.gamma1, r.gamma2, scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower F false⟩

/-- Evaluate the dominant-extended stencil with cached support membership. -/
def cachedSourceEndpoint (r : WideWindowRow) (lower : Bool) : Endpoint :=
  let F := coreIndices r
  if lower then
    let G := lowerIndices r
    ⟨G, r.gamma1, r.gamma2, cachedGaussianHybridEntry r.gamma1 r.gamma2 r.upper F G⟩
  else
    ⟨F, r.gamma1, r.gamma2, scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower F false⟩

private theorem cachedSourceEndpoint_eq (r : WideWindowRow) (lower : Bool) :
    cachedSourceEndpoint r lower = sourceEndpoint r lower := by
  cases lower
  · rfl
  · simp only [cachedSourceEndpoint,sourceEndpoint,ite_true,cachedGaussianHybridEntry_eq]

def cachedEndpointAccepted (r : WideWindowRow) (lower : Bool) : Bool :=
  (cachedSourceEndpoint r lower).fastAccepts (if lower then r.lowerSize else r.upperSize)
    r.negativeCount (if lower then r.lowerPivotThousandth else r.upperPivotThousandth)

private def endpointMatrix (r : WideWindowRow) (lower : Bool) :
    Matrix (sourceEndpoint r lower).support (sourceEndpoint r lower).support ℂ :=
  match lower with
  | false => upperMatrix r
  | true => lowerMatrix r

private theorem endpointMatrix_isHermitian (r : WideWindowRow) (lower : Bool) :
    (endpointMatrix r lower).IsHermitian := by
  cases lower
  · exact upperMatrix_isHermitian r
  · exact lowerMatrix_isHermitian r

private theorem sourceEndpoint_zero_outside (r : WideWindowRow) (lower : Bool) (i j : Index)
    (hne : i ≠ j) (hd : j-i ∉ class52StencilDifferences) :
    (sourceEndpoint r lower).scaledEntry i j = (0,0) := by
  cases lower
  · exact scaledGaussianMatrixEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd
  · exact scaledGaussianHybridEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd

private theorem sourceEndpoint_scaledEntry_eq (r : WideWindowRow) (lower : Bool)
    (i j : (sourceEndpoint r lower).support) :
    let q := (sourceEndpoint r lower).scaledEntry i j
    (⟨(q.1 : ℝ),(q.2 : ℝ)⟩ : ℂ) = (50 : ℂ)*endpointMatrix r lower i j := by
  cases lower
  · exact scaledUpperEntry_cast r i j
  · exact scaledLowerEntry_cast r i j

private theorem endpointSpectral_of_cachedReplay (r : WideWindowRow) (lower : Bool)
    (h : cachedEndpointAccepted r lower = true) :
    let hM := endpointMatrix_isHermitian r lower
    {j | hM.eigenvalues j < 0}.ncard = r.negativeCount ∧ ∀ j, hM.eigenvalues j ≠ 0 := by
  unfold cachedEndpointAccepted at h
  rw [cachedSourceEndpoint_eq,Endpoint.fastAccepts_eq] at h
  exact Endpoint.inertia_of_accepts _ (endpointMatrix_isHermitian r lower)
    (sourceEndpoint_zero_outside r lower) (sourceEndpoint_scaledEntry_eq r lower) h

theorem endpointInertia_of_cachedReplay (r : WideWindowRow)
    (hu : cachedEndpointAccepted r false = true) (hl : cachedEndpointAccepted r true = true) :
    EndpointInertia r := by
  have hU := endpointSpectral_of_cachedReplay r false hu
  have hL := endpointSpectral_of_cachedReplay r true hl
  exact ⟨hU.1,hL.1,hU.2,hL.2⟩

theorem noFlatOn_Class58_of_cachedReplay
    (h55 : NoFlatOn Class49.tensor.field (Set.Icc 0 (((2070 : ℝ)/100)*Real.pi^2)))
    (h : ∀ i : Fin 6, cachedEndpointAccepted (windowRow i) false = true ∧
      cachedEndpointAccepted (windowRow i) true = true) :
    NoFlatOn Class49.tensor.field (Set.Icc 0 (((2614 : ℝ)/100)*Real.pi^2)) :=
  noFlatOn_Class58_of_endpointInertia h55
    (fun i => endpointInertia_of_cachedReplay (windowRow i) (h i).1 (h i).2)

end PeriodicAcoustic.Class58
