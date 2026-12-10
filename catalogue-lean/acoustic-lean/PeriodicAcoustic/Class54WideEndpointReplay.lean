import PeriodicAcoustic.Class54WideWindowData
import PeriodicAcoustic.Class54SparseHashReplay
import PeriodicAcoustic.Class55CachedGaussianEntries

/-! Use the exact sparse replay for both wider comparison rules. -/

noncomputable section

open UnitAddTorus Matrix

namespace PeriodicAcoustic.Class52.WideWindowRow

open Class52.SparseReplay

def sourceEndpoint (r : WideWindowRow) (lower : Bool) : Endpoint :=
  if lower then
    let F := r.upperIndices
    let G := r.lowerIndices
    let entry := if r.dominantOnlyLower then
        cachedGaussianHybridEntry r.gamma1 r.gamma2 r.upper F G
      else scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.upper G true
    ⟨G,r.gamma1,r.gamma2,entry⟩
  else
    ⟨r.upperIndices,r.gamma1,r.gamma2,
      scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower r.upperIndices false⟩

def cachedEndpointAccepted (r : WideWindowRow) (lower : Bool) : Bool :=
  (r.sourceEndpoint lower).fastAccepts (if lower then r.lowerSize else r.upperSize)
    r.negativeCount (if lower then r.lowerPivotThousandth else r.upperPivotThousandth)

private def endpointMatrix (r : WideWindowRow) (lower : Bool) :
    Matrix (r.sourceEndpoint lower).support (r.sourceEndpoint lower).support ℂ :=
  match lower with
  | false => r.upperMatrix
  | true => r.lowerMatrix

private theorem endpointMatrix_isHermitian (r : WideWindowRow) (lower : Bool) :
    (r.endpointMatrix lower).IsHermitian := by
  cases lower
  · exact r.upperMatrix_isHermitian
  · exact r.lowerMatrix_isHermitian

private theorem scaledEntry_zero_outside (r : WideWindowRow) (lower : Bool) (i j : Index)
    (hne : i ≠ j) (hd : j-i ∉ class52StencilDifferences) :
    (r.sourceEndpoint lower).scaledEntry i j = (0,0) := by
  cases lower
  · exact scaledGaussianMatrixEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd
  · simp only [sourceEndpoint,ite_true]
    split
    · rw [cachedGaussianHybridEntry_eq]
      exact scaledGaussianHybridEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd
    · exact scaledGaussianMatrixEntry_eq_zero_of_not_difference _ _ _ _ _ _ _ hne hd

private theorem scaledEntry_cast (r : WideWindowRow) (lower : Bool)
    (i j : (r.sourceEndpoint lower).support) :
    let q := (r.sourceEndpoint lower).scaledEntry i j
    (⟨(q.1 : ℝ),(q.2 : ℝ)⟩ : ℂ) = (50 : ℂ)*r.endpointMatrix lower i j := by
  cases lower
  · change (let q := scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower r.upperIndices false i j
      (⟨(q.1 : ℝ),(q.2 : ℝ)⟩ : ℂ)) = (50 : ℂ)*r.upperMatrix i j
    have h := funext (gaussianMatrixOutputs_upper_eq r.upperIndices)
    unfold upperMatrix upperOutputs
    rw [← h]
    exact scaledGaussianMatrixEntry_cast _ _ _ _ false i j
  · have hi : (i : Index) ∈ r.lowerIndices := i.property
    change (let q := (if r.dominantOnlyLower = true then
        cachedGaussianHybridEntry r.gamma1 r.gamma2 r.upper r.upperIndices r.lowerIndices
      else scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.upper r.lowerIndices true) i j
      (⟨(q.1 : ℝ),(q.2 : ℝ)⟩ : ℂ)) = (50 : ℂ)*r.lowerMatrix i j
    by_cases h : r.dominantOnlyLower = true
    · rw [ite_eq_left h,cachedGaussianHybridEntry_eq]
      have ho : r.lowerOutputs = dominantRetainedOutputs r.upperIndices r.lowerIndices := by
        funext k
        exact ite_eq_left h
      unfold lowerMatrix
      rw [ho]
      exact scaledGaussianHybridEntry_cast _ _ _ _ _ i j
        (widePadded_nonzero_axial _ _ _ _ _ hi)
    · rw [ite_eq_right h]
      have ho : r.lowerOutputs = gaussianMatrixOutputs r.lowerIndices true := by
        funext k
        exact ite_eq_right h
      unfold lowerMatrix
      rw [ho]
      exact scaledGaussianMatrixEntry_cast _ _ _ _ true i j

private theorem endpointSpectral_of_cachedReplay (r : WideWindowRow) (lower : Bool)
    (h : r.cachedEndpointAccepted lower = true) :
    let hM := endpointMatrix_isHermitian r lower
    {j | hM.eigenvalues j < 0}.ncard = r.negativeCount ∧ ∀ j, hM.eigenvalues j ≠ 0 := by
  unfold cachedEndpointAccepted at h
  rw [Endpoint.fastAccepts_eq] at h
  exact Endpoint.inertia_of_accepts _ (endpointMatrix_isHermitian r lower)
    (scaledEntry_zero_outside r lower) (scaledEntry_cast r lower) h

theorem endpointInertia_of_cachedReplay (r : WideWindowRow)
    (hu : r.cachedEndpointAccepted false = true) (hl : r.cachedEndpointAccepted true = true) :
    r.EndpointInertia := by
  have hU := endpointSpectral_of_cachedReplay r false hu
  have hL := endpointSpectral_of_cachedReplay r true hl
  exact ⟨hU.1,hL.1,hU.2,hL.2⟩

end PeriodicAcoustic.Class52.WideWindowRow

namespace PeriodicAcoustic.Class52

theorem noFlatOn_Class54_of_cachedReplay
    (h52 : NoFlatOn Class49.tensor.field (Set.Icc 0 (((1490 : ℝ)/100)*Real.pi^2)))
    (h : ∀ i : Fin 5, (class54WindowRow i).cachedEndpointAccepted false = true ∧
      (class54WindowRow i).cachedEndpointAccepted true = true) :
    NoFlatOn Class49.tensor.field (Set.Icc 0 (((1952 : ℝ)/100)*Real.pi^2)) :=
  noFlatOn_Class54_of_endpointInertia h52
    (fun i => (class54WindowRow i).endpointInertia_of_cachedReplay (h i).1 (h i).2)

theorem noFlatOn_Class55_of_cachedReplay
    (h54 : NoFlatOn Class49.tensor.field (Set.Icc 0 (((1952 : ℝ)/100)*Real.pi^2)))
    (hu : (class55WindowRow 1).cachedEndpointAccepted false = true)
    (hl : (class55WindowRow 1).cachedEndpointAccepted true = true) :
    NoFlatOn Class49.tensor.field (Set.Icc 0 (((2070 : ℝ)/100)*Real.pi^2)) :=
  noFlatOn_Class55_of_endpointInertia h54 ((class55WindowRow 1).endpointInertia_of_cachedReplay hu hl)

end PeriodicAcoustic.Class52
