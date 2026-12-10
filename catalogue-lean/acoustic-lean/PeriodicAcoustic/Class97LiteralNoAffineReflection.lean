import PeriodicAcoustic.Class97HullTorusLift
import PeriodicAcoustic.Class97AffineFourierCovariance
import PeriodicAcoustic.Class97GraphLiteralExpansion

/-! The actual Fourier support of the literal graph tensor determines the
corner permutation for a hypothetical affine reflection. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Class97

/-- Every affine lattice reflection with a fixed point is incompatible
with the literal tensor at sufficiently small nonzero graph amplitude. -/
theorem graphLiteralField_noAffineReflection :
    ∃ δ > (0 : ℝ), ∀ r, r ≠ 0 → |r| < δ →
      ∀ (S T : HullMatrix) (b : Fin 3 → ℝ),
        S * T = 1 → T.det = -1 → T ≠ -1 →
        (∃ x, class97HullCell (class97HullSpatialLift T b x) = class97HullCell x) →
        ¬ ∀ x, fieldMatrix (graphLiteralField r) (class97HullCell (class97HullSpatialLift T b x)) =
          class97HullSpatialLinear T * fieldMatrix (graphLiteralField r) (class97HullCell x) *
            (class97HullSpatialLinear T)ᵀ := by
  obtain ⟨δ, hδ, hNoRef⟩ := graphLiteralField_noAffineReflection_from_corners
  refine ⟨min δ 1, lt_min hδ (by norm_num), fun r hr0 hr S T b hInv hDet hNot hFix hCov => ?_⟩
  have hrSmall : |r| < 1 := hr.trans_le (min_le_right _ _)
  have hFinite := graphLiteralField_finiteComplexFourier r hr0 hrSmall
  let e := class97RealLabelEquiv S T hInv
  have hSup : e '' graphLiteralRealSupport r = graphLiteralRealSupport r :=
    class97_affineTensor_support_image (fieldMatrix (graphLiteralField r)) hFinite S T hInv b hCov
  apply hNoRef r (hr.trans_le (min_le_left _ _)) S T b hInv _ hDet hNot hFix hCov
  intro n hn
  have hn' : graphLiteralHullCorner n :=
    (graphLiteralHullCorner_iff_mem_list n).2 hn
  have hm := graphLiteralHull_map_corner r hr0 hrSmall e hSup n (T *ᵥ n)
    (class97RealLabelEquiv_at_integer S T hInv n) hn'
  exact (graphLiteralHullCorner_iff_mem_list (T *ᵥ n)).1 hm

end PeriodicAcoustic.Class97
