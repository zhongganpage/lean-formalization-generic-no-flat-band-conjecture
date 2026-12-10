import PeriodicAcoustic.Class42WoundRatePrimitive
import PeriodicAcoustic.Class42WoundAxialRegularity

/-! The quantitative wound pairing and axial weak regularity give the
inverse-degree physical norm-resolvent rate. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class42

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance (priority := 2000) rateResolventCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  circleHaarMeasureSpace

/-- The exact inverse-degree physical resolvent rate is uniform in the
real phase when the conductivity floor and axial Lipschitz bounds are
uniform. The fields share the mixed and transverse entries, and their
axial entries differ by the zero-fast-mean winding. -/
theorem exists_wound_fibreResolvent_rate_of_axialEntryLipschitz
    (A₀ : Field) (hA₀ : BoundedField A₀)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (A : ℕ → Field) (hA : ∀ N, BoundedField (A N))
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hell₀ : RealElliptic A₀ a) (hell : ∀ N, RealElliptic (A N) a)
    (hLip₀ : AxialEntryLipschitz A₀ L) (hLip : ∀ N, AxialEntryLipschitz (A N) L)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, BoundedPotential (d N))
    (hWind : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x)))
    (hReplace : ∀ N x i j, A N x i j = A₀ x i j +
      (if i = 0 ∧ j = 0 then d N x else 0)) :
    ∃ C ≥ 0, ∀ (N : ℕ), 0 < N → ∀ k : Phase,
      ‖fibreResolvent A₀ hA₀ a ha hell₀ k - fibreResolvent (A N) (hA N) a ha (hell N) k‖ ≤
        C/(N : ℝ) := by
  obtain ⟨M,hM,hPair⟩ := exists_woundPairing_rate_of_fastMean β hβ hMean d hd hWind
  let B := (1+L/min 1 a)/min 1 a
  have hReg₀ := axialResolventRegularity_of_axialEntryLipschitz hA₀ ha hell₀ hL hLip₀
  refine ⟨M*B^2,mul_nonneg hM (sq_nonneg B),fun N hN k => ?_⟩
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  apply fibreResolvent_axialReplacement_opNorm_le A₀ (A N) hA₀ (hA N) hs₀ ha ha hell₀
    (hell N) (d N) (hd N) (hReplace N) k (div_nonneg (mul_nonneg hM (sq_nonneg B)) hNR.le)
  intro f g u v hu hv
  obtain ⟨w,hw,hU,hUg⟩ := axialResolventRegularity_of_axialEntryLipschitz (hA N) ha
    (hell N) hL (hLip N) k f u hu
  obtain ⟨z,hz,hV,hVg⟩ := hReg₀ k g v hv
  rw [← hw,← hz]
  exact (hPair N hN k z w (B*‖g‖) (B*‖f‖) hV hVg hU hUg).trans_eq (by ring)

end PeriodicAcoustic.Class42
