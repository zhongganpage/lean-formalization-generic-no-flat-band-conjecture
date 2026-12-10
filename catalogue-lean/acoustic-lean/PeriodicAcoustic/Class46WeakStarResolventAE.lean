import PeriodicAcoustic.Class42WoundAxialRegularity
import PeriodicAcoustic.Class46WeakStarPairing

/-! Weak-star axial replacement with measurable coefficients and
almost-everywhere axial translation bounds. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class46

open Class42

attribute [local instance] circleHaarMeasureSpace

/-- For fields with common mixed and transverse entries, a uniform
ellipticity floor and an axial Lipschitz bound suffice for uniform
real norm-resolvent convergence under axial weak-star convergence. -/
theorem eventually_fibreResolvent_opNorm_le_of_axialEntryAELipschitz_of_weakStar
    {ι : Type*} (l : Filter ι)
    (A₀ : Field) (hA₀ : BoundedField A₀)
    (hs₀ : ∀ x i r, A₀ x i r = A₀ x r i)
    (A : ι → Field) (hA : ∀ i, BoundedField (A i))
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hell₀ : RealElliptic A₀ a) (hell : ∀ i, RealElliptic (A i) a)
    (hLip₀ : AxialEntryAELipschitz A₀ L) (hLip : ∀ i, AxialEntryAELipschitz (A i) L)
    (d : ι → Cell → ℝ) (hd : ∀ i, BoundedPotential (d i))
    (hReplace : ∀ i x j r, A i x j r = A₀ x j r + (if j = 0 ∧ r = 0 then d i x else 0))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ x ∂(volume : Measure Cell), |d i x| ≤ B)
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x, (d i x : ℂ)*φ x) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ k : Phase,
      ‖fibreResolvent A₀ hA₀ a ha hell₀ k - fibreResolvent (A i) (hA i) a ha (hell i) k‖ ≤ ε := by
  let C := (1+L/min 1 a)/min 1 a
  have hmin : 0 < min 1 a := lt_min zero_lt_one ha
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [eventually_weakStarPairing_le l d hd hB hBound hWeak
    (div_pos hε (sq_pos_of_pos hC))] with i hi
  intro k
  apply fibreResolvent_axialReplacement_opNorm_le A₀ (A i) hA₀ (hA i) hs₀ ha ha hell₀
    (hell i) (d i) (hd i) (hReplace i) k hε.le
  intro f g u v hu hv
  obtain ⟨w,hw,hU,hUg⟩ := axialResolventRegularity_of_axialEntryAELipschitz (hA i) ha
    (hell i) hL (hLip i) k f u hu
  obtain ⟨z,hz,hV,hVg⟩ := axialResolventRegularity_of_axialEntryAELipschitz hA₀ ha hell₀
    hL hLip₀ k g v hv
  rw [← hw,← hz]
  refine (hi k z w (C*‖g‖) (C*‖f‖) hV hVg hU hUg).trans_eq ?_
  field_simp [hC.ne']

end PeriodicAcoustic.Class46
