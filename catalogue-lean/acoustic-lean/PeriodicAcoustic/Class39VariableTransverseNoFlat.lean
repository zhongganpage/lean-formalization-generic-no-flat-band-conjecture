import PeriodicAcoustic.Class39TransverseCoordinatePotential
import PeriodicAcoustic.Class39OpticalFixedPotentialNoFlat
import PeriodicAcoustic.Class39ConstantTransverseSmallError

/-! Class 39 for a variable transverse conductivity with an exact smooth
reduction to a constant transverse principal matrix. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A purely transverse change of coordinates commutes exactly with
the ordinary axial derivative. -/
theorem realCoordinateDeriv_zero_transverseTransportedAxialProfile
    (ζ : Fin 2 → TransverseCell → ℝ) (α : Cell → ℝ) :
    realCoordinateDeriv 0 (transverseTransportedAxialProfile ζ α) =
      transverseTransportedAxialProfile ζ (realCoordinateDeriv 0 α) := by
  funext x
  unfold realCoordinateDeriv transverseTransportedAxialProfile
  congr 1
  funext t
  change α (displacementMap (transverseProductDisplacement ζ) (x+coordinateShift 0 t)) = _
  rw [transverseProductDisplacement_axial_translate]

/-- All axial derivative caps are preserved by a transverse chart. -/
theorem AxialDerivativesBounded.transverseTransportedAxialProfile
    {N : ℕ} {B : ℝ} {α : Cell → ℝ} (h : AxialDerivativesBounded N B α)
    (ζ : Fin 2 → TransverseCell → ℝ) :
    AxialDerivativesBounded N B (Class39.transverseTransportedAxialProfile ζ α) := by
  have he (n : ℕ) : (realCoordinateDeriv 0)^[n] (Class39.transverseTransportedAxialProfile ζ α) =
      Class39.transverseTransportedAxialProfile ζ ((realCoordinateDeriv 0)^[n] α) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
          realCoordinateDeriv_zero_transverseTransportedAxialProfile]
  intro n hn x
  rw [he]
  exact h n hn (displacementMap (transverseProductDisplacement ζ) x)

set_option maxHeartbeats 1200000 in
/-- The convergence condition is imposed in the transverse chart. Its
half-density induces a fixed bounded potential independent of the axial
coordinate, so the same all-energy criterion applies. -/
theorem eventually_noFlatOn_univ_of_transverse_product_chart_C1
    {ι : Type*} (l : Filter ι)
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i)) :
    let β (i : ι) := transverseTransportedAxialProfile ζ (α i)-axialProfile a₀
    (∀ q : TransverseIndex,
      TendstoUniformly (fun i (t : ℝ) => opticalTransverseSliceCoeff (β i) (t : UnitAddCircle) q) 0 l ∧
      TendstoUniformly (fun i (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (β i) (t : UnitAddCircle) q) s) 0 l) →
    ∀ᶠ i in l, NoFlatOn (stationaryField (α i) G 0) univ := by
  dsimp only
  intro hC1
  let α' (i : ι) := transverseTransportedAxialProfile ζ (α i)
  have hα' (i : ι) : SmoothPeriodicScalar (fun x => (α' i x : ℂ)) :=
    transverseTransportedAxialProfile_smooth ζ hζ (hα i)
  obtain ⟨V,hV,hVtrans,_,hEquiv⟩ :=
    exists_transverseProductDisplacement_present_iff_fixedPotential η ζ hη hζ hl hr G C hCsym hG
  have homit := eventually_exists_realOmission_with_transversePotential_of_fixedAxialOptical_C1
    l C hCsym hc₀ hC a₀ ha₀ hper hpos α' hα' ha hB
    (fun i x => hFloor i (displacementMap (transverseProductDisplacement ζ) x))
    (fun i => (hBudget i).transverseTransportedAxialProfile ζ) V hV hVtrans hC1
  filter_upwards [homit] with i hi
  intro E _
  obtain ⟨k,hk⟩ := hi E
  exact ⟨k,fun h => hk ((hEquiv (α i) (Complex.continuous_re.comp (hα i).continuous) k E).mp h)⟩


set_option maxHeartbeats 1300000 in
/-- The same small axial derivative error is allowed in the original
coordinates of a variable transverse tensor. The transverse chart
preserves the error budget exactly. -/
theorem exists_smallError_radius_noFlatOn_univ_of_transverse_product_chart_C1
    {ι : Type*} (l : Filter ι)
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i)) :
    let β (i : ι) := transverseTransportedAxialProfile ζ (α i)-axialProfile a₀
    (∀ q : TransverseIndex,
      TendstoUniformly (fun i (t : ℝ) => opticalTransverseSliceCoeff (β i) (t : UnitAddCircle) q) 0 l ∧
      TendstoUniformly (fun i (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (β i) (t : UnitAddCircle) q) s) 0 l) →
    ∃ ε > 0, ∀ p : ι → Cell → ℝ,
      (∀ i, SmoothPeriodicScalar (fun x => (p i x : ℂ))) →
      (∀ i, AxialDerivativesBounded 4 ε (p i)) →
      ∀ᶠ i in l, NoFlatOn (stationaryField (α i+p i) G 0) univ := by
  dsimp only
  intro hC1
  let α' (i : ι) := transverseTransportedAxialProfile ζ (α i)
  have hα' (i : ι) : SmoothPeriodicScalar (fun x => (α' i x : ℂ)) :=
    transverseTransportedAxialProfile_smooth ζ hζ (hα i)
  obtain ⟨V,hV,hVtrans,_,hEquiv⟩ :=
    exists_transverseProductDisplacement_present_iff_fixedPotential η ζ hη hζ hl hr G C hCsym hG
  obtain ⟨ε,hε,homit⟩ := exists_smallError_radius_with_transversePotential_of_transverse_modes_C1
    l C hCsym hc₀ hC a₀ ha₀ hper hpos α' hα' ha hB
    (fun i x => hFloor i (displacementMap (transverseProductDisplacement ζ) x))
    (fun i => (hBudget i).transverseTransportedAxialProfile ζ) V hV hVtrans hC1
  refine ⟨ε,hε,fun p hp hb => ?_⟩
  let p' (i : ι) := transverseTransportedAxialProfile ζ (p i)
  have hReal := homit p' (fun i => transverseTransportedAxialProfile_smooth ζ hζ (hp i))
    (fun i => (hb i).transverseTransportedAxialProfile ζ)
  filter_upwards [hReal] with i hi
  intro E _
  obtain ⟨k,hk⟩ := hi E
  have hc : Continuous (α i+p i) :=
    (Complex.continuous_re.comp (hα i).continuous).add (Complex.continuous_re.comp (hp i).continuous)
  exact ⟨k,fun h => hk ((hEquiv (α i+p i) hc k E).mp h)⟩

end PeriodicAcoustic.Class39
