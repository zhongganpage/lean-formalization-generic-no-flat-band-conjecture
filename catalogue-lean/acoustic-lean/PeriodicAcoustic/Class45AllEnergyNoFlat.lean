import PeriodicAcoustic.Class41LayeredWindingWindow
import PeriodicAcoustic.Class45IndexedLayeredFixedOptical
import PeriodicAcoustic.Class45OpticalRowClearance
import PeriodicAcoustic.Class45SampledLayer
import PeriodicAcoustic.Class45SmallRatioFilter

/-! The all-energy result for the original and sheared two-rate profiles. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2500000 in
/-- The exact compensated two-rate family in sheared coordinates. The
axial error radius is common to all large first windings, all allowed
second windings and every real energy. -/
theorem exists_tiltedCompensated_allEnergy_omission
    (a₀ : UnitAddCircle → ℝ) (ha₀ : ContDiff ℝ ∞ (fun t : ℝ => a₀ (t : UnitAddCircle)))
    (hpos : ∀ t, 0 < a₀ t)
    (a₁ : TransverseCell → ℝ) (ha₁ : ContDiff ℝ ∞ (a₁ ∘ transverseTorusProjection))
    (ha₁pos : ∀ y, 0 < a₁ y)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ (x : Cell) (v : UnitAddCircle),
      (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0)
    (B F : UnitAddCircle → ℝ)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z)
    (c : ℝ) (winding : ℕ → ℤ) (hwinding : ∀ N, |(winding N : ℝ)+c*N| ≤ 1/2)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ j in twoFastScaleFilter,
      ∀ x, a ≤ tiltedCompensatedAxialProfile a₀ a₁ β j.1 j.2 (winding j.1) 0 x) :
    ∃ ε > 0, ∀ᶠ j in twoFastScaleFilter, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (tiltedLayeredField
        (tiltedCompensatedAxialProfile a₀ a₁ β j.1 j.2 (winding j.1) p) B F c) univ := by
  let A (t : ℝ) := a₀ (t : UnitAddCircle)
  have hper : Function.Periodic A 1 := by
    intro t
    simp only [A,AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hLift : hper.lift = a₀ := by
    funext t
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective t
    rfl
  let v (j : ℕ × ℕ) := sampledLastLayer a₁ j.2
  let w (j : ℕ × ℕ) (x : Cell) := β (compensatedFastPoint j.1 j.2 (winding j.1) x)
  have hProfile (j : ℕ × ℕ) (p : Cell → ℝ) :
      tiltedCompensatedAxialProfile a₀ a₁ β j.1 j.2 (winding j.1) p =
        v j*axialProfile A+w j+p := by
    rw [← hLift]
    exact tiltedCompensatedAxialProfile_eq_separated hper a₁ β j.1 j.2 (winding j.1) p
  have hFloor' : ∀ᶠ j in twoFastScaleFilter, ∀ x, a ≤ (v j*axialProfile A+w j) x :=
    hFloor.mono fun j hj => by simpa only [hProfile,add_zero] using hj
  obtain ⟨vmin,hvmin,vmax,hvmax,hvBounds⟩ := exists_sampledLastLayer_bounds a₁ ha₁ ha₁pos
  obtain ⟨D₀,hD₀,hBudget⟩ := exists_compensatedWindingAxialDerivativesBounded hβ 4
  let G := tiltedTransverseMatrix B F c
  let hcB := continuous_of_smooth_circle hBs
  let hcF := continuous_of_smooth_circle hFs
  let hG := tiltedTransverseMatrix_continuous B F c hcB hcF
  let hGsym := layeredTransverseMatrix_symmetric (fun z => B z+c^2*F z) (fun z => c*F z) F
  have hGpos := tiltedTransverseMatrix_positive B F c hBpos hFpos
  obtain ⟨ap₀,hap₀,hOne⟩ := (positiveField_iff_uniform
    (stationaryField_continuous (fun _ => 1) G 0 continuous_const hG)).mp
    (stationaryField_positive (fun _ => 1) G 0 (fun _ => zero_lt_one) hGpos)
  obtain ⟨g,hg,hBa,hFa⟩ := exists_layeredTransverse_common_floor B F hBs hFs hBpos hFpos
  obtain ⟨Bmax,hBmax⟩ := isCompact_univ.bddAbove_image hcB.continuousOn
  obtain ⟨Fmax,hFmax⟩ := isCompact_univ.bddAbove_image hcF.continuousOn
  have hBb (z : UnitAddCircle) : g ≤ B z ∧ B z ≤ Bmax :=
    ⟨hBa z,hBmax (mem_image_of_mem B (mem_univ z))⟩
  have hFb (z : UnitAddCircle) : g ≤ F z ∧ F z ≤ Fmax :=
    ⟨hFa z,hFmax (mem_image_of_mem F (mem_univ z))⟩
  obtain ⟨ε,hε,hOmit⟩ := eventually_noFlatOn_indexedLayered_fixedOptical_of_eventual_floor
    twoFastScaleFilter A ha₀ hper (fun t => hpos (t : UnitAddCircle))
    v (fun j => sampledLastLayer_transverse a₁ j.2)
    (fun j => sampledLastLayer_smooth a₁ ha₁ j.2)
    hvmin hvmax (fun j x => (hvBounds j.2 x).1) (fun j x => (hvBounds j.2 x).2)
    w (fun j => compensatedWinding_smooth hβ j.1 j.2 (winding j.1))
    ha hD₀ hFloor' (fun j => hBudget j.1 j.2 (winding j.1)) G hG hGsym hGpos hap₀ (by
      dsimp only
      intro _ _ cutoff τ _hτ rows L δ hL hδ
      obtain ⟨η,hη,N₀,hClear⟩ := exists_fixedAxialOptical_compensatedRowShell_clearance
        A ha₀ hper (fun t => hpos (t : UnitAddCircle)) β hβ hMean
        B F hBs hFs hg hg hBb hFb c winding hwinding hap₀ hOne cutoff rows
        ((Real.pi : ℂ)+(τ : ℂ)*Complex.I) hL.le hδ
      refine (eventually_twoFastScaleFilter_iff _).2 ⟨η,hη,N₀,?_⟩
      intro N M hN hM E hE
      obtain ⟨_hd,_hU,b,ap,hell,hSmall⟩ :=
        hClear N M E hN hM (add_nonneg hE hL.le)
      exact ⟨b,ap,hell,hSmall⟩)
  refine ⟨ε,hε,hOmit.mono ?_⟩
  intro j hj p hp hpb
  rw [hProfile]
  exact hj p hp hpb

set_option maxHeartbeats 1800000 in
/-- The triangular shear is fixed by the transverse tensor. In the
original coordinates the same small error radius works at every energy,
uniformly over a full range of the two integer scales. -/
theorem exists_originalCompensated_allEnergy_omission
    (D J F : UnitAddCircle → ℝ)
    (hD : ContDiff ℝ ∞ (fun z : ℝ => D (z : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun z : ℝ => J (z : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hGpos : ∀ y (u : TransversePhase), u ≠ 0 →
      0 < ∑ i, ∑ j, layeredTransverseMatrix D J F y i j*(u i*u j))
    (a₀ : UnitAddCircle → ℝ) (ha₀ : ContDiff ℝ ∞ (fun t : ℝ => a₀ (t : UnitAddCircle)))
    (hpos : ∀ t, 0 < a₀ t)
    (a₁ : TransverseCell → ℝ) (ha₁ : ContDiff ℝ ∞ (a₁ ∘ transverseTorusProjection))
    (ha₁pos : ∀ y, 0 < a₁ y)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ (x : Cell) (v : UnitAddCircle),
      (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0)
    (winding : ℕ → ℤ) (hwinding : ∀ N,
      |(winding N : ℝ)+layeredMeanSlope J F*N| ≤ 1/2)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ j in twoFastScaleFilter,
      ∀ x, a ≤ tiltedCompensatedAxialProfile a₀ a₁ β j.1 j.2 (winding j.1) 0 x) :
    ∃ η : Fin 2 → TransverseCell → ℝ,
      (∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) ∧
      (∀ x, displacementMap (transverseProductDisplacement η) x 0 = x 0 ∧
        displacementMap (transverseProductDisplacement η) x 2 = x 2) ∧
      ∃ ε > 0, ∃ ρ > 0, ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → (M : ℝ) ≤ ρ*N →
        ∀ q : Cell → ℝ, SmoothPeriodicScalar (fun x => (q x : ℂ)) →
          AxialDerivativesBounded 4 ε q →
          NoFlatOn (stationaryField (originalCompensatedAxialProfile η a₀ a₁ β N M (winding N) q)
            (layeredTransverseMatrix D J F) 0) univ := by
  obtain ⟨hFpos,hBpos⟩ := (layeredTransverseMatrix_positive_iff D J F).mp hGpos
  have hBs : ContDiff ℝ ∞ (fun z : ℝ =>
      layeredPerpendicularConductivity D J F (z : UnitAddCircle)) :=
    hD.sub ((hJ.pow 2).div hF (fun z => (hFpos (z : UnitAddCircle)).ne'))
  obtain ⟨η,ζ,hη,hζ,hl,_hr,hfix,hEq⟩ :=
    exists_preliminaryTilt_compensated_noFlatOn_iff D J F hJ hF hFpos
  obtain ⟨ε,hε,hOmit⟩ := exists_tiltedCompensated_allEnergy_omission a₀ ha₀ hpos a₁ ha₁ ha₁pos
    β hβ hMean (layeredPerpendicularConductivity D J F) F hBs hF hBpos hFpos
    (layeredMeanSlope J F) winding hwinding ha hFloor
  obtain ⟨ρ,hρ,N₀,hRange⟩ := (eventually_twoFastScaleFilter_iff _).mp hOmit
  refine ⟨η,hη,hfix,ε,hε,ρ,hρ,N₀,?_⟩
  intro N M hN hM q hq hqBound
  obtain ⟨hp,hpBound⟩ := transverseTransportedAxialProfile_preserves_error η ζ hζ hl q hq
  exact (hEq a₀ a₁ β N M (winding N) q univ).2
    (hRange N M hN hM _ hp ((hpBound 4 ε).2 hqBound))

end PeriodicAcoustic.Class45
