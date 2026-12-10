import PeriodicAcoustic.Class43PlanarOmission
import PeriodicAcoustic.Class35ShortCellOmission
import PeriodicAcoustic.Class69WeightedReferenceConverse

/-! Planar omission completes the closed-slope single-harmonic argument. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class35

open Class43 Class37

/-- The original closed-slope acoustic tensor of any positive harmonic
order omits every energy, given the cited planar acoustic theorem. -/
theorem closedSlopeAxialHarmonic_noFlat_from_planar
    (planar : PlanarAcousticOmission) (m : ℕ) (hm : 0 < m)
    (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : SmoothPlanarTensor G)
    (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : TransversePhase) {ψ : Cell → ℝ}
    (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    NoFlatOn (closedSlopeField (axialHarmonicProfile m a β) G c ψ) univ :=
  closedSlopeAxialHarmonic_noFlatOn_of_transverse_omission m hm a ha β hβ hcontrast G
    hG.continuous hSym hPos c hp hψ univ (fun E _ => planar G hG hSym hPos E)

/-- All short-cell characters omit simultaneously on a physical linked
line, with the transverse phase in any prescribed nonempty open region. -/
theorem closedSlopeAxialHarmonic_linked_omission_from_planar
    (planar : PlanarAcousticOmission) (m : ℕ) (hm : 0 < m)
    (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : SmoothPlanarTensor G)
    (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : TransversePhase) {ψ : Cell → ℝ}
    (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (E : ℝ) (U : Set TransversePhase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ b ∈ U, ∃ s : ℝ,
      ¬ Present (closedSlopeField (axialHarmonicProfile m a β) G c ψ)
        (linkedPhase b c s) E := by
  have hcψ := torusProjection_quotient.continuous_iff.mpr hψ.continuous
  obtain ⟨b, hb, s, hs⟩ := exists_shortCell_common_linked_omission m hm a ha
    (transportedHarmonicCoefficient m ψ β) (transportedHarmonicCoefficient_continuous m hcψ hβ)
    (fun y => by simpa only [transportedHarmonicCoefficient_norm] using hcontrast y)
    G hG.continuous hSym hPos c E (planar G hG hSym hPos E) U hU hne
  refine ⟨b, hb, s, fun h => hs ?_⟩
  have hphysical := (closedSlopeField_present_iff _ G c hp hψ _ E).mp h
  rwa [transportedAxialProfile_axialHarmonicProfile hp] at hphysical

/-- The planar omission theorem also applies at fixed energy with a smooth
stationary scalar term. The scalar term here is the single potential after
absorbing the stationary density. -/
def PlanarAcousticPotentialOmission : Prop :=
  ∀ (G : TransverseCell → Fin 2 → Fin 2 → ℝ), SmoothPlanarTensor G →
    (∀ y i j, G y i j = G y j i) →
    (∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) →
    ∀ (W : C(TransverseCell, ℝ)), ContDiff ℝ ∞ (W ∘ planarProjection) →
      ∃ b : TransversePhase, ¬ ∃ u : TransverseFormVector b, u.val ≠ 0 ∧
        ∀ v : TransverseFormVector b, transverseWeakForm G v u +
          inner ℂ v.val (transversePotential W W.continuous u.val) = 0

/-- A real stationary potential and mass enter the zero-mode choice
through exactly V−Eρ in the planar pencil. -/
theorem exists_weighted_transverse_zeroBlock_omission
    (planar : PlanarAcousticPotentialOmission)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : SmoothPlanarTensor G)
    (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (V ρ : C(TransverseCell, ℝ))
    (hV : ContDiff ℝ ∞ (V ∘ planarProjection)) (hρ : ContDiff ℝ ∞ (ρ ∘ planarProjection))
    (E : ℝ) : ∃ b : TransversePhase, ¬ ∃ u : TransverseFormVector b, u.val ≠ 0 ∧
      ∀ v : TransverseFormVector b, transverseWeakForm G v u +
        inner ℂ v.val (transversePotential V V.continuous u.val) =
        (E : ℂ) * inner ℂ v.val (transversePotential ρ ρ.continuous u.val) := by
  let W : C(TransverseCell, ℝ) := ⟨fun x => V x + (-E)*ρ x,
    V.continuous.add (continuous_const.mul ρ.continuous)⟩
  have hW : ContDiff ℝ ∞ (W ∘ planarProjection) := hV.add (contDiff_const.mul hρ)
  obtain ⟨b, hb⟩ := planar G hG hSym hPos W hW
  refine ⟨b, ?_⟩
  rintro ⟨u, hu, hweak⟩
  refine hb ⟨u, hu, fun v => ?_⟩
  have h := Class69.transversePotential_shift_mass ρ V (-E) u.val
  change transversePotential W W.continuous u.val = _ at h
  rw [h, inner_add_right, inner_smul_right, Complex.ofReal_neg, neg_mul, ← add_assoc, hweak, add_neg_cancel]

end PeriodicAcoustic.Class35
