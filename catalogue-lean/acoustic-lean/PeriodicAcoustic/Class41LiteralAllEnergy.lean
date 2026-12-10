import PeriodicAcoustic.Class41LiteralNoFlat
import PeriodicAcoustic.Class41AllEnergyNoFlat

/-! All-energy omission for the literal Class 41 examples, including
the positive slow fundamentals that remove smaller transverse periods. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

/-- The literal layered example and all its positive slow cosines in a
fixed interval are free of flat energies once the winding is sufficiently
large. The perturbed examples retain ellipticity and have no nonzero pure
transverse periods. -/
theorem exists_layeredExample_noFlatOn_univ :
    ∃ ε > (0 : ℝ), ε ≤ (7/6 : ℝ) ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      NoFlatOn (layeredExampleField N) univ ∧
      ∀ a ∈ Ioc 0 ε, NoFlatOn (layeredExampleSlowField N a) univ ∧
        RealElliptic (layeredExampleSlowField N a) 1 ∧
        ∀ v : Cell, v 0 = 0 →
          (∀ x, layeredExampleSlowField N a (x + v) = layeredExampleSlowField N a x) →
          v = 0 := by
  obtain ⟨r, hr, Nbase, hBase⟩ := exists_class41_noFlatOn_univ
    layeredExampleReferenceAxialCircle layeredExampleReferenceLayer layeredExampleConductivityX (fun _ => 1)
    layeredExampleReferenceAxialCircle_smooth layeredExampleReferenceLayer_smooth
    layeredExampleConductivityX_smooth contDiff_const
    layeredExampleReferenceAxialCircle_pos layeredExampleReferenceLayer_pos
    layeredExampleConductivityX_pos (fun _ => zero_lt_one)
    layeredExampleFastProfile layeredExampleFastProfile_smooth layeredExampleFastProfile_fastMean
    (by norm_num : (0 : ℝ) < 13/6) (Eventually.of_forall layeredExampleAxialProfile_winding_floor)
  obtain ⟨ε, hε, hSmall, hOmit⟩ := eventually_layeredExample_noFlatOn_of_windingRadius
    (fun _ => univ) ⟨r, hr, eventually_atTop.mpr ⟨Nbase, hBase⟩⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hOmit
  exact ⟨ε, hε, hSmall, N₀, hN₀⟩

end PeriodicAcoustic.Class41
