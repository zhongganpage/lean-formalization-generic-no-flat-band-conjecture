import PeriodicAcoustic.Class66SignedAbsorption
import PeriodicAcoustic.Class66UniformCentralResidual

/-! Uniform injectivity of the actual weak high-energy matched pencil
under the signed reference tests and quantified coefficient bounds. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class43 Class60
attribute [local instance] circleHaarMeasureSpace

/-- The tolerance, shear size and high-energy cutoff depend on the fixed
reference and common coefficient caps. The nearby actual graph pencils
may have arbitrary transverse phase. -/
theorem exists_uniform_matchedStationaryGraphPencil_injective
    (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ c c₀ δ M₀ M₁ W₀ : ℝ) (hθ₀ : 0 < θ₀) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hMat : ∀ x, c ≤ A.field x 0 0)
    (hFloor : ∀ n : ℤ, c₀ ≤ |axialMomentum a n|)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (f : Index → ℂ), δ*(∑ n ∈ F, ‖f n‖^2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ F f)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (f : Index → ℂ), δ*(∑ n ∈ F, ‖f n‖^2) ≤
        stationarySignedFiniteForm A a θ₀ F f) :
    ∃ ε > 0, ∃ γ₀ > 0, ∃ e₀ > 0,
      ∀ (α : Cell → ℝ) (hα : Continuous α)
        (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
        (hDiff : Continuous (fun x => α x-A.field x 0 0))
        (hA : BoundedField (stationaryField α (fun _ => C) 0))
        (_h0 : BoundedField (stationaryField 0 (fun _ => C) 0))
        (W : CellL2 →L[ℂ] CellL2),
      ‖axialProfileMultiplier α hα‖ ≤ M₀ →
      ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)‖ ≤ M₁ →
      ‖W‖ ≤ W₀ → ‖W‖/(θ₀*c₀) ≤ Class56.physicalScale*ε →
      ∀ γ ∈ Icc 0 γ₀, ∀ e ≥ e₀, ∀ β : Fin 2 → ℝ,
        let θ := matchedHeight θ₀ γ e
        (∀ u : formGraph 0, |matchedPhysicalSignedAxialForm a θ₀ θ
          (axialProfileMultiplier (fun x => α x-A.field x 0 0) hDiff) u| ≤
          ε*matchedAxialMomentumMass a u) →
        Function.Injective (matchedStationaryGraphPencil α hα (fun _ => C)
          (fun j => 2*Real.pi*β j) 0 hA (Class56.physicalScale*e) a θ₀ θ W) := by
  obtain ⟨N,hN,hB⟩ :=
    exists_uniform_matchedReference_graph_lower A C hC hpos a θ₀ c δ hθ₀ hc hδ hMat hline hzero
  let B := centralResidualUniformCap (2*N) a θ₀ M₀ M₁ W₀
  obtain ⟨L,hL,γ₀,hγ₀,e₀,he₀,hRef⟩ := hB B
  let K := 2*(N : ℝ)+|a|
  have hK : 0 < K := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp only [K]
    positivity
  let ε := min (c/4) (δ/(8*K))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hExterior : ε+ε ≤ c := by
    linarith only [min_le_left (c/4) (δ/(8*K)), hc]
  have hCenter : (ε+ε)*K < δ/2 := by
    have h := (le_div_iff₀ (show 0 < 8*K by positivity)).mp
      (show ε ≤ δ/(8*K) from min_le_right _ _)
    nlinarith only [h,hδ]
  refine ⟨ε,hε,γ₀,hγ₀,e₀,he₀,?_⟩
  intro α hα hs hDiff hA h0 W hM₀ hM₁ hW₀ hW γ hγ e he β
  dsimp only
  intro hError
  let θ := matchedHeight θ₀ γ e
  have hθ : θ₀ ≤ θ := matchedHeight_ge hθ₀.le hγ.1 (he₀.le.trans he)
  apply matchedStationaryGraphPencil_injective_of_signed_bounds A α hα hDiff C hC
    (fun j => 2*Real.pi*β j) hA h0 (Class56.physicalScale*e) a θ₀ θ N c c₀ δ ε ε
    hθ₀ hθ (by exact_mod_cast hN) hc₀ hFloor hε.le hε.le hExterior hCenter W hW hError
  intro u hu
  apply hRef γ hγ e he β u
  exact matchedStationaryGraphPencil_uniform_central_offShell_mass_le (2*N) α hα hs C hC
    a θ₀ θ W M₀ M₁ W₀ hM₀ hM₁ hW₀ (hθ₀.le.trans hθ) β e L (zero_lt_one.trans_le hL)
    hA h0 u hu

end PeriodicAcoustic.Class66
