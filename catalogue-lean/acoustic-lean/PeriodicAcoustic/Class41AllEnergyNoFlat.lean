import PeriodicAcoustic.Class41LayeredWindingWindow
import PeriodicAcoustic.Class41LayeredWindingGoodPhase

/-! All-energy omission for a fast axial entry with arbitrary smooth
transverse envelopes in a fixed diagonal layered metric. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A common positive radius in the first four axial derivatives of the
extra smooth perturbation works for all sufficiently large winding
degrees and all energies. The omitted real phase may depend on energy. -/
theorem exists_class41_noFlatOn_univ
    (a₀ a₁ B F : UnitAddCircle → ℝ)
    (ha₀ : ContDiff ℝ ∞ (fun z : ℝ => a₀ (z : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hPos₀ : ∀ z, 0 < a₀ z) (hPos₁ : ∀ z, 0 < a₁ z)
    (hPosB : ∀ z, 0 < B z) (hPosF : ∀ z, 0 < F z)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {amin : ℝ} (ha : 0 < amin)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      amin ≤ a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (layeredWindingField a₀ a₁ B F β N p) univ := by
  obtain ⟨a,ha₀',hBa,hFa⟩ := exists_layeredTransverse_common_floor B F hBs hFs hPosB hPosF
  let hB := continuous_of_smooth_circle hBs
  let hF := continuous_of_smooth_circle hFs
  let hG := layeredTransverseMatrix_continuous B 0 F hB continuous_const hF
  let hGsym := layeredTransverseMatrix_symmetric B 0 F
  have hG₀ := layeredTransverseMatrix_zeroCross_nonnegative_of_floor B F ha₀' hBa hFa
  obtain ⟨Bmax,hBmax⟩ := isCompact_univ.bddAbove_image hB.continuousOn
  obtain ⟨Fmax,hFmax⟩ := isCompact_univ.bddAbove_image hF.continuousOn
  have hBhi (z : UnitAddCircle) : B z ≤ Bmax := hBmax (mem_image_of_mem B (mem_univ z))
  have hFhi (z : UnitAddCircle) : F z ≤ Fmax := hFmax (mem_image_of_mem F (mem_univ z))
  obtain ⟨ε,hε,hEventual⟩ := eventually_noFlatOn_circle_layered_winding_of_dangerous_clearance
    a₀ a₁ B F ha₀ ha₁ hBs hFs hPos₀ hPos₁ β hβ hMean ha hFloor ha₀' hBa hFa
    (fun _ => Ici 0) (fun _ => Subset.rfl)
    (fun L hL R hR D hD =>
      eventually_layeredWindingGoodPhase B F hB hF hBs hFs
        ha₀' hBa hFa hBhi hFhi hL hD.le hG hGsym hG₀ R hR)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hEventual
  refine ⟨ε,hε,N₀,fun N hN p hp hBudget E _ => ?_⟩
  have hEnergy : E ∈ Ici (0:ℝ) ∪ Iio 0 :=
    (le_or_gt 0 E).elim Or.inl Or.inr
  exact hN₀ N hN p hp hBudget E hEnergy

/-- The unperturbed family has no flat energy for every sufficiently
large winding degree. -/
theorem eventually_class41_noFlatOn_univ
    (a₀ a₁ B F : UnitAddCircle → ℝ)
    (ha₀ : ContDiff ℝ ∞ (fun z : ℝ => a₀ (z : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hPos₀ : ∀ z, 0 < a₀ z) (hPos₁ : ∀ z, 0 < a₁ z)
    (hPosB : ∀ z, 0 < B z) (hPosF : ∀ z, 0 < F z)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {amin : ℝ} (ha : 0 < amin)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      amin ≤ a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, NoFlatOn (layeredWindingField a₀ a₁ B F β N 0) univ := by
  obtain ⟨ε,hε,N₀,hN₀⟩ := exists_class41_noFlatOn_univ a₀ a₁ B F ha₀ ha₁ hBs hFs
    hPos₀ hPos₁ hPosB hPosF β hβ hMean ha hFloor
  have hz (n : ℕ) : (realCoordinateDeriv 0)^[n] (0 : Cell → ℝ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      exact deriv_const _ _
  refine ⟨N₀,fun N hN => hN₀ N hN 0 ?_ (fun n _ x => ?_)⟩
  · change ContDiff ℝ ∞ (fun x : Phase => ((0 : Cell → ℝ) (torusProjection x) : ℂ))
    simpa only [Pi.zero_apply,Complex.ofReal_zero] using
      (contDiff_const (c := (0:ℂ)) : ContDiff ℝ ∞ (fun _ : Phase => (0:ℂ)))
  · rw [hz n,Pi.zero_apply,abs_zero]
    exact hε.le

end PeriodicAcoustic.Class41
