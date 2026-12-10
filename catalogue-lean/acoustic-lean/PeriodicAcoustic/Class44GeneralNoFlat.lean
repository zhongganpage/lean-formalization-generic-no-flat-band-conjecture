import PeriodicAcoustic.Class44GeneralProfileLevels

/-! Class 44 for arbitrary axial coefficient families satisfying the
source mixed derivative and optical Fourier hypotheses. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class37 Class39 Class41 Class43

/-- In the original product transverse geometry, the full mixed
derivative budget and fixed first optical mode decay give eventual
all-energy omission. One axial perturbation radius works for every
sufficiently late coefficient and every energy. -/
theorem eventually_class44_noFlatOn_univ
    {ι : Type*} (l : Filter ι) (d B F a₁ : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun x : ℝ => a₁ (x : UnitAddCircle)))
    (hdpos : ∀ x, 0 < d x) (hBpos : ∀ x, 0 < B x) (hFpos : ∀ x, 0 < F x)
    (ha₁pos : ∀ x, 0 < a₁ x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (ρ : ι → Cell → ℝ) (hρ : ∀ i, SmoothPeriodicScalar (fun x => (ρ i x : ℂ)))
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hFloor : ∀ i x, a ≤ ((fun y : Cell => a₁ (y 2))*axialProfile a₀+ρ i) x)
    (hMixed : ∀ i (ℓ : ℕ), ℓ ≤ 4 → ∀ k : ℕ, k ≤ 3 →
      ∀ x, |firstOpticalMixedDerivative (ρ i) ℓ k x| ≤ M)
    (hVan :
      let C := firstTransverseOpticalChart d hd hdpos
      ∀ (ℓ : Fin 2) (k : Fin 3) (h : ℤ), TendstoUniformly
        (fun i p => firstOpticalMixedMode C (ρ i) ℓ.val k.val h p) 0 l) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField ((fun y : Cell => a₁ (y 2))*axialProfile a₀+ρ i+p)
        (productTransverseMatrix d B F) 0) univ := by
  let v (x : Cell) := a₁ (x 2)
  have hv : SmoothPeriodicScalar (fun x => (v x : ℂ)) := layeredOpticalLastScalar_smooth a₁ ha₁
  have ha₀s : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hRef : SmoothPeriodicScalar (fun x => ((v*axialProfile a₀) x : ℂ)) := by
    change ContDiff ℝ ∞ (fun y : Phase => ((v*axialProfile a₀) (torusProjection y) : ℂ))
    simpa only [Pi.mul_apply,Complex.ofReal_mul,Function.comp_apply] using hv.mul ha₀s
  obtain ⟨A,hA,hRefBudget⟩ := exists_axialDerivativesBounded_of_smooth hRef 4
  have hFast (i : ι) : AxialDerivativesBounded 4 M (ρ i) :=
    fun ℓ hℓ x => hMixed i ℓ hℓ 0 (by decide) x
  have hBudget (i : ι) : AxialDerivativesBounded 4 (A+M) (v*axialProfile a₀+ρ i) :=
    hRefBudget.add (hFast i) hRef (hρ i)
  let C := firstTransverseOpticalChart d hd hdpos
  have hLevels := exists_doubleOpticalProfileVerticalLevels
    l C a₀ ha₀ hper hpos ρ hρ
    (fun i ℓ k x => hMixed i ℓ.val (by omega) k.val (by omega) x) hVan
  obtain ⟨ap₀,hap₀,hClear⟩ := exists_productTransverseOpticalShellClearance_of_verticalLevels
    l d B F hd hBs hFs hdpos hBpos hFpos a₀ ha₀ hper hpos ρ hLevels
  exact eventually_noFlatOn_productTransverse_of_shell_clearance l d B F a₁ hd hBs hFs ha₁
    hdpos hBpos hFpos ha₁pos a₀ ha₀ hper hpos ρ hρ ha (add_nonneg hA hM) hM
    hFloor hBudget hFast hap₀ hClear

end PeriodicAcoustic.Class44
