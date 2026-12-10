import PeriodicAcoustic.Class41LayeredFixedOptical
import Mathlib.Order.Filter.Prod

/-! The shell tolerance fixes the quadratic window for Class 43. A
product filter on the window coefficient and winding degree lets the
fixed-optical criterion choose its shell before a positive coefficient
is extracted. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class43

open Class35 Class37 Class38 Class39 Class41

private theorem eventually_on_small_quadratic_windows {P : ℕ → ℝ → Prop}
    (h : ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ E ∈ Icc 0 (η*(N:ℝ)^2), P N E) :
    ∀ᶠ j : ℝ × ℕ in (𝓝[>] (0:ℝ)) ×ˢ atTop,
      ∀ E ∈ Icc 0 (j.1*(j.2:ℝ)^2), P j.2 E := by
  obtain ⟨η,hη,hN⟩ := h
  have hθ : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ ∈ Ioo 0 η := Ioo_mem_nhdsGT hη
  filter_upwards [hθ.prod_mk hN] with j hj
  intro E hE
  exact hj.2 E ⟨hE.1,hE.2.trans (mul_le_mul_of_nonneg_right hj.1.2.le (sq_nonneg _))⟩

private theorem exists_positive_window_of_eventually_prod {P : ℝ → ℕ → Prop}
    (h : ∀ᶠ j : ℝ × ℕ in (𝓝[>] (0:ℝ)) ×ˢ atTop, P j.1 j.2) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, P η N := by
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  exact (hpos.and h.curry).exists.imp fun _ hη => hη

/-- Given shell clearance on some positive quadratic window for each
finite-shell tolerance, the signed reference comparison gives one fixed
positive quadratic window of omission in original coordinates. A single
axial perturbation radius applies throughout that window. -/
theorem exists_quadraticWindow_noFlatOn_fixedOptical_of_shell_clearance
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) (v : Cell → ℝ) (hvt : TransverseFunction v)
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ)))
    {vmin : ℝ} (hvmin : 0 < vmin) (hvFloor : ∀ x, vmin ≤ v x)
    (β : ℕ → Cell → ℝ) (hβ : ∀ N, SmoothPeriodicScalar (fun x => (β N x : ℂ)))
    {a C D₀ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hD₀ : 0 ≤ D₀)
    (hFloor : ∀ N x, a ≤ (v*axialProfile a₀+β N) x)
    (hBudget : ∀ N, AxialDerivativesBounded 4 C (v*axialProfile a₀+β N))
    (hFastBudget : ∀ N, AxialDerivativesBounded 4 D₀ (β N))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (hClear :
      let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
      let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
      let d (N : ℕ) := axialOpticalTransportedProfile Ch.ψ J (β N)
      let U (N : ℕ) := axialDensityCorrection (d N) (axialOpticalHalfDensity Ch.ψ J)
      ∀ (cd : ∀ N, Continuous (d N)) (cU : ∀ N, Continuous (U N))
        (cutoff : ℕ) {τ : ℝ}, 0 < τ →
        ∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
        ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ E ∈ Icc 0 (η*(N:ℝ)^2),
          ∃ (b : TransversePhase) (ap : ℝ)
          (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
          let χ := finitePaddedShellProjection rows
            (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
          let K := class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
            (axialProfileMultiplier (d N) (cd N)) (axialProfileMultiplier (U N) (cU N))
          ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows K).comp χ)‖ ≤ δ) :
    ∃ η > (0:ℝ), ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField (v*axialProfile a₀+β N+p) G 0) (Iic (η*(N:ℝ)^2)) := by
  let l := (𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℕ)
  let S (j : ℝ × ℕ) := Icc (0:ℝ) (j.1*(j.2:ℝ)^2)
  obtain ⟨ε,hε,hOmit⟩ := eventually_noFlatOn_layered_fixedOptical_of_shell_clearance
    l S a₀ ha₀ hper hpos v hvt hv hvmin hvFloor (fun j => β j.2) (fun j => hβ j.2)
    ha hC hD₀ (fun j => hFloor j.2) (fun j => hBudget j.2) (fun j => hFastBudget j.2)
    G hG hGsym hGpos hap₀ (by
      dsimp only
      intro cd cU cutoff τ hτ rows L δ hL hδ
      exact eventually_on_small_quadratic_windows
        (hClear (fun N => cd (0,N)) (fun N => cU (0,N)) cutoff hτ rows hL hδ))
  let P (η : ℝ) (N : ℕ) := ∀ p : Cell → ℝ,
    SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
    NoFlatOn (stationaryField (v*axialProfile a₀+β N+p) G 0) (Icc 0 (η*(N:ℝ)^2) ∪ Iio 0)
  obtain ⟨η,hη,hWindow⟩ := exists_positive_window_of_eventually_prod (P := P) hOmit
  refine ⟨η,hη,ε,hε,hWindow.mono ?_⟩
  intro N hN p hp hBudget E hE
  exact hN p hp hBudget E
    (if hE₀ : 0 ≤ E then Or.inl ⟨hE₀,hE⟩ else Or.inr (lt_of_not_ge hE₀))

end PeriodicAcoustic.Class43
