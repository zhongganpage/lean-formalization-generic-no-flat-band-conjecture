import PeriodicAcoustic.Class46AxialDistributionBounds
import PeriodicAcoustic.Class46AxialWeakStarCompactness

/-! Actual essentially bounded representatives of the axial weak
derivatives of a weak-star limit of smooth periodic coefficients. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class46

open Class39

attribute [local instance] circleHaarMeasureSpace
local instance axialWeakDerivativeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Every axial weak derivative through the prescribed order has an
essentially bounded representative with the same constant. The
subsequence for one derivative may depend on its order. -/
theorem exists_aeBounded_iteratedAxialWeakDeriv_of_weakStar
    (α : ℕ → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    (α₀ : Cell → ℝ) (hα₀ : Integrable α₀ volume) {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hBudget : ∀ i, AxialDerivativesBounded N B (α i))
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x : Cell, ((α i x-α₀ x : ℝ) : ℂ)*φ x) atTop (𝓝 0)) :
    ∀ j ≤ N, ∃ d : Cell → ℝ, Integrable d volume ∧ (∀ᵐ x ∂(volume : Measure Cell), |d x| ≤ B) ∧
      ∀ φ : Cell → ℝ, SmoothPeriodicScalar (fun x => (φ x : ℂ)) →
        (∫ x : Cell, α₀ x*((realCoordinateDeriv 0)^[j] φ) x) = (-1 : ℝ)^j * ∫ x : Cell, d x*φ x := by
  intro j hj
  let u (i : ℕ) := (realCoordinateDeriv 0)^[j] (α i)
  have hu (i : ℕ) : Continuous (u i) :=
    Complex.continuous_re.comp (iteratedRealAxialDeriv_smooth (hα i) j).continuous
  have hui (i : ℕ) : Integrable (u i) (volume : Measure Cell) :=
    (hu i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hαc (i : ℕ) : Continuous (α i) := Complex.continuous_re.comp (hα i).continuous
  have hαi (i : ℕ) : Integrable (α i) (volume : Measure Cell) :=
    (hαc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let uShift (i : ℕ) (x : Cell) := u i x+B
  have hS (i : ℕ) : AEStronglyMeasurable (uShift i) (volume : Measure Cell) :=
    ((hu i).add continuous_const).aestronglyMeasurable
  have hSBound (i : ℕ) : ∀ᵐ x ∂(volume : Measure Cell), 0 ≤ uShift i x ∧ uShift i x ≤ 2*B := by
    filter_upwards [] with x
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hBudget i j hj x)
    change 0 ≤ u i x+B ∧ u i x+B ≤ 2*B
    constructor <;> linarith only [hlo,hhi]
  obtain ⟨w,σ,hσ,hwi,hw,hSub⟩ := exists_axialWeakStarLimit_subseq
    uShift (le_refl 0) (mul_nonneg (by norm_num) hB) hS hSBound
  let d (x : Cell) := w x-B
  have hdi : Integrable d (volume : Measure Cell) := hwi.sub (integrable_const _)
  have hdb : ∀ᵐ x ∂(volume : Measure Cell), |d x| ≤ B := by
    filter_upwards [hw] with x hx
    change |w x-B| ≤ B
    exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hWeakD (φ : Cell → ℂ) (hφ : Integrable φ volume) :
      Tendsto (fun i => ∫ x : Cell, ((u (σ i) x-d x : ℝ) : ℂ)*φ x) atTop (𝓝 0) := by
    apply (hSub φ hφ).congr'
    exact Eventually.of_forall fun i => integral_congr_ae (Eventually.of_forall fun x => by
      have he : uShift (σ i) x-w x = u (σ i) x-d x := by dsimp only [uShift,d]; ring
      change ((uShift (σ i) x-w x : ℝ) : ℂ)*φ x = ((u (σ i) x-d x : ℝ) : ℂ)*φ x
      rw [he])
  have hWeakA (φ : Cell → ℂ) (hφ : Integrable φ volume) :
      Tendsto (fun i => ∫ x : Cell, ((α (σ i) x-α₀ x : ℝ) : ℂ)*φ x) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (hWeak φ hφ).comp hσ.tendsto_atTop
  refine ⟨d,hdi,hdb,?_⟩
  intro φ hφ
  have hφc : Continuous φ := Complex.continuous_re.comp hφ.continuous
  have hDφ : Continuous ((realCoordinateDeriv 0)^[j] φ) :=
    Complex.continuous_re.comp (iteratedRealAxialDeriv_smooth hφ j).continuous
  have hl := tendsto_real_pairing_of_weakStar atTop (α ∘ σ) (fun i => hαi (σ i)) α₀ hα₀ hWeakA _ hDφ
  have hr := tendsto_real_pairing_of_weakStar atTop (u ∘ σ) (fun i => hui (σ i)) d hdi hWeakD φ hφc
  have hEq (i : ℕ) : (∫ x : Cell, α (σ i) x*((realCoordinateDeriv 0)^[j] φ) x) =
      (-1 : ℝ)^j * ∫ x : Cell, u (σ i) x*φ x :=
    integral_mul_iteratedRealAxialDeriv (hα (σ i)) hφ j
  simp_rw [Function.comp_apply,hEq] at hl
  exact tendsto_nhds_unique hl (hr.const_mul ((-1 : ℝ)^j))

end PeriodicAcoustic.Class46
