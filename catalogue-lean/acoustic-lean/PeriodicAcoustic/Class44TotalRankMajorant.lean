import PeriodicAcoustic.Class37ShellGeometry
import PeriodicAcoustic.Class44TotalRankJoin

/-! A measurable expected rank bound can use trial counts and free
Fourier counts without making any measurable eigenvector selections. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class44

/-- The folded free-band count is jointly measurable in the unfolded
first momentum and the last phase whenever the optical level is
measurable in first momentum. -/
theorem measurable_foldedSquaredBandCount
    (level : ℝ → ℝ) (hLevel : Measurable level) (p K : ℝ) :
    Measurable (fun b : ℝ × ℝ => ∑' n : ℤ,
      (Class37.squaredBand (level b.1) K).indicator (fun _ => (1 : ℝ≥0∞)) (b.2+p*(n:ℝ))) := by
  apply Measurable.tsum
  intro n
  let S : Set (ℝ × ℝ) := {b | |(b.2+p*(n:ℝ))^2-level b.1| ≤ K}
  have hArg : Measurable (fun b : ℝ × ℝ => (b.2+p*(n:ℝ))^2-level b.1) :=
    ((measurable_snd.add measurable_const).pow_const 2).sub (hLevel.comp measurable_fst)
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp hArg) measurable_const
  change Measurable (S.indicator (fun _ => (1 : ℝ≥0∞)))
  exact measurable_const.indicator hS

/-- Combining the trial rank gap with the central free rank bound
supplies a measurable majorant for the physical ranks and an energy-
uniform expected value. -/
theorem exists_uniform_foldedRank_majorant_of_trialBounds
    {p a c L M K E₀ : ℝ} (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hE₀ : 1 ≤ E₀)
    (rank : ℝ → ℝ × ℝ → ℕ) (free : ℝ → ℝ × ℝ → ℝ≥0∞)
    (hFree : ∀ E, Measurable (free E))
    (lower upper : ℝ → ℝ × ℝ → ℕ)
    (hlower : ∀ E, Measurable (lower E)) (hupper : ∀ E, Measurable (upper E))
    (hRank : ∀ E ≥ 0, ∀ b ∈ Ioc 0 p, ∀ q, rank E (q,b) ≤ upper E (q,b)-lower E (q,b))
    (hCap : ∀ E ≥ 0, ∀ b ∈ Ioc 0 p, ∀ q,
      (upper E (q,b) : ℝ) ≤ M*Real.sqrt (E+1))
    (hRise : ∀ E ≥ 0, ∀ b ∈ Ioc 0 p, ∀ q r, 2*L < a*(r^2-q^2) →
      upper E (r,b) ≤ lower E (q,b))
    (hFreeDom : ∀ E ≥ E₀, ∀ q ∈ Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1)),
      ∀ b ∈ Ioc 0 p, (rank E (q,b) : ℝ≥0∞) ≤ free E (q,b))
    (hHigh : ∀ E ≥ E₀, ∀ q ∈ Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1)),
      (∫⁻ b in Ioc 0 p, free E (q,b)) ≤ ENNReal.ofReal (K/Real.sqrt E)) :
    ∃ (R : ℝ → ℝ × ℝ → ℝ≥0∞) (C : ℝ), 0 ≤ C ∧ (∀ E, Measurable (R E)) ∧
      (∀ E ≥ 0, ∀ b ∈ Ioc 0 p, ∀ q, (rank E (q,b) : ℝ≥0∞) ≤ R E (q,b)) ∧
      (∀ E ≥ 0, (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, R E (b.1+p*(n:ℝ),b.2)
        ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤ ENNReal.ofReal C) := by
  classical
  let Gap (E : ℝ) (b : ℝ × ℝ) := ((upper E b-lower E b : ℕ) : ℝ≥0∞)
  let S (E : ℝ) : Set (ℝ × ℝ) := {b |
    E₀ ≤ E ∧ b.1 ∈ Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1))}
  let R (E : ℝ) (b : ℝ × ℝ) :=
    if b ∈ S E then min (Gap E b) (free E b) else Gap E b
  have hGap (E : ℝ) : Measurable (Gap E) :=
    (measurable_of_countable (fun b : ℕ × ℕ => ((b.1-b.2 : ℕ) : ℝ≥0∞))).comp
      ((hupper E).prodMk (hlower E))
  have hS (E : ℝ) : MeasurableSet (S E) := by
    by_cases hE : E₀ ≤ E
    · have he : S E = Prod.fst ⁻¹' Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1)) := by
        ext b
        simp only [S,mem_preimage,mem_ofPred_eq,hE,true_and]
      rw [he]
      exact measurableSet_Icc.preimage measurable_fst
    · simp [S,hE]
  have hR (E : ℝ) : Measurable (R E) :=
    ((hGap E).min (hFree E)).piecewise (hS E) (hGap E)
  have hRGap (E : ℝ) (b : ℝ × ℝ) : R E b ≤ Gap E b := by
    by_cases hb : b ∈ S E
    · simpa only [R,hb,ite_true] using min_le_left (Gap E b) (free E b)
    · simp [R,hb]
  have hRFree (E : ℝ) (b : ℝ × ℝ) (hb : b ∈ S E) : R E b ≤ free E b := by
    simpa only [R,hb,ite_true] using min_le_right (Gap E b) (free E b)
  obtain ⟨C,hC,hBound⟩ := exists_uniform_foldedRank_le_of_highEnergySection hp ha hc hL hM hK hE₀
    R hR lower upper hlower hupper (fun E _ b _ q => hRGap E (q,b)) hCap hRise (by
      intro E hE q hq
      exact (lintegral_mono fun b => hRFree E (q,b) ⟨hE,hq⟩).trans (hHigh E hE q hq))
  refine ⟨R,C,hC,hR,?_,hBound⟩
  intro E hE b hb q
  have hG : (rank E (q,b) : ℝ≥0∞) ≤ Gap E (q,b) := by
    change (rank E (q,b) : ℝ≥0∞) ≤ ((upper E (q,b)-lower E (q,b) : ℕ) : ℝ≥0∞)
    exact_mod_cast hRank E hE b hb q
  by_cases hS' : (q,b) ∈ S E
  · simpa only [R,hS',ite_true] using le_min hG (hFreeDom E hS'.1 q hS'.2 b hb)
  · simpa only [R,hS',ite_false] using hG

end PeriodicAcoustic.Class44
