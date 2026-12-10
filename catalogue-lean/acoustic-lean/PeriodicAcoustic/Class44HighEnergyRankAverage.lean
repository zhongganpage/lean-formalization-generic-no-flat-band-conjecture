import PeriodicAcoustic.Class41EnergyOpticalPhases
import PeriodicAcoustic.Class44TotalRankUnfold

/-! The average of the free band count is the unfolded length of the
square-energy band. In particular the bound retains multiplicity. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class44

open Class37 Class41

/-- The average counts each resonant Fourier label. Unlike taking an
existential union, unfolding this sum retains all multiplicities. -/
theorem lintegral_freeBandCount_eq_volume {p : ℝ} (hp : 0 < p) (e K : ℝ) :
    (∫⁻ b in Ioc 0 p, ∑' n : ℤ, (squaredBand e K).indicator
      (fun _ => (1 : ℝ≥0∞)) (b+p*(n : ℝ))) = volume (squaredBand e K) := by
  have hS : MeasurableSet (squaredBand e K) :=
    (isClosed_le (by fun_prop : Continuous fun q : ℝ => |q^2-e|) continuous_const).measurableSet
  rw [lintegral_foldedChannelSum_eq hp _ (measurable_const.indicator hS),
    lintegral_indicator_const hS,one_mul]

/-- The two-sided square-energy band's length is at most `2 K / t`
when its smaller positive endpoint is at least `t`. -/
theorem volume_squaredBand_le_of_positive_floor {e K t : ℝ}
    (hK : 0 ≤ K) (ht : 0 < t) (hFloor : t^2 ≤ e-K) :
    volume (squaredBand e K) ≤ ENNReal.ofReal (2*K/t) := by
  refine (volume_squaredBand_le e hK).trans (ENNReal.ofReal_le_ofReal ?_)
  let a := Real.sqrt (e-K)
  let b := Real.sqrt (e+K)
  have ha : t ≤ a := by
    rw [← Real.sqrt_sq ht.le]
    exact Real.sqrt_le_sqrt hFloor
  have hb : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha₂ : a^2 = e-K := Real.sq_sqrt ((sq_nonneg t).trans hFloor)
  have hb₂ : b^2 = e+K := Real.sq_sqrt (by nlinarith only [hFloor,hK,sq_nonneg t])
  have hprod := mul_le_mul_of_nonneg_right (show 2*t ≤ b+a by linarith) (sub_nonneg.mpr hb)
  change 2*(b-a) ≤ 2*K/t
  apply (le_div_iff₀ ht).mpr
  nlinarith only [hprod,ha₂,hb₂]

/-- At an above-barrier momentum the averaged free band count is
bounded by a constant times the inverse square root of the energy. -/
theorem lintegral_layeredEnergy_freeBandCount_le (F B : ℝ → ℝ) {Bmax Flo Fhi p K q E : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hp : 0 < p)
    (hK : 0 ≤ K) (hE : 0 < E) (hq : q^2*Bmax ≤ E/2) (hLarge : 4*Fhi*K ≤ E) :
    let e := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
    (∫⁻ b in Ioc 0 p, ∑' n : ℤ, (squaredBand e K).indicator
      (fun _ => (1 : ℝ≥0∞)) (b+p*(n : ℝ))) ≤ ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi))) := by
  dsimp only
  rw [lintegral_freeBandCount_eq_volume hp]
  have hFhi : 0 < Fhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  have hrmax : q^2/E*Bmax ≤ 1/2 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hE).mpr (by linarith only [hq])
  have hLength := (layeredEnergyOpticalLength_bounds F B hF hB hFlo hFbounds
    (div_nonneg (sq_nonneg q) hE.le) hB0 hBmax hrmax).1
  have hsq : (1/2)/Fhi ≤ opticalLength F (layeredEnergyWeight B (q^2/E))^2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (1/2)/Fhi)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hLength 2
  have hEL : K ≤ E/(4*Fhi) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*Fhi)).mpr
    linarith only [hLarge]
  have hLower := mul_le_mul_of_nonneg_left hsq hE.le
  have hscale : E*((1/2)/Fhi) = 2*(E/(4*Fhi)) := by
    field_simp
    ring
  rw [hscale] at hLower
  apply volume_squaredBand_le_of_positive_floor hK (Real.sqrt_pos.mpr (by positivity))
  rw [Real.sq_sqrt (by positivity)]
  linarith only [hEL,hLower]

/-- Each entry of a finite collection inside the free band contributes
one to the folded incidence count. -/
theorem natCast_le_foldedFreeBandCount_of_finset {p K e b : ℝ} {r : ℕ}
    (S : Finset ℤ) (hr : r ≤ S.card)
    (hS : ∀ n ∈ S, |(b+p*(n : ℝ))^2-e| ≤ K) :
    (r : ℝ≥0∞) ≤ ∑' n : ℤ, (squaredBand e K).indicator
      (fun _ => (1 : ℝ≥0∞)) (b+p*(n : ℝ)) := by
  let f (n : ℤ) := (squaredBand e K).indicator (fun _ => (1 : ℝ≥0∞)) (b+p*(n : ℝ))
  have hOn (n : ℤ) (hn : n ∈ S) : f n = 1 := by
    have hm : b+p*(n : ℝ) ∈ squaredBand e K := hS n hn
    exact indicator_of_mem hm _
  calc
    (r : ℝ≥0∞) ≤ (S.card : ℝ≥0∞) := by exact_mod_cast hr
    _ = ∑ n ∈ S, f n := by
      rw [Finset.sum_congr rfl hOn]
      simp
    _ ≤ ∑' n, f n := ENNReal.sum_le_tsum S

/-- Any rank dominated pointwise by the finite free-band count obeys
the corresponding averaged bound, with no measurable eigenbasis. -/
theorem lintegral_layeredEnergy_rank_le_of_freeBand (F B : ℝ → ℝ) {Bmax Flo Fhi p K q E : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hp : 0 < p)
    (hK : 0 ≤ K) (hE : 0 < E) (hq : q^2*Bmax ≤ E/2) (hLarge : 4*Fhi*K ≤ E)
    (r : ℝ → ℕ)
    (hRank : ∀ b ∈ Ioc 0 p, ∃ S : Finset ℤ, r b ≤ S.card ∧
      ∀ n ∈ S, |(b+p*(n : ℝ))^2-E*opticalLength F (layeredEnergyWeight B (q^2/E))^2| ≤ K) :
    (∫⁻ b in Ioc 0 p, (r b : ℝ≥0∞)) ≤ ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi))) := by
  refine (setLIntegral_mono' measurableSet_Ioc ?_).trans
    (lintegral_layeredEnergy_freeBandCount_le F B hF hB hFlo hFbounds hB0 hBmax hp hK hE hq hLarge)
  intro b hb
  obtain ⟨S,hr,hS⟩ := hRank b hb
  exact natCast_le_foldedFreeBandCount_of_finset S hr hS

end PeriodicAcoustic.Class44
