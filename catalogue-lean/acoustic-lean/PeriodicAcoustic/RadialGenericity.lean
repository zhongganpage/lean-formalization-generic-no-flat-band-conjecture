import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Rat

/-! A Fubini proof that countable exceptions along every radial segment
give a conull set of finite-dimensional coefficient arrays. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- Countable radial sections of a measurable bad set in a finite-dimensional
coefficient array force Lebesgue measure zero. Fubini and the invertibility
of a single nonzero dilation suffice. -/
theorem volume_zero_of_countable_radial_sections {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (hline : ∀ v : ι → ℝ, {t ∈ Ioo (0 : ℝ) 1 | t • v ∈ S}.Countable) : volume S = 0 := by
  let W := ι → ℝ
  let μ : Measure W := volume
  let T : Set ℝ := Ioo 0 1
  let ν : Measure ℝ := (volume : Measure ℝ).restrict T
  let G : Set (W × ℝ) := {p | p.2 • p.1 ∉ S}
  have hG : MeasurableSet G := ((continuous_snd.smul continuous_fst).measurable hS).compl
  have hx (v : W) : ∀ᵐ t ∂ν, t • v ∉ S := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    have hz : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ {t ∈ T | t • v ∈ S} := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using (hline v).measure_zero (volume : Measure ℝ)
    filter_upwards [hz] with t ht hT hbad
    exact ht ⟨hT, hbad⟩
  have hp : ∀ᵐ p ∂μ.prod ν, p ∈ G := (Measure.ae_prod_mem_iff_ae_ae_mem hG).mpr (Eventually.of_forall hx)
  have hs : ∀ᵐ p ∂ν.prod μ, p ∈ Prod.swap ⁻¹' G :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hp
  have ht : ∀ᵐ t ∂ν, ∀ᵐ v ∂μ, t • v ∉ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurable_swap hG)).mp hs
  have hpos : (volume : Measure ℝ) T ≠ 0 := by simp [T, Real.volume_Ioo]
  have : NeZero ν := ⟨fun h => hpos (by simpa [ν] using congrArg (fun m : Measure ℝ => m univ) h)⟩
  obtain ⟨t, htT, htv⟩ := ((ae_restrict_mem (μ := (volume : Measure ℝ)) (s := T) measurableSet_Ioo).and ht).exists
  have htn : t ≠ 0 := htT.1.ne'
  have ha : ∀ᵐ v ∂μ, v ∉ S := by
    have hs' := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero htn)).ae htv
    filter_upwards [hs'] with v hv
    change t • (t⁻¹ • v) ∉ S at hv
    simpa only [smul_smul, mul_inv_cancel₀ htn, one_smul] using hv
  rw [ae_iff] at ha
  simpa only [not_not, ofPred_mem_eq] using ha

/-- The radial criterion follows from countable exceptional sets on the
segments to admissible endpoints in an open region. A rational endpoint
slightly beyond each interior parameter suffices to cover the full ray. -/
theorem countable_radial_sections_of_open_segments {ι : Type*} [Fintype ι]
    {S U : Set (ι → ℝ)} (hSU : S ⊆ U) (hU : IsOpen U)
    (hseg : ∀ v ∈ U, {t ∈ Icc (0 : ℝ) 1 | t • v ∈ S}.Countable) (v : ι → ℝ) :
    {t ∈ Ioo (0 : ℝ) 1 | t • v ∈ S}.Countable := by
  classical
  let Z (q : ℚ) : Set ℝ := if (q : ℝ) • v ∈ U then
    ((q : ℝ) * ·) '' {t ∈ Icc (0 : ℝ) 1 | t • ((q : ℝ) • v) ∈ S} else ∅
  have hZ (q : ℚ) : (Z q).Countable := by
    by_cases hq : (q : ℝ) • v ∈ U
    · simpa [Z, hq] using (hseg _ hq).image ((q : ℝ) * ·)
    · simp [Z, hq]
  apply (countable_iUnion hZ).mono
  intro t ht
  have hOpen : IsOpen ((fun s : ℝ => s • v) ⁻¹' U) := hU.preimage (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hOpen t (hSU ht.2)
  obtain ⟨q, hqt, hqε⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have hqu : (q : ℝ) • v ∈ U := by
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hqt)]
    linarith
  refine mem_iUnion.mpr ⟨q, ?_⟩
  have hQ : 0 < (q : ℝ) := ht.1.1.trans hqt
  have he : (t / (q : ℝ)) * (q : ℝ) = t := div_mul_cancel₀ _ hQ.ne'
  have hmem : t ∈ ((q : ℝ) * ·) '' {t ∈ Icc (0 : ℝ) 1 | t • ((q : ℝ) • v) ∈ S} :=
    ⟨t / (q : ℝ), ⟨⟨div_nonneg ht.1.1.le hQ.le, (div_le_one hQ).mpr hqt.le⟩,
    by simpa only [smul_smul, he] using ht.2⟩, (mul_comm _ _).trans he⟩
  simpa [Z, hqu] using hmem

/-- A measurable exceptional set with countable intersections on all
admissible anchored segments has zero measure in the coefficient space. -/
theorem volume_zero_of_countable_open_segments {ι : Type*} [Fintype ι]
    {S U : Set (ι → ℝ)} (hS : MeasurableSet S) (hSU : S ⊆ U) (hU : IsOpen U)
    (hseg : ∀ v ∈ U, {t ∈ Icc (0 : ℝ) 1 | t • v ∈ S}.Countable) : volume S = 0 :=
  volume_zero_of_countable_radial_sections S hS (countable_radial_sections_of_open_segments hSU hU hseg)

end PeriodicAcoustic
