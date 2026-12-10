import PeriodicAcoustic.Class46HighTransverseRate
import PeriodicAcoustic.Class46ClosedHighEnergy

/-! Application of the physical high-frequency estimate to arbitrary
growing transverse cutoffs and a vanishing short-frequency error. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class46

open Class42

attribute [local instance] circleHaarMeasureSpace

/-- A common high-energy cutoff and a no-flat reference transfer all
energies to any family of high transverse replacements with growing
frequency cutoff. A residual may converge to zero in supremum norm. -/
theorem eventually_noFlatOn_of_highTransverse_replacements
    {ι : Type*} (l : Filter ι)
    (A₀ : Field) (hA₀ : BoundedField A₀) (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (A : ι → Field) (hA : ∀ i, BoundedField (A i))
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hell₀ : RealElliptic A₀ a) (hell : ∀ i, RealElliptic (A i) a)
    (hLip₀ : AxialEntryLipschitz A₀ L) (hLip : ∀ i, AxialEntryLipschitz (A i) L)
    (d e : ι → Cell → ℝ) (hd : ∀ i, BoundedPotential (d i)) (he : ∀ i, BoundedPotential (e i))
    {D : ℝ} (hD : 0 ≤ D) (hDcap : ∀ i, ∀ᵐ x : Cell, |d i x| ≤ D)
    (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i) (hRcap : ∀ i, ∀ᵐ x : Cell, |e i x| ≤ R i)
    (hRlim : Tendsto R l (𝓝 0))
    (hReplace : ∀ i x j m, A i x j m = A₀ x j m +
      (if j = 0 ∧ m = 0 then d i x+e i x else 0))
    (N : ι → ℕ) (hN : Tendsto N l atTop)
    (hGap : ∀ i (n : Index),
      (∑ j : Fin 2, ((n j.succ : ℤ) : ℝ)^2) ≤ (N i : ℝ)^2 →
        mFourierCoeff (fun x => (d i x : ℂ)) n = 0)
    (hBase : NoFlatOn A₀ univ)
    (hHigh : ∃ T : ℝ, ∀ᶠ i in l, NoFlatOn (A i) (Ici T)) :
    ∀ᶠ i in l, NoFlatOn (A i) univ := by
  apply eventually_noFlatOn_of_uniformHighEnergy_of_fibreResolvent_tendsto
    l A₀ hA₀ A hA ha ha hell₀ hell hBase hHigh
  obtain ⟨C,_hC,hRate⟩ := exists_fibreResolvent_rate_of_highTransverse_labels ha hL
  have hN' : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hSmall : Tendsto (fun i => C*D/(N i : ℝ)+C*R i) l (𝓝 0) := by
    have hf : Tendsto (fun i => C*D/(N i : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop hN'
    simpa only [mul_zero,add_zero] using hf.add (tendsto_const_nhds.mul hRlim : Tendsto
      (fun i => C*R i) l (𝓝 (C*0)))
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hSmall.eventually (Iio_mem_nhds hε)] with i hi hSmallI
  rw [dist_comm,dist_eq_norm]
  exact (hRate A₀ (A i) hA₀ (hA i) hs₀ hell₀ (hell i) hLip₀ (hLip i)
    (d i) (e i) (hd i) (he i) D (R i) hD (hR i) (hDcap i) (hRcap i)
    (hReplace i) (N i) hi (hGap i) k).trans_lt hSmallI

end PeriodicAcoustic.Class46
