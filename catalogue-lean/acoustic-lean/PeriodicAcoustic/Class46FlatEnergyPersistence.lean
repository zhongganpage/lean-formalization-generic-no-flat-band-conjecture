import PeriodicAcoustic.Class46FlatEnergyCompactness
import PeriodicAcoustic.PhysicalResolventClearance

/-! Fibre presence is closed under norm-resolvent and real-energy limits. -/

noncomputable section

open Filter Module Set
open scoped Topology

namespace PeriodicAcoustic.Class46

/-- A limiting real energy is present in a fixed fibre if approximating
energies are present and the physical resolvents converge in norm. No
smoothness of the limiting coefficients is required. -/
theorem present_of_fibreResolvent_tendsto
    {ι : Type*} (l : Filter ι) [NeBot l]
    (A₀ : Field) (hA₀ : BoundedField A₀) (A : ι → Field) (hA : ∀ i, BoundedField (A i))
    {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hell₀ : RealElliptic A₀ a₀) (hell : ∀ i, RealElliptic (A i) a)
    (k : Phase) (E : ι → ℝ) {E₀ : ℝ} (hE : Tendsto E l (𝓝 E₀))
    (hR : Tendsto (fun i => fibreResolvent (A i) (hA i) a ha (hell i) k)
      l (𝓝 (fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k)))
    (hPresent : ∀ᶠ i in l, Present (A i) k (E i)) :
    Present A₀ k E₀ := by
  let O := CellL2 →L[ℂ] CellL2
  let R (i : ι) := fibreResolvent (A i) (hA i) a ha (hell i) k
  let R₀ := fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k
  let ν (e : ℝ) : ℂ := ((e : ℂ)+1)⁻¹
  have hNonneg : ∀ᶠ i in l, E i ∈ Ici (0 : ℝ) :=
    hPresent.mono fun i hi => present_nonneg ha.le (hA i) (hell i) hi
  have hE₀ : 0 ≤ E₀ := isClosed_Ici.mem_of_tendsto hE hNonneg
  have hden (e : ℝ) (he : 0 ≤ e) : (e : ℂ)+1 ≠ 0 := by
    exact_mod_cast (show e+1 ≠ 0 by linarith)
  have hν : ContinuousAt ν E₀ :=
    ((Complex.continuous_ofReal.continuousAt).add continuousAt_const).inv₀ (hden E₀ hE₀)
  have hLimit : Tendsto (fun i => ν (E i) • (1 : O)-R i) l (𝓝 (ν E₀ • (1 : O)-R₀)) :=
    (((hν.tendsto.comp hE).smul tendsto_const_nhds).sub hR)
  have hBad : ∀ᶠ i in l, ¬ IsUnit (ν (E i) • (1 : O)-R i) := by
    filter_upwards [hPresent,hNonneg] with i hp he
    have hEq := present_iff_fibreResolvent_eigenvalue (A i) (hA i) a ha (hell i) k (E i) (hden _ he)
    have hC := compactOperator_hasEigenvalue_iff_not_isUnit
      (isCompactOperator_fibreResolvent (A i) (hA i) a ha (hell i) k) (inv_ne_zero (hden _ he))
    exact hC.mp (hEq.mp hp)
  have hBad₀ : ¬ IsUnit (ν E₀ • (1 : O)-R₀) := by
    intro hGood₀
    have hGood : ∀ᶠ i in l, IsUnit (ν (E i) • (1 : O)-R i) :=
      hLimit.eventually ((Units.isOpen (R := O)).mem_nhds hGood₀)
    obtain ⟨i,hi,h'i⟩ := (hBad.and hGood).exists
    exact hi h'i
  have hEq := present_iff_fibreResolvent_eigenvalue A₀ hA₀ a₀ ha₀ hell₀ k E₀ (hden E₀ hE₀)
  have hC := compactOperator_hasEigenvalue_iff_not_isUnit
    (isCompactOperator_fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k) (inv_ne_zero (hden E₀ hE₀))
  exact hEq.mpr (hC.mpr hBad₀)

/-- Phasewise norm-resolvent convergence suffices to carry a full
flat energy to the limiting field at the limiting energy. -/
theorem flat_of_fibreResolvent_tendsto
    {ι : Type*} (l : Filter ι) [NeBot l]
    (A₀ : Field) (hA₀ : BoundedField A₀) (A : ι → Field) (hA : ∀ i, BoundedField (A i))
    {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hell₀ : RealElliptic A₀ a₀) (hell : ∀ i, RealElliptic (A i) a)
    (E : ι → ℝ) {E₀ : ℝ} (hE : Tendsto E l (𝓝 E₀))
    (hR : ∀ k, Tendsto (fun i => fibreResolvent (A i) (hA i) a ha (hell i) k)
      l (𝓝 (fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k)))
    (hFlat : ∀ᶠ i in l, Flat (A i) (E i)) :
    Flat A₀ E₀ := by
  intro k
  exact present_of_fibreResolvent_tendsto l A₀ hA₀ A hA ha₀ ha hell₀ hell k E hE
    (hR k) (hFlat.mono (fun _ hi => hi k))

/-- The compact positive flat-energy interval supplies a subsequence,
and convergence of the resolvents gives a full flat energy in the
limiting physical tensor. -/
theorem exists_flatEnergy_flat_limit_of_fibreResolvent_tendsto
    (A₀ : Field) (hA₀ : BoundedField A₀) (A : ℕ → Field) (hA : ∀ i, BoundedField (A i))
    {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hell₀ : RealElliptic A₀ a₀) (hell : ∀ i, RealElliptic (A i) a)
    {T : ℝ} (hHigh : ∀ i, NoFlatOn (A i) (Ioi T))
    (E : ℕ → ℝ) (hFlat : ∀ i, Flat (A i) (E i))
    (hR : ∀ k, Tendsto (fun i => fibreResolvent (A i) (hA i) a ha (hell i) k)
      atTop (𝓝 (fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k))) :
    ∃ E₀ ∈ Icc (4*Real.pi^2*a) T, Flat A₀ E₀ ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (E ∘ σ) atTop (𝓝 E₀) := by
  obtain ⟨E₀,hMem,σ,hσ,hE⟩ := exists_flatEnergy_tendsto_subseq A hA ha hell hHigh E hFlat
  refine ⟨E₀,hMem,?_,σ,hσ,hE⟩
  exact flat_of_fibreResolvent_tendsto atTop A₀ hA₀ (A ∘ σ) (fun i => hA (σ i))
    ha₀ ha hell₀ (fun i => hell (σ i)) (E ∘ σ) hE
    (fun k => (hR k).comp hσ.tendsto_atTop) (Eventually.of_forall fun i => hFlat (σ i))

end PeriodicAcoustic.Class46

