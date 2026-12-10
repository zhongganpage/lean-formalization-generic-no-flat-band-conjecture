import PeriodicAcoustic.AxialLogCollisions
import PeriodicAcoustic.DescendingCollisionPropagation
import PeriodicAcoustic.PhysicalPhasePanel

/-! The logarithmic collision argument for a nonnegative increment with
local drift controlled separately on each bounded energy window. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic

/-- Adding r times an elliptic tensor to a nonnegative tensor gives the
expected ellipticity floor. -/
theorem rescaledIncrement_elliptic (K A : Field) {a r : ℝ} (hK : RealElliptic K 0)
    (hA : RealElliptic A a) (hr : 0 ≤ r) : RealElliptic (affineField K A r) (r*a) := by
  intro x v
  simp only [affineField, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hk := hK x v
  rw [zero_mul] at hk
  linarith only [hk,mul_le_mul_of_nonneg_left (hA x v) hr]

private theorem condensation_of_logChart_subset {S R : Set (ℝ × ℝ)}
    (hf : S ⊆ axialLogChart ⁻¹' R) {z : ℝ × ℝ} (hz : z ∈ collisionCondensation S) :
    axialLogChart z ∈ collisionCondensation R := by
  intro U ho hU hc
  apply hz (axialLogChart ⁻¹' U) (ho.preimage continuous_axialLogChart) hU
  apply (hc.image (-Real.log ·)).mono
  rintro _ ⟨p,⟨hpU,hpS⟩,rfl⟩
  refine ⟨(axialLogChart p).1, ⟨axialLogChart p,⟨hpU,hf hpS⟩,rfl⟩,?_⟩
  change -Real.log (Real.exp (-p.1)) = p.1
  rw [Real.log_exp, neg_neg]

/-- The descending collision argument on a single bounded logarithmic energy slab. -/
theorem positiveIncrement_panelCollisions_countable_on_logSlab_of_drift {ι : Type*} [Fintype ι] (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hKnonneg : RealElliptic K 0)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (k : ι → Phase) (j₀ : ι) {M c : ℝ} (hc : 0 < c)
    (drift : ∀ r E : ℝ, 0 < r → r ≤ E → E ≤ M →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (r,E), p.1 ≤ r →
        PanelPresent (affineField K A p.1) k (p.2-p.1) →
        c/r*(r-p.1) ≤ E-p.2) :
    (Prod.fst '' (axialLogChart ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ Ioi 0 ∧ PanelPresent (affineField K A p.1) k p.2} ∩
      {p : ℝ × ℝ | p.2 ≤ M})).Countable := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Ioi 0 ∧ PanelPresent (affineField K A p.1) k p.2}
  let S := axialLogChart ⁻¹' R ∩ {p : ℝ × ℝ | p.2 ≤ M}
  let F (r : ℝ) := affineField K A r
  let hF (r : ℝ) := affineField_bounded K A hK hA r
  have hEll (r : ℝ) (hr : 0 < r) := rescaledIncrement_elliptic K A hKnonneg hell hr.le
  have hRawE (p : ℝ × ℝ) (hp : p ∈ R) : 0 ≤ p.2 :=
    present_nonneg (mul_nonneg hp.1.le ha.le) (hF p.1) (hEll p.1 hp.1) (hp.2 j₀)
  have hsym (r : ℝ) (x : Cell) (i j : Fin 3) : F r x i j = F r x j i := by
    simp only [F, affineField, hKs x i j, hAs x i j]
  have hclosed : IsClosed S := by
    let O (k : Phase) : Set (ℝ × ℝ) := {p | IsUnit (formPencil (F p.1) (hF p.1) p.2 k)}
    have ho (k : Phase) : IsOpen (O k) := (Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)).preimage
      (continuous_parametric_formPencil F hF (continuous_affineField_entry K A hK hA) k)
    have he : axialLogChart ⁻¹' R = axialLogChart ⁻¹' (⋃ j, O (k j))ᶜ := by
      ext p
      let r := Real.exp (-p.1)
      let e := p.2-r
      have hr : 0 < r := Real.exp_pos _
      change (r ∈ Ioi 0 ∧ PanelPresent (F r) k e) ↔ ¬ axialLogChart p ∈ ⋃ j, O (k j)
      simp only [mem_iUnion,not_exists]
      have hj (j : ι) : axialLogChart p ∈ O (k j) ↔ ¬ Present (F r) (k j) e :=
        isUnit_formPencil_iff_omitted _ _ _ (mul_pos hr ha) (hEll r hr) e (k j)
      exact ⟨fun h j hj' => (hj j).mp hj' (h.2 j),
        fun h => ⟨hr, fun j => not_not.mp fun hn => h j ((hj j).mpr hn)⟩⟩
    unfold S
    rw [he]
    exact ((isOpen_iUnion (fun j => ho (k j))).isClosed_compl.preimage continuous_axialLogChart).inter
      (isClosed_le continuous_snd continuous_const)
  have hSpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 ≤ p.2 := by
    have hh : 0 ≤ p.2-Real.exp (-p.1) := hRawE (axialLogChart p) hp.1
    linarith only [hh, Real.exp_pos (-p.1)]
  change (Prod.fst '' S).Countable
  apply countable_projection_of_uniform_collision_drop hclosed hSpos (half_pos hc)
  intro t E ht
  have hp := collisionCondensation_subset hclosed ht
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hE : 0 ≤ E-r := hRawE (r,E-r) hp.1
  have hcond : (r,E-r) ∈ collisionCondensation R :=
    condensation_of_logChart_subset (fun _ h => h.1) ht
  have hloc := drift r E hr (sub_nonneg.mp hE) hp.2
  have hAdm : ∀ᶠ r' : ℝ in 𝓝 r, ∃ b > 0, RealElliptic (F r') b := by
    filter_upwards [lt_mem_nhds hr] with z hz
    exact ⟨z*a, mul_pos hz ha, hEll z hz⟩
  let ψ (p : ℝ × ℝ) := (p.1,p.1+p.2)
  have hψ : Continuous ψ := by fun_prop
  have hψr : ψ (r,E-r) = (r,E) := by
    refine Prod.ext rfl ?_
    change r+(E-r) = E
    ring
  have hNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,E-r), p.1 ≤ r →
        PanelPresent (F p.1) k p.2 → c/r*(r-p.1) ≤ E-(p.1+p.2) := by
    have hT : Tendsto ψ (𝓝 (r,E-r)) (𝓝 (r,E)) := hψr ▸ hψ.continuousAt.tendsto
    simpa only [ψ, F, add_sub_cancel_left] using hT.eventually hloc
  have hraw := affine_panel_collision_persists_joint K A hK hA k j₀ hcond
    (fun p hp => hp.2) hE hAdm (Eventually.of_forall hsym) hNear
  let ρ (s : ℝ) := Real.exp (-s)
  have hρ : Continuous ρ := Real.continuous_exp.comp continuous_neg
  have hNearS := hρ.continuousAt.tendsto.eventually hraw
  have hHalf : ∀ᶠ s in 𝓝 t, r/2 < ρ s :=
    hρ.continuousAt.tendsto.eventually (lt_mem_nhds (half_lt_self hr))
  filter_upwards [nhdsWithin_le_nhds hNearS, nhdsWithin_le_nhds hHalf, self_mem_nhdsWithin] with s hs hhalf hts
  obtain ⟨e, hnear, hpres⟩ := hs
  have hts' : t < s := hts
  have hpr : ρ s ≤ r := Real.exp_le_exp.mpr (neg_le_neg hts'.le)
  have hdrop := hnear hpr hpres
  have hstep := mul_le_mul_of_nonneg_left (logAxial_step_le t s hts'.le hhalf.le) (half_pos hc).le
  have hcalc : (c/2) * (2 * ((r-ρ s)/r)) = c/r*(r-ρ s) := by ring
  change (c/2) * (s-t) ≤ (c/2) * (2 * ((r-ρ s)/r)) at hstep
  rw [hcalc] at hstep
  have he : ρ s + e ≤ E - (c/2)*(s-t) := by linarith only [hdrop,hstep]
  refine ⟨ρ s+e, ⟨?_, ?_⟩, he⟩
  · change ρ s ∈ Ioi 0 ∧ PanelPresent (F (ρ s)) k (ρ s+e-ρ s)
    rw [add_sub_cancel_left]
    exact ⟨Real.exp_pos _,hpres⟩
  · have hM' : E ≤ M := hp.2
    exact he.trans (sub_le_self _ (mul_nonneg (half_pos hc).le (sub_nonneg.mpr hts'.le))) |>.trans hM'

/-- Countability for positive adjustments with bounded shifted rescaled energy. -/
theorem positiveIncrement_panelCollisions_countable_below_of_drift {ι : Type*} [Fintype ι] (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hKnonneg : RealElliptic K 0)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (k : ι → Phase) (j₀ : ι) {M c : ℝ} (hc : 0 < c)
    (drift : ∀ r E : ℝ, 0 < r → r ≤ E → E ≤ M →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (r,E), p.1 ≤ r →
        PanelPresent (affineField K A p.1) k (p.2-p.1) →
        c/r*(r-p.1) ≤ E-p.2) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, s⁻¹ * E + s⁻¹ ≤ M ∧ PanelPresent (affineField A K s) k E}.Countable := by
  have h := positiveIncrement_panelCollisions_countable_on_logSlab_of_drift A K hA hK ha hell
    hKnonneg hAs hKs k j₀ hc drift
  apply (h.image Real.exp).mono
  rintro s ⟨hs,E,hM,hpres⟩
  have hs' : 0 < s := hs
  let e := s⁻¹ * E + s⁻¹
  refine ⟨Real.log s, ⟨(Real.log s,e), ⟨?_, hM⟩,rfl⟩, Real.exp_log hs'⟩
  change Real.exp (-Real.log s) ∈ Ioi 0 ∧
    PanelPresent (affineField K A (Real.exp (-Real.log s))) k (e-Real.exp (-Real.log s))
  rw [Real.exp_neg, Real.exp_log hs']
  simp only [e, add_sub_cancel_right]
  exact ⟨inv_pos.mpr hs', fun j => (present_reciprocal_affine A K hA hK (k j) hs'.ne' E).mp (hpres j)⟩

/-- A positive local drift on each bounded window gives countability for all energies. -/
theorem positiveIncrement_panelCollisions_countable_of_drift {ι : Type*} [Fintype ι] (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hKnonneg : RealElliptic K 0)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (k : ι → Phase) (j₀ : ι)
    (drift : ∀ M > 0, ∃ c > 0, ∀ r E : ℝ, 0 < r → r ≤ E → E ≤ M →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (r,E), p.1 ≤ r →
        PanelPresent (affineField K A p.1) k (p.2-p.1) →
        c/r*(r-p.1) ≤ E-p.2) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, PanelPresent (affineField A K s) k E}.Countable := by
  let S (n : ℕ) := {s ∈ Ioi (0 : ℝ) | ∃ E, s⁻¹ * E + s⁻¹ ≤ (n : ℝ) + 1 ∧
    PanelPresent (affineField A K s) k E}
  have hS (n : ℕ) : (S n).Countable := by
    obtain ⟨c,hc,hd⟩ := drift (n+1) (by positivity)
    exact positiveIncrement_panelCollisions_countable_below_of_drift A K hA hK ha hell hKnonneg hAs hKs k j₀ hc hd
  apply (countable_iUnion hS).mono
  rintro s ⟨hs,E,hE⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (s⁻¹ * E + s⁻¹)
  exact mem_iUnion.mpr ⟨n,hs,E,by linarith only [hn],hE⟩

/-- The two-fibre comparison is the two-entry case of the phase-panel theorem. -/
theorem positiveIncrement_collisions_countable_of_drift (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hKnonneg : RealElliptic K 0)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    (k₀ k₁ : Phase)
    (drift : ∀ M > 0, ∃ c > 0, ∀ r E : ℝ, 0 < r → r ≤ E → E ≤ M →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (r,E), p.1 ≤ r →
        Present (affineField K A p.1) k₀ (p.2-p.1) → Present (affineField K A p.1) k₁ (p.2-p.1) →
        c/r*(r-p.1) ≤ E-p.2) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, Present (affineField A K s) k₀ E ∧
      Present (affineField A K s) k₁ E}.Countable := by
  let k : Fin 2 → Phase := ![k₀,k₁]
  have hk (F : Field) (E : ℝ) : PanelPresent F k E ↔ Present F k₀ E ∧ Present F k₁ E := by
    simp [PanelPresent, Fin.forall_fin_two, k]
  have d (M : ℝ) (hM : M > 0) := drift M hM
  have hp := positiveIncrement_panelCollisions_countable_of_drift A K hA hK ha hell hKnonneg hAs hKs k 0
    (fun M hM => by
      obtain ⟨c,hc,hd⟩ := d M hM
      refine ⟨c,hc,fun r E hr hEr hEM => ?_⟩
      filter_upwards [hd r E hr hEr hEM] with p hp hpr hpanel
      have h := (hk _ _).mp hpanel
      exact hp hpr h.1 h.2)
  simpa only [hk] using hp

end PeriodicAcoustic
