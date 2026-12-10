import PeriodicAcoustic.AxialLogCollisions
import PeriodicAcoustic.AxialSquareGap
import PeriodicAcoustic.DescendingCollisionPropagation
import PeriodicAcoustic.PhysicalCollisionPersistence

/-! The branch-free countability argument on the positive half of the
single-entry axial-stiffness path. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- Countable common periodic and antiperiodic fibre energies along the
positive axial adjustment, from a local rescaled drift estimate. -/
theorem positiveAxialAdjustment_collisions_countable_of_drift (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (j : Fin 3)
    (drift : ∀ k : Phase, ∃ C > 0, ∀ (r μ δ : ℝ), 0 < r → r ≤ μ → 0 < δ →
      (∀ n : Index, δ ≤ |momentum k n j ^ 2 - μ|) → ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r →
        Present (affineField (axialStiffnessField j) A p.1) k (p.2-p.1) →
        (δ/C)/r*(r-p.1) ≤ μ-p.2) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, Present (affineField A (axialStiffnessField j) s) 0 E ∧
      Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.Countable := by
  let K := axialStiffnessField j
  let hK := axialStiffnessField_bounded j
  let k := axialComparisonPhase j
  let δ := Real.pi ^ 2 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C₀, hC₀, hd₀⟩ := drift 0
  obtain ⟨C₁, hC₁, hd₁⟩ := drift k
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  let c := (δ/C)/2
  have hc : 0 < c := by dsimp [c]; positivity
  let S := logAxialCollisions A j
  have hS := logAxialCollisions_isClosed A hA ha hell j
  have hSR (q : ℝ × ℝ) (hq : q ∈ S) := nonneg_logAxial_raw_energy A hA ha hell j hq
  have hSpos (q : ℝ × ℝ) (hq : q ∈ S) : 0 ≤ q.2 := by
    linarith only [hSR q hq, Real.exp_pos (-q.1)]
  have hsym' (r : ℝ) (x : Cell) (i l : Fin 3) : affineField K A r x i l = affineField K A r x l i := by
    dsimp only [affineField, K]
    rw [axialStiffnessField_symmetric j x i l, hsym x i l]
  have hlog : (Prod.fst '' S).Countable := by
    apply countable_projection_of_uniform_collision_drop hS hSpos hc
    intro t e ht
    have htS := collisionCondensation_subset hS ht
    let r := Real.exp (-t)
    have hr : 0 < r := Real.exp_pos _
    have hEr : 0 ≤ e-r := hSR (t,e) htS
    have hcond : (r,e-r) ∈ collisionCondensation (rawAxialCollisions A j) := axialLogChart_condensation A j ht
    have hadm : ∀ᶠ r' : ℝ in 𝓝 r, ∃ b > 0, RealElliptic (affineField K A r') b := by
      filter_upwards [lt_mem_nhds hr] with z hz
      exact ⟨z*a, mul_pos hz ha, rescaledAxialField_elliptic A hell hz.le j⟩
    have hrank : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,e), p.1 ≤ r →
        Present (affineField K A p.1) 0 (p.2-p.1) → Present (affineField K A p.1) k (p.2-p.1) →
          (δ/C)/r*(r-p.1) ≤ e-p.2 := by
      have hh (d : ℝ) (hd : 0 < d) (hdC : d ≤ C) (z : ℝ) (hz : z ≤ r) :
          (δ/C)/r*(r-z) ≤ (δ/d)/r*(r-z) := by
        have hq := div_le_div_of_nonneg_left hδ.le hd hdC
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq hr.le) (sub_nonneg.mpr hz)
      rcases one_axialSquareValues_uniform_gap e with hg | hg
      · have h₀ (n : Index) : δ ≤ |momentum 0 n j ^ 2 - e| := hg _ (axialSquareValues_mem 0 j n)
        filter_upwards [hd₀ r e δ hr (sub_nonneg.mp hEr) hδ h₀] with p hp hpr hP _
        exact (hh C₀ hC₀ (le_max_left _ _) p.1 hpr).trans (hp hpr hP)
      · have h₁ (n : Index) : δ ≤ |momentum k n j ^ 2 - e| := by
          apply hg
          simpa [k, axialComparisonPhase] using axialSquareValues_mem k j n
        filter_upwards [hd₁ r e δ hr (sub_nonneg.mp hEr) hδ h₁] with p hp hpr _ hP
        exact (hh C₁ hC₁ (le_max_right _ _) p.1 hpr).trans (hp hpr hP)
    let ψ (p : ℝ × ℝ) := (p.1,p.1+p.2)
    have hψ : Continuous ψ := by fun_prop
    have hψr : ψ (r,e-r) = (r,e) := by
      refine Prod.ext rfl ?_
      change r+(e-r) = e
      ring
    have hNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,e-r), p.1 ≤ r →
        Present (affineField K A p.1) 0 p.2 → Present (affineField K A p.1) k p.2 →
          (δ/C)/r*(r-p.1) ≤ e-(p.1+p.2) := by
      have hc' : Tendsto ψ (𝓝 (r,e-r)) (𝓝 (r,e)) := hψr ▸ hψ.continuousAt.tendsto
      simpa only [ψ, add_sub_cancel_left] using hc'.eventually hrank
    have hRaw := affine_two_phase_collision_persists_joint K A hK hA 0 k hcond
      (fun p hp => hp.2) hEr hadm (Eventually.of_forall hsym') hNear
    let ρ (s : ℝ) := Real.exp (-s)
    have hρ : Continuous ρ := Real.continuous_exp.comp continuous_neg
    have hNearS := hρ.continuousAt.tendsto.eventually hRaw
    have hHalf : ∀ᶠ s in 𝓝 t, r/2 < ρ s :=
      hρ.continuousAt.tendsto.eventually (lt_mem_nhds (half_lt_self hr))
    filter_upwards [nhdsWithin_le_nhds hNearS, nhdsWithin_le_nhds hHalf, self_mem_nhdsWithin] with s hs hhalf hts
    obtain ⟨E, hnear, he₀, he₁⟩ := hs
    have hts' : t < s := hts
    have hpr : ρ s ≤ r := Real.exp_le_exp.mpr (neg_le_neg hts'.le)
    have hsdrift := hnear hpr he₀ he₁
    let f := ρ s + E
    have hEq : f - Real.exp (-s) = E := by dsimp [f, ρ]; ring
    refine ⟨f, ?_, ?_⟩
    · change ρ s ∈ Ioi 0 ∧ Present (affineField K A (ρ s)) 0 (f-Real.exp (-s)) ∧
        Present (affineField K A (ρ s)) k (f-Real.exp (-s))
      rw [hEq]
      exact ⟨Real.exp_pos _, he₀, he₁⟩
    · have hstep := mul_le_mul_of_nonneg_left (logAxial_step_le t s hts'.le hhalf.le) hc.le
      have hcalc : c * (2 * ((r - ρ s) / r)) = (δ/C)/r*(r-ρ s) := by dsimp only [c]; ring
      change c * (s-t) ≤ c * (2 * ((r-ρ s)/r)) at hstep
      rw [hcalc] at hstep
      change f ≤ e - c * (s-t)
      linarith only [hsdrift, hstep]
  apply (hlog.image Real.exp).mono
  rintro s ⟨hs, E, h₀, h₁⟩
  have hs' : 0 < s := hs
  refine ⟨Real.log s, ?_, Real.exp_log hs'⟩
  let f := s⁻¹ * E + s⁻¹
  refine ⟨(Real.log s, f), ?_, rfl⟩
  change Real.exp (-Real.log s) ∈ Ioi 0 ∧ Present (affineField K A (Real.exp (-Real.log s))) 0
    (f - Real.exp (-Real.log s)) ∧ Present (affineField K A (Real.exp (-Real.log s))) k (f - Real.exp (-Real.log s))
  rw [Real.exp_neg, Real.exp_log hs']
  simp only [f, add_sub_cancel_right]
  exact ⟨inv_pos.mpr hs', (present_reciprocal_affine A K hA hK 0 hs'.ne' E).mp h₀,
    (present_reciprocal_affine A K hA hK k hs'.ne' E).mp h₁⟩

/-- Positive single-entry axial adjustment has only countably many
periodic/antiperiodic collisions. -/
theorem positiveAxialAdjustment_collisions_countable (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (j : Fin 3) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, Present (affineField A (axialStiffnessField j) s) 0 E ∧
      Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.Countable :=
  positiveAxialAdjustment_collisions_countable_of_drift A hA hsym ha hell j
    (fun k => axial_rescaled_local_collision_drift A hA hsym ha hell k j)

end PeriodicAcoustic
