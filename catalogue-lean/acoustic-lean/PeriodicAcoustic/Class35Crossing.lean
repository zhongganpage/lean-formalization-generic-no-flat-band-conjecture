import PeriodicAcoustic.Class43StationaryBottom
import PeriodicAcoustic.PointwiseArrayEllipticity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof

/-! Signed crossings for the stationary single-harmonic argument. -/

noncomputable section

open ContinuousLinearMap Filter Function Set UnitAddTorus
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class35

open Class43
attribute [local instance] circleHaarMeasureSpace

/-- Transverse omission forces every vector of the physical weak kernel to
have zero axial mean, regardless of the energy. -/
theorem axialMeanGraph_eq_zero_of_transverse_omission (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c))
    (hGsym : ∀ y i j, G y i j = G y j i) (E : ℝ)
    (homit : ¬ TransversePresent G b E) (u : formGraph 0)
    (hu : formPencil (stationaryField α G c) hA E (linkedPhase b c 0) u = 0) :
    passiveMeanGraph {0} 0 u = 0 := by
  let v := passiveMeanGraph {0} 0 u
  change v = 0
  by_contra! hne
  have hv : formPencil (stationaryField α G c) hA E (linkedPhase b c 0) v = 0 := by
    rw [show v = passiveMeanGraph {0} 0 u from rfl,
      stationaryField_formPencil_axialMean_reduce α G b c hGsym hA E, hu, map_zero]
  apply homit
  apply (stationary_axialMean_iff_transverse α G b c E).mp
  refine ⟨v, hne, passiveMeanGraph_idempotent {0} 0 u, fun w _ => ?_⟩
  have hp := inner_formPencil_physical (stationaryField α G c) hA E (linkedPhase b c 0) w v
  rw [hv, inner_zero_right, ← chart_apply, ← chart_apply] at hp
  simpa only [zero_apply, one_apply_eq_self,
    inner_zero_right, add_zero] using sub_eq_zero.mp hp.symm

/-- Opposite definite signs on two spanning subspaces give injectivity
when the mixed pairings vanish in both directions. -/
theorem injective_of_definite_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →L[ℂ] H) (plus minus : Submodule ℂ H) (hsplit : plus ⊔ minus = ⊤)
    (hpm : ∀ v ∈ plus, ∀ w ∈ minus, inner ℂ v (D w) = 0)
    (hmp : ∀ w ∈ minus, ∀ v ∈ plus, inner ℂ w (D v) = 0)
    (hpos : ∀ v ∈ plus, v ≠ 0 → 0 < (inner ℂ v (D v)).re)
    (hneg : ∀ w ∈ minus, w ≠ 0 → (inner ℂ w (D w)).re < 0) :
    Injective D := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hx0 : D x = 0 := hx
  have hxsum : x ∈ plus ⊔ minus := hsplit.symm ▸ Submodule.mem_top
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hxsum
  have hvD : inner ℂ v (D v) = 0 := by
    have h := congrArg (inner ℂ v) hx0
    simpa only [map_add, inner_add_right, hpm v hv w hw, add_zero, inner_zero_right] using h
  have hwD : inner ℂ w (D w) = 0 := by
    have h := congrArg (inner ℂ w) hx0
    simpa only [map_add, inner_add_right, hmp w hw v hv, zero_add, inner_zero_right] using h
  have hv0 : v = 0 := by
    by_contra! h
    simpa only [hvD, Complex.zero_re, lt_irrefl] using hpos v hv h
  have hw0 : w = 0 := by
    by_contra! h
    simpa only [hwD, Complex.zero_re, lt_irrefl] using hneg w hw h
  rw [hv0, hw0, add_zero]

section SignedCrossing

variable (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (E : ℝ)

local notation "A" => stationaryField α G c
local notation "k" => linkedPhase b c 0
local notation "K" => LinearMap.ker (ContinuousLinearMap.toLinearMap (formPencil A hA E k))
local notation "D" => formPencilCrossingDerivative A hA E k (linkedDirection c)

set_option backward.isDefEq.respectTransparency false in
/-- The signed kernel crossing gives omission throughout a punctured real
phase neighborhood, with the original weak-fibre interpretation. -/
theorem eventually_omitted_of_signed_kernel (hGsym : ∀ y i j, G y i j = G y j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (plus minus : Submodule ℂ K) (hsplit : plus ⊔ minus = ⊤)
    (hpm : ∀ v ∈ plus, ∀ w ∈ minus, inner ℂ v (D w) = 0)
    (hmp : ∀ w ∈ minus, ∀ v ∈ plus, inner ℂ w (D v) = 0)
    (hpos : ∀ v ∈ plus, v ≠ 0 → 0 < (inner ℂ v (D v)).re)
    (hneg : ∀ w ∈ minus, w ≠ 0 → (inner ℂ w (D w)).re < 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ¬ Present A (linkedPhase b c s) E := by
  have hinj : Injective D := @injective_of_definite_split K
    (Submodule.normedAddCommGroup K) (Submodule.innerProductSpace K) D plus minus hsplit hpm hmp hpos hneg
  simpa only [← linkedPhase_eq_add_direction] using eventually_not_present_of_injective_crossingDerivative
    A hA (stationaryField_symmetric α G c hGsym) a ha hell E k (linkedDirection c) hinj

end SignedCrossing

/-- The stationary horizontal coordinates preserve strict material
positivity when the axial profile and transverse block are positive. -/
theorem stationaryField_positive (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (hα : ∀ x, 0 < α x)
    (hG : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) :
    positiveField (stationaryField α G c) := by
  intro x w hw
  let z (j : Fin 2) := w j.succ + c j * w 0
  have hquad :
      (∑ i, ∑ j, stationaryField α G c x i j * (w i * w j)) =
        α x * (w 0)^2 + ∑ i, ∑ j, G (transversePoint x) i j * (z i * z j) := by
    have h₁ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 1 = f 0 := rfl
    have h₂ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 2 = f 1 := rfl
    simp [Fin.sum_univ_three, Fin.sum_univ_two, stationaryField, horizontalLift, h₁, h₂, z]
    ring
  rw [hquad]
  by_cases hz : z = 0
  · have hw₀ : w 0 ≠ 0 := by
      intro hzero
      apply hw
      funext i
      refine Fin.cases hzero (fun j => ?_) i
      have he := congrFun hz j
      simpa [z, hzero] using he
    simp only [hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact mul_pos (hα x) (sq_pos_of_ne_zero hw₀)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (hα x).le (sq_nonneg _)) (hG (transversePoint x) z hz)

/-- An omitted point on a real affine phase line forces the incidence
parameters on that line to be discrete. -/
theorem isDiscrete_presentOn_line_of_omitted (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    (homit : ∃ t₀ : ℝ, ¬ Present A (k+t₀ • d) E) :
    IsDiscrete {t : ℝ | Present A (k+t • d) E} := by
  let p (t : ℝ) : Phase := k+t • d
  let S : Set ℝ := {t | Present A (p t) E}
  have hp (t : ℝ) : AnalyticAt ℝ p t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hlocal (t : ℝ) : ∃ U : Set ℝ, t ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : ℝ → ℂ, AnalyticOnNhd ℝ f U ∧ ∀ u ∈ U, u ∈ S ↔ f u = 0 := by
    obtain ⟨K, hK⟩ := exists_isUnit_fixedExteriorCompression A hA a ha hell E (p t)
    obtain ⟨U, ht, hU, _, f, hfa, htest⟩ := local_det_of_unit_high A hA E (p t) (modeCube K) hK
    have hop := hU.preimage (show Continuous p from continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop t ht
    refine ⟨Metric.ball t ε, Metric.mem_ball_self hε, Metric.isOpen_ball, (convex_ball t ε).isPreconnected,
      f ∘ p, fun u hu => (hfa (p u) (hball hu)).comp (hp u), fun u hu => htest (p u) (hball hu)⟩
  have hinterior : ¬ (interior S).Nonempty := by
    intro h
    have hall := analytic_zero_locus_of_nonempty_interior S hlocal h
    obtain ⟨t, ht⟩ := homit
    exact ht (show t ∈ S by rw [hall]; exact mem_univ t)
  change IsDiscrete S
  apply isDiscrete_iff_nhdsNE.mpr
  intro t _
  obtain ⟨U, htU, hU, _, f, hf, htest⟩ := hlocal t
  rcases (hf t htU).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have hev : ∀ᶠ u in 𝓝 t, u ∈ S := by
      filter_upwards [hU.eventually_mem htU, hz] with u hu hzu
      exact (htest u hu).mpr hzu
    exact False.elim (hinterior ⟨t, mem_interior_iff_mem_nhds.mpr hev⟩)
  · have hcompl : Sᶜ ∈ 𝓝[≠] t := by
      filter_upwards [(hU.eventually_mem htU).filter_mono nhdsWithin_le_nhds, hn] with u hu hnu
      exact fun h => hnu ((htest u hu).mp h)
    apply empty_mem_iff_bot.mp
    have hempty : Sᶜ ∩ S ∈ 𝓝[≠] t ⊓ 𝓟 S :=
      inter_mem (mem_inf_of_left hcompl) (mem_inf_of_right (mem_principal_self S))
    simpa only [compl_inter_self] using hempty

/-- A countable list of real affine lines, each with an omission for the
same energy, admits a common parameter omitting the energy on every line. -/
theorem exists_common_line_parameter_of_omitted {ι : Type*} [Countable ι]
    (A : ι → Field) (hA : ∀ j, BoundedField (A j)) (a : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hell : ∀ j, RealElliptic (A j) (a j))
    (E : ℝ) (k d : ι → Phase) (homit : ∀ j, ∃ t : ℝ, ¬ Present (A j) (k j+t • d j) E) :
    ∃ t : ℝ, ∀ j, ¬ Present (A j) (k j+t • d j) E := by
  let S (j : ι) : Set ℝ := {t | Present (A j) (k j+t • d j) E}
  have hcount : (⋃ j, S j).Countable := Set.countable_iUnion fun j =>
    (HereditarilyLindelofSpace.isLindelof (S j)).countable_of_isDiscrete
      (isDiscrete_presentOn_line_of_omitted (A j) (hA j) (ha j) (hell j) E (k j) (d j) (homit j))
  obtain ⟨t, ht⟩ := (hcount.dense_compl ℝ).nonempty
  exact ⟨t, fun j hj => ht (mem_iUnion.mpr ⟨j, hj⟩)⟩

end PeriodicAcoustic.Class35
