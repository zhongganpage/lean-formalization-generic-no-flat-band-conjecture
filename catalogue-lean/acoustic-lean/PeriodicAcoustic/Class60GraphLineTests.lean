import PeriodicAcoustic.Class60HighEnergy

/-! Physical form-graph line tests imply the finite tests, and a line
test may use any nonzero parallel lattice representative. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

theorem stationarySignedFiniteForm_lower_of_graph_test (A : TrigTensor) (a θ δ : ℝ)
    (h : ∀ u : formGraph 0, δ * ‖formGraphValue 0 u‖ ^ 2 ≤
      stationarySignedFourierForm A a θ (mFourierCoeff (formGraphValue 0 u)))
    (F : Finset Index) (f : Index → ℂ) :
    δ * (∑ n ∈ F, ‖f n‖ ^ 2) ≤ stationarySignedFiniteForm A a θ F f := by
  classical
  let u := ∑ n ∈ F, f n • fourierGraphMode n
  let c := mFourierCoeff (formGraphValue 0 u)
  have hmode (n m : Index) : mFourierCoeff (mFourierBasis (d := Fin 3) m) n =
      if n = m then 1 else 0 := by
    rw [← mFourierBasis_repr, HilbertBasis.repr_self]
    simp [lp.single_apply, Pi.single, Function.update_apply]
  have hcoeff (n : Index) : c n = if n ∈ F then f n else 0 := by
    change mFourierCoeff (formGraphValue 0 u) n = _
    rw [← coefficientCLM_apply]
    simp only [u, map_sum, map_smul, coefficientCLM_apply, fourierGraphMode_value, hmode,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have hmass : fourierSquareMass c = ∑ n ∈ F, ‖f n‖ ^ 2 := by
    unfold fourierSquareMass
    rw [tsum_eq_sum (s := F) (fun n hn => by simp only [hcoeff, ite_eq_right hn, norm_zero]; norm_num)]
    exact Finset.sum_congr rfl fun n hn => by rw [hcoeff, ite_eq_left hn]
  have hQ : stationarySignedFourierForm A a θ c = stationarySignedFiniteForm A a θ F f := by
    rw [stationarySignedFourierForm_eq_finite_of_support A a θ F c
      (fun n hn => by rw [hcoeff, ite_eq_right hn])]
    unfold stationarySignedFiniteForm
    exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => by
      rw [hcoeff n, ite_eq_left hn, hcoeff m, ite_eq_left hm]
  have hu := h u
  change δ * ‖formGraphValue 0 u‖ ^ 2 ≤ stationarySignedFourierForm A a θ c at hu
  rw [← fourierSquareMass_coeff (formGraphValue 0 u), hmass, hQ] at hu
  exact hu

private theorem det_zero_trans {q r s : TransverseLattice} (hr : r ≠ 0)
    (h₁ : transverseDet q r = 0) (h₂ : transverseDet r s = 0) : transverseDet q s = 0 := by
  have h (i : Fin 2) : r i * transverseDet q s = q i * transverseDet r s + s i * transverseDet q r := by
    fin_cases i
    · change r 0 * transverseDet q s = q 0 * transverseDet r s + s 0 * transverseDet q r
      unfold transverseDet
      ring
    · change r 1 * transverseDet q s = q 1 * transverseDet r s + s 1 * transverseDet q r
      unfold transverseDet
      ring
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, r i ≠ 0 := by
    by_contra! hz
    exact hr (funext hz)
  have he := h i
  rw [h₁, h₂, mul_zero, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hi

theorem stationarySignedFiniteForm_line_eq_of_parallel (A : TrigTensor) (a θ : ℝ)
    {q r : TransverseLattice} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : transverseDet q r = 0)
    (F : Finset Index) (f : Index → ℂ) :
    stationarySignedFiniteForm (stationaryLineAverage A q) a θ F f =
      stationarySignedFiniteForm (stationaryLineAverage A r) a θ F f := by
  have hrq : transverseDet r q = 0 := by unfold transverseDet at hqr ⊢; linear_combination -hqr
  have he (s : TransverseLattice) : transverseDet q s = 0 ↔ transverseDet r s = 0 :=
    ⟨det_zero_trans hq hrq, det_zero_trans hr hqr⟩
  apply stationarySignedFiniteForm_congr_entries
  intro n hn m hm
  simp only [stationarySignedFourierEntry, stationaryLineAverage_coefficient, he]

/-- The Class 60 conclusion in physical energy units, using the full
form-graph tests on each tested line. Primitive representatives may be
used in the line hypotheses. -/
theorem exists_stationaryTensor_isUnit_physical_highEnergy_of_graph_tests (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (hα : ∀ x, 0 < A.field x 0 0) (a θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∃ r : TransverseLattice, r ≠ 0 ∧ transverseDet q r = 0 ∧ ∀ u : formGraph 0,
        δ * ‖formGraphValue 0 u‖ ^ 2 ≤ stationarySignedFourierForm (stationaryLineAverage A r)
          a θ (mFourierCoeff (formGraphValue 0 u)))
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ u : formGraph 0, δ * ‖formGraphValue 0 u‖ ^ 2 ≤
        stationarySignedFourierForm A a θ (mFourierCoeff (formGraphValue 0 u))) :
    ∃ E₀ : ℝ, ∀ E ≥ E₀, ∀ β : Fin 2 → ℝ,
      IsUnit (complexFormPencil (stationaryTensor A C hC).field
        (stationaryTensor A C hC).boundedField E (normalizedStationaryPhase a θ β)) := by
  obtain ⟨e₀, he₀⟩ := exists_stationaryTensor_isUnit_highEnergy A C hC hpos hα a θ δ hθ hδ
    (fun q hq hq0 F f => by
      obtain ⟨r, hr, hqr, h⟩ := hline q hq hq0
      rw [stationarySignedFiniteForm_line_eq_of_parallel A a θ hq0 hr hqr]
      exact stationarySignedFiniteForm_lower_of_graph_test (stationaryLineAverage A r) a θ δ h F f)
    (fun h => stationarySignedFiniteForm_lower_of_graph_test A a θ δ (hzero h))
  refine ⟨Class56.physicalScale * e₀, fun E hE β => ?_⟩
  have he : e₀ ≤ E / Class56.physicalScale := (le_div_iff₀ Class56.physicalScale_pos).mpr
    (by rwa [mul_comm])
  have hEq : Class56.physicalScale * (E / Class56.physicalScale) = E := by
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hEq]
  exact he₀ _ he β

end PeriodicAcoustic.Class60
