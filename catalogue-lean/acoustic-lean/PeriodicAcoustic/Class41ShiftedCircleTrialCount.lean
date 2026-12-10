import PeriodicAcoustic.Class41ShiftedCircleGraph
import Mathlib.Data.Int.Interval

/-! Weak eigenstates and finite variational counts on the shifted circle graph. -/

noncomputable section

open MeasureTheory UnitAddTorus Set Module
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace PeriodicAcoustic.Class41

open Class37

attribute [local instance] circleHaarMeasureSpace

/-- Presence for the circle pencil in its weak Fourier graph realization. -/
def ShiftedCirclePresent (β κ t : ℝ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B) (E : ℝ) : Prop :=
  ∃ u : ShiftedCircleGraph β, u ≠ 0 ∧ ∀ v,
    shiftedCircleWeakForm κ t V B hV hB v u =
      (E : ℂ) * inner ℂ (shiftedCircleValue β v) (shiftedCircleValue β u)

private theorem shiftedCircleWeakForm_conj {β : ℝ} (κ t : ℝ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B) (u v : ShiftedCircleGraph β) :
    conj (shiftedCircleWeakForm κ t V B hV hB v u) =
      shiftedCircleWeakForm κ t V B hV hB u v := by
  simp only [shiftedCircleWeakForm, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [show inner ℂ (layeredCirclePotential V hV (shiftedCircleValue β u)) (shiftedCircleValue β v) =
    inner ℂ (shiftedCircleValue β u) (layeredCirclePotential V hV (shiftedCircleValue β v)) from
    layeredCirclePotential_symmetric V hV _ _]
  rw [show inner ℂ (layeredCirclePotential B hB (shiftedCircleValue β u)) (shiftedCircleValue β v) =
    inner ℂ (shiftedCircleValue β u) (layeredCirclePotential B hB (shiftedCircleValue β v)) from
    layeredCirclePotential_symmetric B hB _ _]

/-- At a weak eigenvector the residual quadratic form is unchanged on
adding any multiple of that vector. -/
theorem shiftedCircleQuadratic_residual_add_eigenvector {β κ t E : ℝ}
    {V B : UnitAddCircle → ℝ} {hV : Continuous V} {hB : Continuous B}
    {u : ShiftedCircleGraph β}
    (hEigen : ∀ v, shiftedCircleWeakForm κ t V B hV hB v u =
      (E : ℂ) * inner ℂ (shiftedCircleValue β v) (shiftedCircleValue β u))
    (v : ShiftedCircleGraph β) (c : ℂ) :
    shiftedCircleQuadratic κ t V B hV hB (v+c • u) - E*shiftedCircleMass (v+c • u) =
      shiftedCircleQuadratic κ t V B hV hB v - E*shiftedCircleMass v := by
  let R (x y : ShiftedCircleGraph β) := shiftedCircleWeakForm κ t V B hV hB x y -
    (E : ℂ) * inner ℂ (shiftedCircleValue β x) (shiftedCircleValue β y)
  have hsym (x y : ShiftedCircleGraph β) : conj (R x y) = R y x := by
    simp only [R, map_sub, map_mul, Complex.conj_ofReal, shiftedCircleWeakForm_conj, inner_conj_symm]
  have hadd (x y z : ShiftedCircleGraph β) : R (x + c • y) z = R x z + conj c * R y z := by
    simp only [R, shiftedCircleWeakForm, map_add, map_smul, inner_add_left, inner_smul_left]
    ring
  have hadd' (x y z : ShiftedCircleGraph β) : R z (x + c • y) = R z x + c * R z y := by
    simp only [R, shiftedCircleWeakForm, map_add, map_smul, inner_add_right, inner_smul_right]
    ring
  have hz (x : ShiftedCircleGraph β) : R x u = 0 := sub_eq_zero.mpr (hEigen x)
  have hz' (x : ShiftedCircleGraph β) : R u x = 0 := by rw [← hsym, hz, map_zero]
  have hdiag (x : ShiftedCircleGraph β) : (R x x).re =
      shiftedCircleQuadratic κ t V B hV hB x - E*shiftedCircleMass x := by
    simp only [R, shiftedCircleQuadratic, shiftedCircleMass, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  rw [← hdiag, ← hdiag, hadd, hadd', hz, hz', mul_zero, mul_zero, add_zero, add_zero]

private theorem shiftedCircleKinetic_gt_of_low_coeff_zero {β d : ℝ}
    (S : Finset ℤ) (hS : ∀ n ∉ S, d < (2*Real.pi*(n : ℝ)+β)^2)
    {u : ShiftedCircleGraph β} (hu : u ≠ 0)
    (hzero : ∀ n ∈ S, fourierCoeff (shiftedCircleValue β u) n = 0) :
    d * shiftedCircleMass u < ‖shiftedCircleMomentum β u‖^2 := by
  let c (n : ℤ) := fourierCoeff (shiftedCircleValue β u) n
  let e (n : ℤ) := fourierCoeff (shiftedCircleMomentum β u) n
  have he (n : ℤ) : ‖e n‖^2 = (2*Real.pi*(n : ℝ)+β)^2 * ‖c n‖^2 := by
    simp only [e, c, shiftedCircleMomentum_coeff, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hp (n : ℤ) : d * ‖c n‖^2 ≤ ‖e n‖^2 := by
    rw [he n]
    by_cases hn : n ∈ S
    · simp [c, hzero n hn]
    · exact mul_le_mul_of_nonneg_right (hS n hn).le (sq_nonneg _)
  have hnz : ∃ n, c n ≠ 0 := by
    by_contra! hz
    have hval : shiftedCircleValue β u = 0 := by
      apply (fourierBasis : HilbertBasis ℤ ℂ LayeredCircleL2).repr.injective
      apply lp.ext
      funext n
      simpa only [fourierBasis_repr, map_zero, lp.coeFn_zero, Pi.zero_apply, c] using hz n
    exact hu (shiftedCircleValue_injective β (hval.trans (map_zero _).symm))
  obtain ⟨n, hn⟩ := hnz
  have hnS : n ∉ S := fun hm => hn (hzero n hm)
  have hstrict : d * ‖c n‖^2 < ‖e n‖^2 := by
    rw [he n]
    exact mul_lt_mul_of_pos_right (hS n hnS) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hParseval (x : LayeredCircleL2) : HasSum (fun n : ℤ => ‖fourierCoeff x n‖^2) (‖x‖^2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      ((fourierBasis : HilbertBasis ℤ ℂ LayeredCircleL2).repr x)
    simpa only [fourierBasis.repr.norm_map, fourierBasis_repr, ENNReal.toReal_ofNat,
      Real.rpow_two] using h
  have hMass := (hParseval (shiftedCircleValue β u)).mul_left d
  have hKinetic := hParseval (shiftedCircleMomentum β u)
  simpa only [c, e, shiftedCircleMass, hMass.tsum_eq, hKinetic.tsum_eq] using
    (Summable.tsum_lt_tsum hp hstrict hMass.summable hKinetic.summable)

/-- At any energy, a positive kinetic term with bounded lower-order terms
bounds the trial dimension by a finite Fourier cutoff. -/
theorem bddAbove_shiftedCircle_trialDimensions_of_kinetic_lower {β : ℝ}
    (Q : ShiftedCircleGraph β → ℝ) {κ a E : ℝ} (hκ : 0 < κ)
    (hQ : ∀ u, κ * ‖shiftedCircleMomentum β u‖^2 + a * shiftedCircleMass u ≤ Q u) :
    BddAbove (trialDimensions (fun u => Q u ≤ E*shiftedCircleMass u)) := by
  let d := (E-a)/κ
  obtain ⟨m, hm⟩ := exists_nat_gt ((|β| + (max d 0 + 1)) / (2*Real.pi))
  let S := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hS (n : ℤ) (hn : n ∉ S) : d < (2*Real.pi*(n : ℝ)+β)^2 := by
    have hn' : (m : ℝ) < |(n : ℝ)| := by
      apply lt_abs.mpr
      rw [show n ∉ S ↔ ¬ (-(m : ℤ) ≤ n ∧ n ≤ m) from not_congr Finset.mem_Icc] at hn

      by_cases hp : n ≤ m
      · right
        have hlt : n < -(m : ℤ) := lt_of_not_ge (fun h => hn ⟨h, hp⟩)
        exact_mod_cast (lt_neg.mpr hlt)
      · left
        exact_mod_cast (lt_of_not_ge hp)
    have hmul := mul_lt_mul_of_pos_left hn' (show 0 < 2*Real.pi from by positivity)
    have hmul' : (2*Real.pi)*(m : ℝ) < |2*Real.pi*(n : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*Real.pi from by positivity)]
      exact hmul
    have ht := abs_sub_abs_le_abs_sub (2*Real.pi*(n : ℝ)) (-β)
    rw [abs_neg, sub_neg_eq_add] at ht
    have hm' := (div_lt_iff₀ (show 0 < 2*Real.pi from by positivity)).mp hm
    have hmax := le_max_left d 0
    have hzero := le_max_right d 0
    have habs : max d 0 + 1 < |2*Real.pi*(n : ℝ)+β| := by linarith only [hmul', hm', ht]
    rw [← sq_abs (2*Real.pi*(n : ℝ)+β)]
    nlinarith only [habs, hmax, hzero, sq_nonneg (|2*Real.pi*(n : ℝ)+β|-1)]
  refine ⟨S.card, ?_⟩
  rintro _ ⟨U, hFu, hU, rfl⟩
  let f : U →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun u n => fourierBasis.repr (shiftedCircleValue β u) (n : ℤ)
      map_add' := by
        intro u v
        funext n
        simp only [Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := by
        intro c u
        funext n
        simp only [Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
  have hf : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    let u := x-y
    have huf : f u = 0 := by
      funext n
      have h := congrFun hxy n
      change fourierBasis.repr (shiftedCircleValue β x) (n : ℤ) =
        fourierBasis.repr (shiftedCircleValue β y) (n : ℤ) at h
      change fourierBasis.repr (shiftedCircleValue β (↑(x-y) : ShiftedCircleGraph β)) (n : ℤ) = 0
      simp only [Submodule.coe_sub, map_sub, lp.coeFn_sub, Pi.sub_apply, h, sub_self]
    by_contra hu
    have hu' : (u : ShiftedCircleGraph β) ≠ 0 := fun h => hu (Subtype.ext h)
    have hzero (n : ℤ) (hn : n ∈ S) : fourierCoeff (shiftedCircleValue β u) n = 0 := by
      have hh := congrFun huf (⟨n, hn⟩ : S)
      change fourierBasis.repr (shiftedCircleValue β u) n = 0 at hh
      rwa [fourierBasis_repr] at hh
    have hkin := shiftedCircleKinetic_gt_of_low_coeff_zero S hS hu' hzero
    have hstrict := mul_lt_mul_of_pos_left hkin hκ
    have hd : κ * d = E-a := by dsimp [d]; field_simp
    rw [← mul_assoc, hd] at hstrict
    linarith only [hstrict, hQ u, hU u u.property hu']
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hf

/-- Every closed trial cutoff of the actual circle form has finite
dimension. The only sign restriction is on the kinetic coefficient. -/
theorem bddAbove_shiftedCircle_closedTrialDimensions {β κ : ℝ} (hκ : 0 < κ)
    (t E : ℝ) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) :
    BddAbove (trialDimensions (fun u =>
      shiftedCircleQuadratic (β := β) κ t V B hV hB u ≤ E*shiftedCircleMass u)) := by
  let W : C(UnitAddCircle, ℝ) := ⟨V, hV⟩
  let A : C(UnitAddCircle, ℝ) := ⟨B, hB⟩
  have hW (z : UnitAddCircle) : -‖W‖ ≤ V z ∧ V z ≤ ‖W‖ :=
    abs_le.mp (W.norm_coe_le_norm z)
  have hA (z : UnitAddCircle) : -‖A‖ ≤ B z ∧ B z ≤ ‖A‖ :=
    abs_le.mp (A.norm_coe_le_norm z)
  apply bddAbove_shiftedCircle_trialDimensions_of_kinetic_lower _ hκ
    (a := -‖W‖ - |t| * ‖A‖)
  intro u
  obtain ⟨hVlow, _⟩ := layeredCirclePotential_inner_bounds V hV (fun z => (hW z).1)
    (fun z => (hW z).2) (shiftedCircleValue β u)
  obtain ⟨hBlow, hBhigh⟩ := layeredCirclePotential_inner_bounds B hB (fun z => (hA z).1)
    (fun z => (hA z).2) (shiftedCircleValue β u)
  rcases le_total 0 t with ht | ht
  · have h := mul_le_mul_of_nonneg_left hBlow ht
    simp only [shiftedCircleQuadratic, shiftedCircleWeakForm, shiftedCircleMass, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_of_nonneg ht]
    rw [show (inner ℂ (shiftedCircleMomentum β u) (shiftedCircleMomentum β u)).re =
      ‖shiftedCircleMomentum β u‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm]
    nlinarith only [hVlow, h]
  · have h := mul_le_mul_of_nonpos_left hBhigh ht
    simp only [shiftedCircleQuadratic, shiftedCircleWeakForm, shiftedCircleMass, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_of_nonpos ht]
    rw [show (inner ℂ (shiftedCircleMomentum β u) (shiftedCircleMomentum β u)).re =
      ‖shiftedCircleMomentum β u‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm]
    nlinarith only [hVlow, h]

theorem bddAbove_shiftedCircle_strictTrialDimensions {β κ : ℝ} (hκ : 0 < κ)
    (t E : ℝ) (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) :
    BddAbove (trialDimensions (fun u =>
      shiftedCircleQuadratic (β := β) κ t V B hV hB u < E*shiftedCircleMass u)) := by
  apply (bddAbove_shiftedCircle_closedTrialDimensions (β := β) hκ t E V B hV hB).mono
  rintro d ⟨U, hFin, hU, hdim⟩
  exact ⟨U, hFin, fun x hx hn => (hU x hx hn).le, hdim⟩

/-- A physical weak eigenvalue in the window gives a gap in the two
variational counts, including eigenvalues at either endpoint. -/
theorem shiftedCircle_strictTrialCount_lt_closedTrialCount_of_present {β κ t E lo hi : ℝ}
    {V B : UnitAddCircle → ℝ} {hV : Continuous V} {hB : Continuous B}
    (hκ : 0 < κ) (hlo : lo ≤ E) (hhi : E ≤ hi) (hp : ShiftedCirclePresent β κ t V B hV hB E) :
    strictTrialCount (shiftedCircleQuadratic (β := β) κ t V B hV hB) shiftedCircleMass lo <
      closedTrialCount (shiftedCircleQuadratic (β := β) κ t V B hV hB) shiftedCircleMass hi := by
  obtain ⟨u, hu, hEigen⟩ := hp
  exact strictTrialCount_lt_closedTrialCount_of_eigenline _
    _ (shiftedCircleQuadratic_zero κ t V B hV hB) (shiftedCircleMass_zero β)
    hlo hhi shiftedCircleMass_nonneg hu
    (shiftedCircleQuadratic_residual_add_eigenvector hEigen)
    (bddAbove_shiftedCircle_strictTrialDimensions hκ t lo V B hV hB)
    (bddAbove_shiftedCircle_closedTrialDimensions hκ t hi V B hV hB)

end PeriodicAcoustic.Class41