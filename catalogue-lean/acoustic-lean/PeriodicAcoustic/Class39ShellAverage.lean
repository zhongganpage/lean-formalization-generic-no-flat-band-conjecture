import PeriodicAcoustic.Class39ShellMultiplicity
import PeriodicAcoustic.Class39WeightedCoefficientTail

/-! The phase-averaged shell count is bounded by the zero-displacement
mass and the reciprocal-weighted mass at nonzero displacements. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal Topology

namespace PeriodicAcoustic.Class39

open Class37 Class38 Class43

/-- The overlap with zero displacement is the single closed shell. Its
area bound is uniform in the energy, including thresholds below zero. -/
theorem volume_transverseShellPair_zero_le (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i) (hC : 0 < C 0 0) (hdet : 0 < C.det)
    (E : ℝ) {L : ℝ} (hL : 0 < L) :
    volume (transverseShellPair C E L 0) ≤ ENNReal.ofReal (3*Real.pi*L/Real.sqrt C.det) := by
  let B := transverseEllipse C (E+L)
  let A := transverseEllipse C (E-2*L)
  have hsub : transverseShellPair C E L 0 ⊆ B \ A := by
    intro x hx
    have h := abs_le.mp hx.1
    exact ⟨by change transverseQuadratic C x ≤ E+L; linarith,
      by change ¬transverseQuadratic C x ≤ E-2*L; linarith⟩
  have hAB : A ⊆ B := by
    intro x hx
    exact (show transverseQuadratic C x ≤ E-2*L from hx).trans (by linarith)
  have hA : MeasurableSet A := transverseEllipse_measurable _ _
  have hAfin : volume A ≠ ∞ := by
    exact (transverseEllipse_volume C hCsym hC hdet (E-2*L)) ▸ ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff hAB hA.nullMeasurableSet hAfin]
  dsimp only [A,B]
  rw [transverseEllipse_volume C hCsym hC hdet,transverseEllipse_volume C hCsym hC hdet,
    ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_div,← mul_sub]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hm : max (E+L) 0 ≤ max (E-2*L) 0+3*L := by
    apply max_le
    · linarith only [le_max_left (E-2*L) 0]
    · positivity
  calc
    _ ≤ Real.pi*(3*L) := mul_le_mul_of_nonneg_left (by linarith only [hm]) Real.pi_pos.le
    _ = _ := by ring

theorem transverseReciprocalWeight_le_one (q : TransverseIndex) : transverseReciprocalWeight q ≤ 1 := by
  by_cases hq : q = 0
  · rw [hq,transverseReciprocalWeight_zero]
    exact zero_le_one
  have h : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra! h
    apply hq
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hAbs (j : ℤ) (hj : j ≠ 0) : (1 : ℝ) ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |j| from Int.add_one_le_iff.mpr (abs_pos.mpr hj))
  have hLength : 1 ≤ transverseEdgeLength (fun i => (q i : ℝ)) := by
    unfold transverseEdgeLength
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    rcases h with h | h
    · have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) (hAbs _ h) 2
      rw [one_pow,sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_right (sq_nonneg _))
    · have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) (hAbs _ h) 2
      rw [one_pow,sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
  unfold transverseReciprocalWeight
  simpa only [inv_one] using inv_anti₀ (by norm_num : 0 < (1 : ℝ)) hLength

/-- A nonzero integer displacement gives the predicted reciprocal upper
bound for the volume of the unfolded overlap. -/
theorem volume_transverseShellPair_lattice_le (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i) {a p L : ℝ} (ha : 0 < a) (hp : 0 < p) (hL : 0 ≤ L)
    (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic C z)
    (E : ℝ) {q : TransverseIndex} (hq : q ≠ 0) :
    volume (transverseShellPair C E L (transverseLatticeShift p q)) ≤
      ENNReal.ofReal ((4*L*Real.sqrt (2*L)/(Real.sqrt C.det*(p*Real.sqrt a)))*transverseReciprocalWeight q) := by
  obtain ⟨hC,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos C hCsym ha hell
  let z : TransversePhase := fun i => (q i : ℝ)
  have hz : z ≠ 0 := by
    intro hz'
    apply hq
    funext i
    have hi : (q i : ℝ) = 0 := congrFun hz' i
    exact_mod_cast hi
  have hlen : 0 < transverseEdgeLength z := transverseEdgeLength_pos_iff.mpr hz
  have hlo := scaled_displacement_sqrt_quadratic_lower C ha hp hell z
  have hw : transverseLatticeShift p q = p • z := rfl
  have hquad : 0 < transverseQuadratic C (transverseLatticeShift p q) := by
    rw [hw]
    exact Real.sqrt_pos.mp ((by positivity : 0 < p*Real.sqrt a*transverseEdgeLength z).trans_le hlo)
  refine (volume_transverseShellPair_le C hCsym hC hdet E hL _ hquad).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (4*L*Real.sqrt (2*L)/(Real.sqrt C.det*(p*Real.sqrt a)))*(transverseEdgeLength z)⁻¹
  rw [← div_eq_mul_inv,div_div,← mul_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [hw]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg C.det)

/-- Uniform-in-energy upper bound for the phase integral of the exact
coefficient multiplicity. -/
theorem lintegral_shellCoefficientMass_le_reciprocal (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i) {a p L : ℝ} (ha : 0 < a) (hp : 0 < p) (hL : 0 < L)
    (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic C z)
    (E : ℝ) (c : TransverseIndex → ℝ) (hc : ∀ q, 0 ≤ c q) (hcs : Summable c) :
    let C₀ := 3*Real.pi*L/Real.sqrt C.det
    let C₁ := 4*L*Real.sqrt (2*L)/(Real.sqrt C.det*(p*Real.sqrt a))
    (∫⁻ b in transversePhaseBox p, shellCoefficientMass C p E L c b) ≤
      ENNReal.ofReal (C₀*c 0+C₁*(∑' q, transverseReciprocalWeight q*c q)) := by
  classical
  dsimp only
  let C₀ := 3*Real.pi*L/Real.sqrt C.det
  let C₁ := 4*L*Real.sqrt (2*L)/(Real.sqrt C.det*(p*Real.sqrt a))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let z (q : TransverseIndex) := if q = 0 then C₀*c 0 else 0
  let w (q : TransverseIndex) := transverseReciprocalWeight q*c q
  have hw (q : TransverseIndex) : 0 ≤ w q := mul_nonneg (transverseReciprocalWeight_nonneg q) (hc q)
  have hws : Summable w := Summable.of_nonneg_of_le hw
    (fun q => by simpa only [w,one_mul] using mul_le_mul_of_nonneg_right (transverseReciprocalWeight_le_one q) (hc q)) hcs
  have hz (q : TransverseIndex) : 0 ≤ z q := by
    dsimp only [z]
    split_ifs
    · exact mul_nonneg hC₀ (hc 0)
    · exact le_rfl
  have hzs : Summable z := summable_of_ne_finset_zero (s := {0}) fun q hq => by
    simp only [Finset.mem_singleton] at hq
    exact ite_eq_right hq
  have hzsum : (∑' q : TransverseIndex, z q) = C₀*c 0 := by
    simp [z]
  obtain ⟨hC,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos C hCsym ha hell
  refine (lintegral_shellCoefficientMass_le_pairVolumes C hp E L c).trans ?_
  calc
    _ ≤ ∑' q : TransverseIndex, ENNReal.ofReal (z q+C₁*w q) := by
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases hq : q = 0
      · subst q
        have hh := volume_transverseShellPair_zero_le C hCsym hC hdet E hL
        rw [show transverseLatticeShift p 0 = 0 by
          funext i
          simp only [transverseLatticeShift,Pi.zero_apply,Int.cast_zero,mul_zero]]
        simp only [z,ite_true,w,transverseReciprocalWeight_zero,zero_mul,mul_zero,add_zero]
        rw [mul_comm C₀,ENNReal.ofReal_mul (hc 0)]
        gcongr
      · have hh := volume_transverseShellPair_lattice_le C hCsym ha hp hL.le hell E hq
        simp only [z,hq,ite_false,zero_add,w]
        rw [show C₁*(transverseReciprocalWeight q*c q) = c q*(C₁*transverseReciprocalWeight q) by ring,
          ENNReal.ofReal_mul (hc q)]
        gcongr
    _ = ENNReal.ofReal (C₀*c 0+C₁*(∑' q, w q)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => add_nonneg (hz q) (mul_nonneg hC₁ (hw q)))
        (hzs.add (hws.mul_left C₁)),hzs.tsum_add (hws.mul_left C₁),hzsum,tsum_mul_left]

/-- Some point in a positive-volume phase box has mass below `ε` whenever
the total mass is smaller than `ε` times the volume of the box. -/
theorem exists_phase_of_shellCoefficientMass_average_lt (C : Matrix (Fin 2) (Fin 2) ℝ)
    (p E L : ℝ) (c : TransverseIndex → ℝ) (ε : ℝ≥0∞)
    (h : (∫⁻ b in transversePhaseBox p, shellCoefficientMass C p E L c b) < ε * volume (transversePhaseBox p)) :
    ∃ b ∈ transversePhaseBox p, shellCoefficientMass C p E L c b < ε := by
  by_contra! hn
  have hh := setLIntegral_mono (μ := volume) (f := fun _ : TransversePhase => ε)
    (g := shellCoefficientMass C p E L c) (shellCoefficientMass_measurable C p E L c) hn
  rw [setLIntegral_const] at hh
  exact (not_le_of_gt h) hh

/-- Coefficientwise convergence with a uniform finite Parseval mass makes
the physical shell pair mass small at some phase at each energy. -/
theorem eventually_exists_phase_shellCoefficientMass_lt {κ : Type*} (l : Filter κ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a p L : ℝ} (ha : 0 < a) (hp : 0 < p) (hL : 0 < L)
    (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic C z)
    (c : κ → TransverseIndex → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hc : ∀ j q, 0 ≤ c j q) (hcs : ∀ j, Summable (c j))
    (hmass : ∀ j, (∑' q, c j q) ≤ H) (hpoint : ∀ q, Tendsto (fun j => c j q) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ E, ∃ b ∈ transversePhaseBox p, shellCoefficientMass C p E L (c j) b < ENNReal.ofReal ε := by
  let C₀ := 3*Real.pi*L/Real.sqrt C.det
  let C₁ := 4*L*Real.sqrt (2*L)/(Real.sqrt C.det*(p*Real.sqrt a))
  have hlim := tendsto_transverseReciprocal_average_bound_of_uniform_mass l c hH hc hcs hmass hpoint C₀ C₁
  filter_upwards [hlim.eventually (Iio_mem_nhds (show 0 < ε*p^2 by positivity))] with j hj
  intro E
  apply exists_phase_of_shellCoefficientMass_average_lt
  rw [transversePhaseBox_volume hp.le,← ENNReal.ofReal_mul hε.le]
  exact (lintegral_shellCoefficientMass_le_reciprocal C hCsym ha hp hL hell E (c j) (hc j) (hcs j)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε*p^2)).mpr hj)

end PeriodicAcoustic.Class39
