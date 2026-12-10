import PeriodicAcoustic.Class39ShellAverage
import Mathlib.Analysis.Normed.Group.Tannery

/-! At high energy a fixed nonzero translated transverse shell makes
vanishing contact. Summable coefficient masses preserve this limit after
averaging over the whole phase cell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class39 Class43

/-- The unfolded overlap at a fixed nonzero displacement decays with
the inverse square root of the energy above the explicit geometric cutoff. -/
theorem volume_transverseShellPair_le_high (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {E L : ℝ} (hE : 0 < E) (hL : 0 ≤ L) (w : TransversePhase)
    (hw : 0 < transverseQuadratic M w)
    (hcut : 2*(L+(Real.sqrt (transverseQuadratic M w)/2+L/Real.sqrt (transverseQuadratic M w))^2) ≤ E) :
    volume (transverseShellPair M E L w) ≤
      ENNReal.ofReal (4*L^2/(Real.sqrt M.det*Real.sqrt (transverseQuadratic M w)*Real.sqrt (E/2))) := by
  rw [volume_transverseShellPair_eq_axis M hMsym hM hdet E L w hw]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt M.det)⁻¹ *
        ENNReal.ofReal (4*L^2/(Real.sqrt (transverseQuadratic M w)*Real.sqrt (E/2))) := by
      gcongr
      exact volume_axisAnnularOverlap_le_high (Real.sqrt_pos.2 hw) hL hE hcut
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      congr 1
      ring

/-- Fixed displacement shell area converges to zero as energy grows. -/
theorem tendsto_volume_transverseShellPair_atTop (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {L : ℝ} (hL : 0 ≤ L) (w : TransversePhase) (hw : 0 < transverseQuadratic M w) :
    Tendsto (fun E : ℝ => volume (transverseShellPair M E L w)) atTop (𝓝 0) := by
  let r := Real.sqrt (transverseQuadratic M w)
  let a := 4*L^2/(Real.sqrt M.det*r)
  have hsqrt : Tendsto (fun E : ℝ => Real.sqrt (E/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  have h0 : Tendsto (fun E : ℝ => a/Real.sqrt (E/2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hup : Tendsto (fun E : ℝ => ENNReal.ofReal (a/Real.sqrt (E/2))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop (2*(L+(r/2+L/r)^2))] with E hE hcut
  refine (volume_transverseShellPair_le_high M hMsym hM hdet hE hL w hw hcut).trans_eq ?_
  simp only [a,r,div_div]

private theorem transverseQuadratic_latticeShift_pos (C : Matrix (Fin 2) (Fin 2) ℝ)
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    {q : TransverseIndex} (hq : q ≠ 0) :
    0 < transverseQuadratic C (transverseLatticeShift p q) := by
  let z : TransversePhase := fun i => (q i : ℝ)
  have hz : z ≠ 0 := by
    intro he
    apply hq
    funext i
    have hh : (q i : ℝ) = 0 := congrFun he i
    exact_mod_cast hh
  have hlen := transverseEdgeLength_pos_iff.mpr hz
  have h := scaled_displacement_sqrt_quadratic_lower C ha hp hell z
  exact Real.sqrt_pos.mp ((show 0 < p*Real.sqrt a*transverseEdgeLength z by positivity).trans_le h)

/-- Each nonzero term tends to zero, and the Class 39 reciprocal
estimate gives a summable energy-independent majorant. -/
theorem tendsto_tsum_weighted_transverseShellPair_atTop
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a p L : ℝ} (ha : 0 < a) (hp : 0 < p) (hL : 0 ≤ L)
    (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic C z)
    (c : TransverseIndex → ℝ) (hc : ∀ q, 0 ≤ c q) (hcs : Summable c) (hcz : c 0 = 0) :
    Tendsto (fun E : ℝ => ∑' q : TransverseIndex,
      ENNReal.ofReal (c q)*volume (transverseShellPair C E L (transverseLatticeShift p q))) atTop (𝓝 0) := by
  obtain ⟨hC,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos C hCsym ha hell
  let D := 4*L*Real.sqrt (2*L)/(Real.sqrt C.det*(p*Real.sqrt a))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let V (E : ℝ) (q : TransverseIndex) := volume (transverseShellPair C E L (transverseLatticeShift p q))
  let f (E : ℝ) (q : TransverseIndex) := c q*(V E q).toReal
  have hV (E : ℝ) {q : TransverseIndex} (hq : q ≠ 0) : V E q ≤ ENNReal.ofReal D := by
    refine (volume_transverseShellPair_lattice_le C hCsym ha hp hL hell E hq).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (transverseReciprocalWeight_le_one q) hD
    simpa only [mul_one,D] using hh
  have hf (E : ℝ) (q : TransverseIndex) : 0 ≤ f E q := mul_nonneg (hc q) ENNReal.toReal_nonneg
  have hmajor (E : ℝ) (q : TransverseIndex) : f E q ≤ D*c q := by
    by_cases hq : q = 0
    · simp only [hq,hcz,f,zero_mul,mul_zero,le_rfl]
    · unfold f
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hD (hV E hq)) (hc q)
  have hpoint (q : TransverseIndex) : Tendsto (fun E => f E q) atTop (𝓝 0) := by
    by_cases hq : q = 0
    · simp only [hq,hcz,f,zero_mul]
      exact tendsto_const_nhds
    · have h := tendsto_volume_transverseShellPair_atTop C hCsym hC hdet hL (transverseLatticeShift p q)
        (transverseQuadratic_latticeShift_pos C ha hp hell hq)
      have hReal : Tendsto (fun E => (V E q).toReal) atTop (𝓝 0) := by
        simpa only [V,ENNReal.toReal_zero,Function.comp_def] using
          (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).tendsto.comp h
      simpa only [f,mul_zero] using tendsto_const_nhds.mul hReal
  have hRealSum : Tendsto (fun E : ℝ => ∑' q, f E q) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hcs.mul_left D) hpoint
      (Eventually.of_forall fun E q => by rw [Real.norm_of_nonneg (hf E q)]; exact hmajor E q)
  have hEq (E : ℝ) :
      ENNReal.ofReal (∑' q, f E q) = ∑' q : TransverseIndex, ENNReal.ofReal (c q)*V E q := by
    rw [ENNReal.ofReal_tsum_of_nonneg (hf E) (Summable.of_nonneg_of_le (hf E) (hmajor E) (hcs.mul_left D))]
    apply tsum_congr
    intro q
    by_cases hq : q = 0
    · simp only [hq,hcz,f,zero_mul,ENNReal.ofReal_zero]
    · unfold f
      rw [ENNReal.ofReal_mul (hc q),ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV E hq))]
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRealSum
  simpa only [V,hEq,Function.comp_def,ENNReal.ofReal_zero] using hh

/-- At fixed summable coefficient mass with vanishing transverse mean,
the entire phase average converges to zero as energy tends to infinity. -/
theorem tendsto_lintegral_shellCoefficientMass_atTop
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a p L : ℝ} (ha : 0 < a) (hp : 0 < p) (hL : 0 ≤ L)
    (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic C z)
    (c : TransverseIndex → ℝ) (hc : ∀ q, 0 ≤ c q) (hcs : Summable c) (hcz : c 0 = 0) :
    Tendsto (fun E : ℝ => ∫⁻ b in transversePhaseBox p, shellCoefficientMass C p E L c b) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tsum_weighted_transverseShellPair_atTop C hCsym ha hp hL hell c hc hcs hcz)
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun E => lintegral_shellCoefficientMass_le_pairVolumes C hp E L c)

/-- A phase with arbitrarily small shell mass exists for every energy
sufficiently high, with the shell width fixed throughout. -/
theorem eventually_exists_phase_shellCoefficientMass_lt_high_energy
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a p L : ℝ} (ha : 0 < a) (hp : 0 < p) (hL : 0 ≤ L)
    (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic C z)
    (c : TransverseIndex → ℝ) (hc : ∀ q, 0 ≤ c q) (hcs : Summable c) (hcz : c 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ E : ℝ in atTop, ∃ b ∈ transversePhaseBox p, shellCoefficientMass C p E L c b < ENNReal.ofReal ε := by
  have hvol : 0 < ENNReal.ofReal ε * volume (transversePhaseBox p) := by
    rw [transversePhaseBox_volume hp.le,← ENNReal.ofReal_mul hε.le]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [(tendsto_lintegral_shellCoefficientMass_atTop C hCsym ha hp hL hell c hc hcs hcz).eventually
    (gt_mem_nhds hvol)] with E hE
  exact exists_phase_of_shellCoefficientMass_average_lt C p E L c _ hE

end PeriodicAcoustic.Class40
