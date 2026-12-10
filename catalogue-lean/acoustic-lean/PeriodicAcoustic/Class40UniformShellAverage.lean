import PeriodicAcoustic.Class40HighEnergyShellAverage

/-! A common ellipticity floor and quadratic cap give one high-energy
phase-selection cutoff for an entire family of transverse matrices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class39 Class43

private theorem volume_transverseShellPair_le_high_of_radius_bounds
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a E L lo hi : ℝ} (ha : 0 < a) (hE : 0 < E) (hL : 0 ≤ L)
    (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic C z)
    (w : TransversePhase) (hlo : 0 < lo)
    (h₁ : lo ≤ Real.sqrt (transverseQuadratic C w))
    (h₂ : Real.sqrt (transverseQuadratic C w) ≤ hi)
    (hcut : 2*(L+(hi/2+L/lo)^2) ≤ E) :
    volume (transverseShellPair C E L w) ≤ ENNReal.ofReal (4*L^2/(a*lo*Real.sqrt (E/2))) := by
  have hquad : 0 < transverseQuadratic C w := Real.sqrt_pos.mp (hlo.trans_le h₁)
  obtain ⟨hC,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos C hCsym ha hell
  obtain ⟨_,hdetlo⟩ := transverseQuadratic_floor_diagonal_det C hCsym ha hell
  have haDet : a ≤ Real.sqrt C.det := (Real.le_sqrt ha.le hdet.le).mpr hdetlo
  let r := Real.sqrt (transverseQuadratic C w)
  have hr : 0 < r := hlo.trans_le h₁
  have hrad : r/2+L/r ≤ hi/2+L/lo := add_le_add
    (div_le_div_of_nonneg_right h₂ (by norm_num)) (div_le_div_of_nonneg_left hL hlo h₁)
  have hrnon : 0 ≤ r/2+L/r := by positivity
  have hcut' : 2*(L+(r/2+L/r)^2) ≤ E :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hrnon hrad 2)) (by norm_num)).trans hcut
  refine (volume_transverseShellPair_le_high C hCsym hC hdet hE hL w hquad hcut').trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul haDet h₁ hlo.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 1200000 in
/-- The high-energy phase threshold can be chosen simultaneously for all
matrices in an elliptically bounded family. The summed coefficient mass
is held fixed, as happens for a compact range of transverse scalings. -/
theorem eventually_uniform_exists_phase_shellCoefficientMass_lt_high_energy
    {ι : Type*} (C : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j k, C i j k = C i k j)
    {a A p L : ℝ} (ha : 0 < a) (hp : 0 < p) (hL : 0 ≤ L)
    (hell : ∀ i (z : TransversePhase), a*(z 0^2+z 1^2) ≤ transverseQuadratic (C i) z)
    (hcap : ∀ i (z : TransversePhase), transverseQuadratic (C i) z ≤ A*(z 0^2+z 1^2))
    (c : TransverseIndex → ℝ) (hc : ∀ q, 0 ≤ c q) (hcs : Summable c) (hcz : c 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ E : ℝ in atTop, ∀ i, ∃ b ∈ transversePhaseBox p,
      shellCoefficientMass (C i) p E L c b < ENNReal.ofReal ε := by
  let w := transverseLatticeShift p
  let z (q : TransverseIndex) : TransversePhase := fun j => (q j : ℝ)
  let lo (q : TransverseIndex) := p*Real.sqrt a*transverseEdgeLength (z q)
  let hi (q : TransverseIndex) := Real.sqrt (A*((w q) 0^2+(w q) 1^2))
  let D := 4*L*Real.sqrt (2*L)/(a*(p*Real.sqrt a))
  let cut (q : TransverseIndex) := max 1 (2*(L+(hi q/2+L/lo q)^2))
  let H (E : ℝ) (q : TransverseIndex) := 4*L^2/(a*lo q*Real.sqrt (E/2))
  let g (E : ℝ) (q : TransverseIndex) := if cut q ≤ E then min D (H E q) else D
  let f (E : ℝ) (q : TransverseIndex) := c q*g E q
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hLo₀ (q : TransverseIndex) : 0 ≤ lo q := by
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hLo (q : TransverseIndex) (hq : q ≠ 0) : 0 < lo q := by
    have hz : z q ≠ 0 := by
      intro hzq
      apply hq
      funext j
      have h : (q j : ℝ) = 0 := congrFun hzq j
      exact_mod_cast h
    exact mul_pos (by positivity) (transverseEdgeLength_pos_iff.mpr hz)
  have hLoBound (i : ι) (q : TransverseIndex) : lo q ≤ Real.sqrt (transverseQuadratic (C i) (w q)) :=
    scaled_displacement_sqrt_quadratic_lower (C i) ha hp (hell i) (z q)
  have hHiBound (i : ι) (q : TransverseIndex) : Real.sqrt (transverseQuadratic (C i) (w q)) ≤ hi q :=
    Real.sqrt_le_sqrt (hcap i (w q))
  have hV (i : ι) (E : ℝ) {q : TransverseIndex} (hq : q ≠ 0) :
      volume (transverseShellPair (C i) E L (w q)) ≤ ENNReal.ofReal D := by
    have hdet := (transverseQuadratic_floor_diagonal_det (C i) (hCsym i) ha (hell i)).2
    have hdet₀ := (sq_pos_of_pos ha).trans_le hdet
    have haDet : a ≤ Real.sqrt (C i).det := (Real.le_sqrt ha.le hdet₀.le).mpr hdet
    refine (volume_transverseShellPair_lattice_le (C i) (hCsym i) ha hp hL (hell i) E hq).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4*L*Real.sqrt (2*L)/(Real.sqrt (C i).det*(p*Real.sqrt a)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (transverseReciprocalWeight_le_one q) (by positivity)
      _ ≤ D := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right haDet (by positivity))
  have hg (E : ℝ) (q : TransverseIndex) : 0 ≤ g E q ∧ g E q ≤ D := by
    have hH₀ : 0 ≤ H E q := div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg ha.le (hLo₀ q)) (Real.sqrt_nonneg _))
    unfold g
    split_ifs
    · exact ⟨le_min hD hH₀,min_le_left _ _⟩
    · exact ⟨hD,le_rfl⟩
  have hf (E : ℝ) (q : TransverseIndex) : 0 ≤ f E q := mul_nonneg (hc q) (hg E q).1
  have hmajor (E : ℝ) (q : TransverseIndex) : f E q ≤ D*c q := by
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (hg E q).2 (hc q)
  have hsqrt : Tendsto (fun E : ℝ => Real.sqrt (E/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  have hpoint (q : TransverseIndex) : Tendsto (fun E => f E q) atTop (𝓝 0) := by
    have hH : Tendsto (fun E : ℝ => H E q) atTop (𝓝 0) := by
      simpa only [H,div_div] using
        (tendsto_const_nhds.div_atTop hsqrt :
          Tendsto (fun E : ℝ => (4*L^2/(a*lo q))/Real.sqrt (E/2)) atTop (𝓝 0))
    have hmin : Tendsto (fun E => min D (H E q)) atTop (𝓝 0) := by
      simpa only [min_eq_right hD] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => D) atTop (𝓝 D)).min hH
    have hglim : Tendsto (fun E => g E q) atTop (𝓝 0) := hmin.congr'
      ((eventually_ge_atTop (cut q)).mono fun E hE => by simp only [g,ite_eq_left hE])
    simpa only [f,mul_zero] using tendsto_const_nhds.mul hglim
  have hlim : Tendsto (fun E : ℝ => ∑' q, f E q) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hcs.mul_left D) hpoint
      (Eventually.of_forall fun E q => by rw [Real.norm_of_nonneg (hf E q)]; exact hmajor E q)
  have hbound (i : ι) (E : ℝ) :
      (∫⁻ b in transversePhaseBox p, shellCoefficientMass (C i) p E L c b) ≤
        ENNReal.ofReal (∑' q, f E q) := by
    refine (lintegral_shellCoefficientMass_le_pairVolumes (C i) hp E L c).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (hf E)
      (Summable.of_nonneg_of_le (hf E) (hmajor E) (hcs.mul_left D))]
    apply ENNReal.tsum_le_tsum
    intro q
    by_cases hq : q = 0
    · simp only [hq,hcz,ENNReal.ofReal_zero,zero_mul,f,le_rfl]
    have hv := hV i E hq
    have hG : volume (transverseShellPair (C i) E L (w q)) ≤ ENNReal.ofReal (g E q) := by
      by_cases hE : cut q ≤ E
      · rw [show g E q = min D (H E q) from ite_eq_left hE,ENNReal.ofReal_min]
        refine le_min hv ?_
        exact volume_transverseShellPair_le_high_of_radius_bounds (C i) (hCsym i) ha
          ((by norm_num : (0:ℝ) < 1).trans_le ((le_max_left _ _).trans hE)) hL (hell i)
          (w q) (hLo q hq) (hLoBound i q) (hHiBound i q) ((le_max_right _ _).trans hE)
      · rwa [show g E q = D from ite_eq_right hE]
    rw [show f E q = c q*g E q by rfl,ENNReal.ofReal_mul (hc q)]
    gcongr
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε*p^2 by positivity))] with E hE
  intro i
  apply exists_phase_of_shellCoefficientMass_average_lt
  rw [transversePhaseBox_volume hp.le,← ENNReal.ofReal_mul hε.le]
  exact (hbound i E).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε*p^2)).mpr hE)

end PeriodicAcoustic.Class40
