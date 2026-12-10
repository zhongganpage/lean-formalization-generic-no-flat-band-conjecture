import PeriodicAcoustic.Class40HighEnergyShellCompression
import PeriodicAcoustic.Class39ShellMatrixMassBound

/-! The high-energy overlap bound is uniform in all displacements with
a common positive minimum elliptic length. Consequently the axial
trace may have a varying transverse spectrum with a common Parseval bound. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal Topology

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A positive minimum displacement length gives a uniform bound of
order one over the square root of energy, including arbitrarily long
displacements. -/
theorem volume_shellPair_le_high_of_length_floor
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a E L lo : ℝ} (ha : 0 < a) (hE : 0 < E) (hL : 0 ≤ L) (hlo : 0 < lo)
    (hell : ∀ w : TransversePhase, a*(w 0^2+w 1^2) ≤ transverseQuadratic C w)
    (w : TransversePhase) (hlen : lo ≤ Real.sqrt (transverseQuadratic C w))
    (hcut : 4*(L+2*(L/lo)^2) ≤ E) :
    volume (transverseShellPair C E L w) ≤ ENNReal.ofReal
      ((4*L^2/(a*lo)+4*L*Real.sqrt (2*L)/a)/Real.sqrt (E/2)) := by
  let r := Real.sqrt (transverseQuadratic C w)
  let s := Real.sqrt (E/2)
  let d := Real.sqrt C.det
  have hr : 0 < r := hlo.trans_le hlen
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s^2 = E/2 := Real.sq_sqrt (by positivity)
  have hw : 0 < transverseQuadratic C w := Real.sqrt_pos.mp hr
  obtain ⟨hC,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos C hCsym ha hell
  have hd : a ≤ d := (Real.le_sqrt ha.le hdet.le).mpr
    (transverseQuadratic_floor_diagonal_det C hCsym ha hell).2
  change _ ≤ ENNReal.ofReal ((4*L^2/(a*lo)+4*L*Real.sqrt (2*L)/a)/s)
  by_cases hrs : r ≤ s
  · have hrad : r/2+L/r ≤ s/2+L/lo :=
      add_le_add (div_le_div_of_nonneg_right hrs (by norm_num))
        (div_le_div_of_nonneg_left hL hlo hlen)
    have hquad : (r/2+L/r)^2 ≤ s^2/2+2*(L/lo)^2 := by
      refine (pow_le_pow_left₀ (by positivity : 0 ≤ r/2+L/r) hrad 2).trans ?_
      nlinarith only [sq_nonneg (s/2-L/lo)]
    have hcut' : 2*(L+(r/2+L/r)^2) ≤ E := by
      rw [hss] at hquad
      linarith only [hquad,hcut]
    refine (volume_transverseShellPair_le_high C hCsym hC hdet hE hL w hw hcut').trans ?_
    apply ENNReal.ofReal_le_ofReal
    change 4*L^2/(d*r*s) ≤ _
    calc
      _ ≤ 4*L^2/(a*lo*s) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul hd hlen hlo.le (ha.le.trans hd)) hs.le)
      _ = (4*L^2/(a*lo))/s := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs.le
  · refine (volume_transverseShellPair_le C hCsym hC hdet E hL w hw).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change 4*L*Real.sqrt (2*L)/(d*r) ≤ _
    calc
      _ ≤ 4*L*Real.sqrt (2*L)/(a*s) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hd (le_of_not_ge hrs) hs.le (ha.le.trans hd))
      _ = (4*L*Real.sqrt (2*L)/a)/s := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hs.le

private theorem latticeShift_ellipticLength_ge
    (C : Matrix (Fin 2) (Fin 2) ℝ) {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hell : ∀ w : TransversePhase, a*(w 0^2+w 1^2) ≤ transverseQuadratic C w)
    {q : TransverseIndex} (hq : q ≠ 0) :
    p*Real.sqrt a ≤ Real.sqrt (transverseQuadratic C (transverseLatticeShift p q)) := by
  let z : TransversePhase := fun i => (q i : ℝ)
  have hne : z ≠ 0 := by
    intro h
    apply hq
    funext i
    have hi : (q i : ℝ) = 0 := congrFun h i
    exact_mod_cast hi
  have hl : 0 < transverseEdgeLength z := transverseEdgeLength_pos_iff.mpr hne
  have hu : (transverseEdgeLength z)⁻¹ ≤ (1 : ℝ) := transverseReciprocalWeight_le_one q
  have hL : 1 ≤ transverseEdgeLength z := by
    have h := (mul_le_mul_of_nonneg_right hu hl.le)
    rwa [inv_mul_cancel₀ hl.ne',one_mul] at h
  have h₁ : p*Real.sqrt a ≤ p*Real.sqrt a*transverseEdgeLength z := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (show 0 ≤ p*Real.sqrt a by positivity)
  exact h₁.trans (scaled_displacement_sqrt_quadratic_lower C ha hp hell z)

/-- Only a bound on the total mass of the profile's transverse
coefficients is used, so they may change with the profile and energy. -/
theorem lintegral_shellCoefficientMass_le_high_of_mass_cap
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a p E L M : ℝ} (ha : 0 < a) (hp : 0 < p) (hE : 0 < E) (hL : 0 ≤ L)
    (hell : ∀ w : TransversePhase, a*(w 0^2+w 1^2) ≤ transverseQuadratic C w)
    (c : TransverseIndex → ℝ) (hc : ∀ q, 0 ≤ c q) (hcs : Summable c)
    (hcz : c 0 = 0) (hM : (∑' q, c q) ≤ M) :
    let lo := p*Real.sqrt a
    4*(L+2*(L/lo)^2) ≤ E →
    (∫⁻ b in transversePhaseBox p, shellCoefficientMass C p E L c b) ≤ ENNReal.ofReal
      (M*((4*L^2/(a*lo)+4*L*Real.sqrt (2*L)/a)/Real.sqrt (E/2))) := by
  dsimp only
  intro hcut
  let lo := p*Real.sqrt a
  let K := (4*L^2/(a*lo)+4*L*Real.sqrt (2*L)/a)/Real.sqrt (E/2)
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  change _ ≤ ENNReal.ofReal (M*K)
  refine (lintegral_shellCoefficientMass_le_pairVolumes C hp E L c).trans ?_
  calc
    _ ≤ ∑' q : TransverseIndex, ENNReal.ofReal (c q*K) := by
      apply ENNReal.tsum_le_tsum
      intro q
      rw [ENNReal.ofReal_mul (hc q)]
      by_cases hq : q = 0
      · simp only [hq,hcz,ENNReal.ofReal_zero,zero_mul,le_rfl]
      · exact mul_le_mul_of_nonneg_left (volume_shellPair_le_high_of_length_floor C hCsym ha hE hL hlo
          hell _ (latticeShift_ellipticLength_ge C ha hp hell hq) hcut) zero_le
    _ = ENNReal.ofReal ((∑' q, c q)*K) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (hc q) hK)
        (hcs.mul_right K),tsum_mul_right]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM hK)

/-- A phase with small coefficient mass can be selected outside any
additional bad set that occupies at most half the phase box. -/
theorem exists_phase_lt_outside_of_half_average
    {p : ℝ} (hp : 0 < p) (g : TransversePhase → ℝ≥0∞) (hg : Measurable g)
    (ε : ℝ≥0∞) (B : Set TransversePhase)
    (hB : volume B ≤ ENNReal.ofReal (p^2/2))
    (h : (∫⁻ b in transversePhaseBox p, g b) < ε*ENNReal.ofReal (p^2/2)) :
    ∃ b ∈ transversePhaseBox p, b ∉ B ∧ g b < ε := by
  let P := transversePhaseBox p
  let v := ENNReal.ofReal (p^2/2)
  have hv : v+v = volume P := by
    rw [transversePhaseBox_volume hp.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hsub : P ⊆ B ∪ (P \ B) := fun b hb => by
    by_cases ht : b ∈ B
    · exact Or.inl ht
    · exact Or.inr ⟨hb,ht⟩
  have hvol : v ≤ volume (P \ B) := by
    by_contra! hh
    have htop : v ≠ ∞ := ENNReal.ofReal_ne_top
    have hsum : volume P ≤ volume B+volume (P \ B) :=
      (measure_mono (μ := volume) hsub).trans (measure_union_le B (P \ B))
    have hlt : volume B+volume (P \ B) < v+v :=
      ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top htop hB) hB hh
    exact (hlt.trans_eq hv).not_ge hsum
  by_contra! hn
  have hpoint : ∀ b ∈ P \ B, ε ≤ g b :=
    fun b hb => hn b hb.1 hb.2
  have hi := setLIntegral_mono (μ := volume) (f := fun _ : TransversePhase => ε) (g := g) hg hpoint
  rw [setLIntegral_const] at hi
  have hmono : (∫⁻ b in P \ B, g b) ≤ ∫⁻ b in P, g b :=
    lintegral_mono_set sdiff_subset
  exact h.not_ge ((mul_le_mul_of_nonneg_left hvol zero_le).trans (hi.trans hmono))

/-- At each sufficiently high energy one phase clears the physical
finite-trace shell compression of each member of a uniformly bounded
zero-mean family. A prescribed additional half-volume bad set may
depend on both the energy and the member of the family. -/
theorem eventually_uniform_omittedShellCompression_lt_of_transverse_mass_cap
    {ι : Type*} (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L δ M : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (N : ℕ) (rows : Finset ℤ) (z : ℂ) (d U : ι → Cell → ℝ)
    (hd : ∀ i, Continuous (d i)) (hU : ∀ i, Continuous (U i))
    (hd₀ : ∀ i (n : ℤ), axialProfileCoeff (d i) (Fin.cases n 0) = 0)
    (hU₀ : ∀ i (n : ℤ), axialProfileCoeff (U i) (Fin.cases n 0) = 0)
    (hMass : ∀ i, (∑' q, shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z (d i) (U i)) q) ≤ M) :
    ∀ᶠ E : ℝ in atTop, ∀ i (B : Set TransversePhase),
      volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        let χ := constantFiniteHopShellProjection C E L b 0 rows
        let K := finiteOmittedAxialMatrix N rows
          (class39OmittedBlocks z (axialProfileMultiplier (d i) (hd i)) (axialProfileMultiplier (U i) (hU i)))
        ‖χ.comp (K.comp χ)‖ < δ := by
  let p := 2*Real.pi
  let lo := p*Real.sqrt a
  let K := 4*L^2/(a*lo)+4*L*Real.sqrt (2*L)/a
  have hp : 0 < p := by dsimp only [p]; positivity
  have hcut : ∀ᶠ E : ℝ in atTop, 4*(L+2*(L/lo)^2) ≤ E := eventually_ge_atTop _
  have hSqrt : Tendsto (fun E : ℝ => Real.sqrt (E/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ) < 2)).mpr tendsto_id)
  have hDecay : Tendsto (fun E : ℝ => M*(K/Real.sqrt (E/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hSqrt)
  have hLimit : 0 < δ^2*(p^2/2) := by positivity
  filter_upwards [hcut,eventually_gt_atTop (0 : ℝ),hDecay.eventually (gt_mem_nhds hLimit)] with E hE hE₀ hSmall
  intro i B hB
  let c := shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z (d i) (U i))
  have hcs := omittedShellMatrixCoefficientMass_hasSum N z (d i) (U i) (hd i) (hU i) rows
  have hsmall : (∫⁻ b in transversePhaseBox p, shellCoefficientMass C p E L c b) <
      ENNReal.ofReal (δ^2)*ENNReal.ofReal (p^2/2) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ δ^2)]
    refine (lintegral_shellCoefficientMass_le_high_of_mass_cap C hCsym ha hp hE₀ hL hell c
      (shellMatrixCoefficientMass_nonneg rows _) hcs.summable
      (omittedShellMatrix_mass_zero_transverse N rows z (d i) (U i) (hd i) (hU i) (hd₀ i) (hU₀ i))
      (hMass i) hE).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hLimit).mpr hSmall
  obtain ⟨b,hb,hBout,hMass'⟩ := exists_phase_lt_outside_of_half_average
    hp (shellCoefficientMass C p E L c) (shellCoefficientMass_measurable C p E L c)
    (ENNReal.ofReal (δ^2)) B hB hsmall
  refine ⟨b,hb,hBout,?_⟩
  let shell := freeTransverseShell_finite C ha hp hell E L b
  have hphys := constantZeroSlope_omittedShellMatrix_le_shellCoefficientMass C E L b N rows
    shell.toFinset z (d i) (U i) (hd i) (hU i) (fun n => shell.mem_toFinset)
  have ht := (ENNReal.ofReal_lt_ofReal_iff (show 0 < δ^2 by positivity)).mp (hphys.trans_lt hMass')
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ht

end PeriodicAcoustic.Class42
