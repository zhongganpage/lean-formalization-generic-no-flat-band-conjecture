import PeriodicAcoustic.Class42UniformHighEnergyShell
import PeriodicAcoustic.Class40IrrationalShellClearing

/-! Shifted free shells have a common high-energy phase bound on an
irrational finite axial trace. The transverse Fourier mass can vary
freely subject to its summable total budget. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal Topology

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem exists_positive_int_shift_distance (x : ℝ)
    (hn : ∀ q : ℤ, (q : ℝ)+x ≠ 0) :
    ∃ d > (0:ℝ), ∀ q : ℤ, d ≤ |(q : ℝ)+x| := by
  let m := ⌊-x⌋
  have hmle : (m : ℝ) ≤ -x := Int.floor_le _
  have hmlt : -x < (m : ℝ)+1 := Int.lt_floor_add_one _
  have hmstrict : (m : ℝ)+x < 0 := lt_of_le_of_ne (by linarith only [hmle]) (hn m)
  let d := min (-((m : ℝ)+x)) ((m : ℝ)+1+x)
  have hd : 0 < d := lt_min (by linarith only [hmstrict]) (by linarith only [hmlt])
  refine ⟨d,hd,fun q => ?_⟩
  by_cases hq : q ≤ m
  · have hh : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hq
    rw [abs_of_nonpos (by linarith only [hh,hmstrict])]
    exact (min_le_left _ _).trans (by linarith only [hh])
  · have hh : (m : ℝ)+1 ≤ (q : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr (lt_of_not_ge hq)
    rw [abs_of_nonneg (by linarith only [hh,hmlt])]
    exact (min_le_right _ _).trans (by linarith only [hh])

/-- A fixed finite set of nonzero irrational axial lags has a positive
separation from transverse integer cancellation, uniform over every
transverse label. -/
theorem exists_uniform_irrational_edgeLength_floor
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) :
    ∃ d > (0:ℝ), ∀ e ∈ D, ∀ q : TransverseIndex,
      d ≤ transverseEdgeLength (transverseEdgeDisplacement c (e.2-e.1) q) := by
  obtain ⟨k,hk⟩ := hc
  have hD' (e : D) : ∃ d > (0:ℝ), ∀ q : TransverseIndex,
      d ≤ transverseEdgeLength (transverseEdgeDisplacement c (e.1.2-e.1.1) q) := by
    let j := e.1.2-e.1.1
    have hj : j ≠ 0 := sub_ne_zero.mpr (hD e.1 e.2).symm
    have hd (m : ℤ) : (m : ℝ)+(j : ℝ)*c k ≠ 0 := by
      intro h
      apply hk.ne_rational (-m) j
      apply (eq_div_iff (by exact_mod_cast hj : (j:ℝ) ≠ 0)).mpr
      push_cast
      linarith only [h]
    obtain ⟨d,hdpos,hq⟩ := exists_positive_int_shift_distance ((j : ℝ)*c k) hd
    refine ⟨d,hdpos,fun q => (hq (q k)).trans ?_⟩
    let w := transverseEdgeDisplacement c j q
    change |w k| ≤ Real.sqrt (w 0^2+w 1^2)
    apply Real.abs_le_sqrt
    fin_cases k
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  choose a ha ha' using hD'
  by_cases hD₀ : D.Nonempty
  · let _ : Nonempty D := ⟨⟨hD₀.choose,hD₀.choose_spec⟩⟩
    obtain ⟨e,_,he⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    exact ⟨a e,ha e,fun e' he' q => (he ⟨e',he'⟩ (Finset.mem_univ _)).trans (ha' ⟨e',he'⟩ q)⟩
  · exact ⟨1,zero_lt_one,fun e he => (hD₀ ⟨e,he⟩).elim⟩

/-- Both endpoints of a transverse hop are retained in their own
shifted axial row. -/
def shiftedRowPairPhases (C : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (c : TransversePhase) (e : ℤ × ℤ) (q m : TransverseIndex) : Set TransversePhase :=
  {b | m ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c e.1) ∧
    m+q ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c e.2)}

theorem shiftedRowPairPhases_eq_preimage (C : Matrix (Fin 2) (Fin 2) ℝ)
    (E L : ℝ) (c : TransversePhase) (e : ℤ × ℤ) (q m : TransverseIndex) :
    shiftedRowPairPhases C E L c e q m =
      (fun b => b+((2*Real.pi*(e.1 : ℝ)) • c+transverseLatticeShift (2*Real.pi) m)) ⁻¹'
      transverseShellPair C E L ((2*Real.pi) • transverseEdgeDisplacement c (e.2-e.1) q) := by
  ext b
  change (|freeTransverseEnergy C (2*Real.pi) (shiftedTransversePhase b c e.1) m-E| ≤ L ∧
    |freeTransverseEnergy C (2*Real.pi) (shiftedTransversePhase b c e.2) (m+q)-E| ≤ L) ↔ _
  simp only [freeTransverseEnergy,mem_preimage,transverseShellPair,mem_ofPred]
  rw [← add_assoc,← shiftedTransversePhase_eq_add_smul]
  have h : shiftedTransversePhase b c e.1 + transverseLatticeShift (2*Real.pi) m +
      (2*Real.pi) • transverseEdgeDisplacement c (e.2-e.1) q =
      shiftedTransversePhase b c e.2 + transverseLatticeShift (2*Real.pi) (m+q) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,shiftedTransversePhase,
      transverseLatticeShift,transverseEdgeDisplacement,Int.cast_add,Int.cast_sub]
    ring
  rw [h]

private theorem shiftedRowPairPhases_measurable (C : Matrix (Fin 2) (Fin 2) ℝ)
    (E L : ℝ) (c : TransversePhase) (e : ℤ × ℤ) (q m : TransverseIndex) :
    MeasurableSet (shiftedRowPairPhases C E L c e q m) := by
  rw [shiftedRowPairPhases_eq_preimage]
  exact (transverseShellPair_measurable C E L _).preimage (continuous_id.add continuous_const).measurable

/-- Averaging a single shifted edge retains every source-label
multiplicity, with the volume of its one unfolded overlap as a bound. -/
theorem lintegral_shiftedRowPair_weight_le (C : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (c : TransversePhase) (e : ℤ × ℤ) (q : TransverseIndex) (w : ℝ≥0∞) :
    (∫⁻ b in transversePhaseBox (2*Real.pi), ∑' m : TransverseIndex,
      (shiftedRowPairPhases C E L c e q m).indicator (fun _ => w) b) ≤
      w*volume (transverseShellPair C E L ((2*Real.pi) • transverseEdgeDisplacement c (e.2-e.1) q)) := by
  let p := 2*Real.pi
  let s := (p*(e.1 : ℝ)) • c
  let K := transverseShellPair C E L (p • transverseEdgeDisplacement c (e.2-e.1) q)
  let A (m : TransverseIndex) := shiftedRowPairPhases C E L c e q m
  have hp : 0 < p := by dsimp only [p]; positivity
  have hA (m : TransverseIndex) : MeasurableSet (A m) := shiftedRowPairPhases_measurable C E L c e q m
  have hm (m : TransverseIndex) : AEMeasurable ((A m).indicator (fun _ => w))
      (volume.restrict (transversePhaseBox p)) :=
    (measurable_const.indicator (hA m)).aemeasurable
  change (∫⁻ b in transversePhaseBox p, ∑' m, (A m).indicator (fun _ => w) b) ≤ w*volume K
  rw [lintegral_tsum hm]
  simp_rw [lintegral_indicator_const (hA _),Measure.restrict_apply (hA _),← inter_comm (transversePhaseBox p)]
  rw [ENNReal.tsum_mul_left]
  gcongr
  simp only [A,shiftedRowPairPhases_eq_preimage]
  exact transversePeriodizedSet_tsum_volume_le hp s (transverseShellPair_measurable C E L _)

/-- Sum of retained transverse coefficient mass for each ordered
shifted axial edge, with every source and target pair counted. -/
def shiftedRowCoefficientMass (C : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (c : TransversePhase) (D : Finset (ℤ × ℤ)) (f : (ℤ × ℤ) → TransverseIndex → ℝ)
    (b : TransversePhase) : ℝ≥0∞ :=
  ∑ e ∈ D, ∑' q : TransverseIndex, ∑' m : TransverseIndex,
    (shiftedRowPairPhases C E L c e q m).indicator (fun _ => ENNReal.ofReal (f e q)) b

private theorem shiftedRowCoefficientMass_measurable (C : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (c : TransversePhase) (D : Finset (ℤ × ℤ)) (f : (ℤ × ℤ) → TransverseIndex → ℝ) :
    Measurable (shiftedRowCoefficientMass C E L c D f) :=
  Finset.measurable_sum _ fun e _ => Measurable.tsum fun q => Measurable.tsum fun m =>
    measurable_const.indicator (shiftedRowPairPhases_measurable C E L c e q m)

/-- A common cap on total transverse masses along each ordered
irrational edge gives one high-energy threshold over the whole family. -/
theorem eventually_uniform_shiftedRowCoefficientMass_lt_outside
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L M ε : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hε : 0 < ε)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) :
    ∀ᶠ E : ℝ in atTop,
      ∀ f : (ℤ × ℤ) → TransverseIndex → ℝ, (∀ e ∈ D, ∀ q, 0 ≤ f e q) →
      (∀ e ∈ D, Summable (f e)) → (∀ e ∈ D, (∑' q, f e q) ≤ M) →
      ∀ B : Set TransversePhase, volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
        ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
          shiftedRowCoefficientMass C E L c D f b < ENNReal.ofReal ε := by
  obtain ⟨d,hd,hlen⟩ := exists_uniform_irrational_edgeLength_floor c hc D hD
  let p := 2*Real.pi
  let lo := p*Real.sqrt a*d
  let K := 4*L^2/(a*lo)+4*L*Real.sqrt (2*L)/a
  have hp : 0 < p := by dsimp only [p]; positivity
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcut : ∀ᶠ E : ℝ in atTop, 4*(L+2*(L/lo)^2) ≤ E := eventually_ge_atTop _
  have hSqrt : Tendsto (fun E : ℝ => Real.sqrt (E/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ) < 2)).mpr tendsto_id)
  have hDecay : Tendsto (fun E : ℝ => (D.card : ℝ)*(M*(K/Real.sqrt (E/2)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hSqrt))
  have hLimit : 0 < ε*(p^2/2) := by positivity
  filter_upwards [hcut,eventually_gt_atTop (0 : ℝ),hDecay.eventually (gt_mem_nhds hLimit)] with E hcutE hE hsmall
  intro f hf hfs hM B hB
  let k := K/Real.sqrt (E/2)
  have hk : 0 ≤ k := div_nonneg hK (Real.sqrt_nonneg _)
  have hEdge (e : ℤ × ℤ) (he : e ∈ D) :
      (∫⁻ b in transversePhaseBox p, ∑' q : TransverseIndex, ∑' m : TransverseIndex,
        (shiftedRowPairPhases C E L c e q m).indicator (fun _ => ENNReal.ofReal (f e q)) b) ≤
      ENNReal.ofReal (M*k) := by
    rw [lintegral_tsum (fun q => (Measurable.tsum (fun m => measurable_const.indicator
      (shiftedRowPairPhases_measurable C E L c e q m))).aemeasurable)]
    calc
      _ ≤ ∑' q : TransverseIndex, ENNReal.ofReal (f e q)*volume
          (transverseShellPair C E L (p • transverseEdgeDisplacement c (e.2-e.1) q)) :=
        ENNReal.tsum_le_tsum fun q => lintegral_shiftedRowPair_weight_le C E L c e q _
      _ ≤ ∑' q : TransverseIndex, ENNReal.ofReal (f e q*k) := by
        apply ENNReal.tsum_le_tsum
        intro q
        rw [ENNReal.ofReal_mul (hf e he q)]
        apply mul_le_mul_of_nonneg_left _ zero_le
        have hw : lo ≤ Real.sqrt (transverseQuadratic C (p • transverseEdgeDisplacement c (e.2-e.1) q)) :=
          (mul_le_mul_of_nonneg_left (hlen e he q) (by positivity : 0 ≤ p*Real.sqrt a)).trans
            (scaled_displacement_sqrt_quadratic_lower C ha hp hell _)
        exact volume_shellPair_le_high_of_length_floor C hCsym ha hE hL hlo hell _ hw hcutE
      _ = ENNReal.ofReal ((∑' q, f e q)*k) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (hf e he q) hk) ((hfs e he).mul_right k),
          tsum_mul_right]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hM e he) hk)
  apply exists_phase_lt_outside_of_half_average hp _ (shiftedRowCoefficientMass_measurable C E L c D f)
    (ENNReal.ofReal ε) B hB
  rw [← ENNReal.ofReal_mul hε.le]
  unfold shiftedRowCoefficientMass
  rw [lintegral_finsetSum D (fun e _ => (Measurable.tsum (fun q => Measurable.tsum (fun m =>
    measurable_const.indicator (shiftedRowPairPhases_measurable C E L c e q m)))))]
  by_cases hD₀ : D.Nonempty
  · have hM₀ : 0 ≤ M := (tsum_nonneg (hf hD₀.choose hD₀.choose_spec)).trans (hM _ hD₀.choose_spec)
    refine (Finset.sum_le_sum hEdge).trans_lt ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hM₀ hk),Finset.sum_const,nsmul_eq_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff hLimit).mpr hsmall
  · have he : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD₀
    rw [he,Finset.sum_empty]
    exact ENNReal.ofReal_pos.mpr hLimit

end PeriodicAcoustic.Class42
