import PeriodicAcoustic.Class44PhysicalRowAverage

/-! One small phase for a finite collection of physical axial row envelopes. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal Topology

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

/-- Coefficientwise decay and a common summable Fourier budget give one
small compressed phase for every retained row. The cutoff is uniform
over all nonnegative energies and all admissible axial paddings. -/
theorem eventually_exists_layeredPhysicalRowPhase
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L a : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hL : 0 ≤ L) (ha : 0 < a)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {ι R : Type*} [Fintype R] (l : Filter ι)
    (e : ι → R → C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : ∀ j r, SmoothPeriodicScalar (rowTransverseSymbol (e j r)))
    (cap : ι → R → ℤ → ℝ) (hc : ∀ j r n, 0 ≤ cap j r n)
    (h₀ : ∀ j r n x, ‖rowLastSymbol (rowFourierCoefficient (e j r) n) x‖ ≤ cap j r n)
    (h₁ : ∀ j r n x, ‖scalarMomentum 2 (rowLastSymbol (rowFourierCoefficient (e j r) n)) x‖ ≤ cap j r n)
    (mass : ι → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm₀ : ∀ j n, 0 ≤ mass j n) (hcap : ∀ j r n, (cap j r n)^2 ≤ mass j n)
    (hSum : ∀ j, Summable (mass j)) (hMass : ∀ j, (∑' n, mass j n) ≤ C)
    (hvan : ∀ n, Tendsto (fun j => mass j n) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ E ≥ 0, ∀ d ≥ 0, ∀ (hell : RealElliptic
        (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
      E+L < d*(2*Real.pi)^2 →
      ∃ b : ℝ × ℝ, b ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi) ∧
        let S := paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
          hG hGsym d ha hell ![b.1,b.2] 0 E L 0
        ∀ r, ‖S.starProjection.comp ((continuousScalarL2Mul (rowTransverseSymbol (e j r))).comp
          S.starProjection)‖ < ε := by
  classical
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  obtain ⟨w,hw₀,⟨W,hW⟩,hw,hRow⟩ := exists_layeredPhysicalRow_averageMajorant F B hF hB
    hFs hBs hFlo hFbounds hBmin hBbounds hL ha hG hGsym hG₀
  have hDecay := tendsto_weightedShellSum_zero l w mass hw₀ hw hm₀ hSum hC hMass hvan
  have hWE : Tendsto (fun j => (Fintype.card R:ℝ)*(∑' n, w n*mass j n)) l (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul (Fintype.card R:ℝ)
  filter_upwards [hWE.eventually (Iio_mem_nhds (mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hp)))] with j hj
  intro E hE d hd hell hPad
  have hWeightSummable : Summable (fun n => w n*mass j n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw₀ n) (hm₀ j n))
      (fun n => mul_le_mul_of_nonneg_right (hW n) (hm₀ j n)) ((hSum j).mul_left W)
  choose f hf hPoint hAvg using fun r =>
    hRow E hE d hd hell hPad (e j r) (he j r) (cap j r) (hc j r) (h₀ j r) (h₁ j r)
  let fSum (b : ℝ × ℝ) := ∑ r : R, f r b
  have hsum : (∫⁻ b, fSum b ∂phaseSquareMeasure p) ≤
      ENNReal.ofReal ((Fintype.card R:ℝ)*(∑' n, w n*mass j n)) := by
    have hEq : (∫⁻ b, fSum b ∂phaseSquareMeasure p) = ∑ r : R, ∫⁻ b, f r b ∂phaseSquareMeasure p :=
      lintegral_finsetSum Finset.univ (fun r _ => hf r)
    rw [hEq]
    calc
      _ ≤ ∑ r : R, ∑' n, ENNReal.ofReal (w n*mass j n) :=
        Finset.sum_le_sum (fun r _ => (hAvg r).trans
          (ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hcap j r n) (hw₀ n)))))
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw₀ n) (hm₀ j n)) hWeightSummable,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hIntegral : (∫⁻ b, fSum b ∂normalizedPhaseSquareMeasure p) < ENNReal.ofReal (ε^2) := by
    rw [lintegral_normalizedPhaseSquareMeasure]
    have hArea : (0:ℝ≥0∞) < ENNReal.ofReal (p^2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp)
    have hInv := ENNReal.inv_ne_top.mpr hArea.ne'
    have hRaw := hsum.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hp))).mpr hj)
    rw [ENNReal.ofReal_mul (sq_nonneg ε)] at hRaw
    have hh := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hInv hRaw
    refine hh.trans_eq ?_
    calc
      (ENNReal.ofReal (p^2))⁻¹ * (ENNReal.ofReal (ε^2) * ENNReal.ofReal (p^2)) =
          ENNReal.ofReal (ε^2) * ((ENNReal.ofReal (p^2))⁻¹ * ENNReal.ofReal (p^2)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hArea.ne' ENNReal.ofReal_ne_top, mul_one]
  obtain ⟨b,hb,hsmall⟩ := exists_phase_in_box_lt_of_average hp fSum (ENNReal.ofReal (ε^2)) hIntegral
  refine ⟨b,hb,?_⟩
  dsimp only
  intro r
  have hs := (hPoint r b hb).trans_lt
    ((Finset.single_le_sum (f := fun r => f r b) (fun _ _ => zero_le) (Finset.mem_univ r)).trans_lt hsmall)
  have hsq := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hs
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

end PeriodicAcoustic.Class44
