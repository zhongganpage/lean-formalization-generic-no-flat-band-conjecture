import PeriodicAcoustic.Class37LayeredCoefficientModel
import PeriodicAcoustic.Class37CentralPanelGap

/-! Uniform thin-band and inverse-square central radius from the
layered coefficient model. The physical channel-existence statement
is the only remaining input beyond the model's coefficient bounds. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology ENNReal

namespace PeriodicAcoustic.Class37

open Class35 Class43

/-- Uniform square-root constant for tolerance at most one. -/
def layeredBandSqrtConstant (a c ν L : ℝ) : ℝ :=
  (2*Real.sqrt (2/a))*(2*Real.sqrt (6*(L+1)/ν^2)) +
    (4*Real.sqrt c/a)*(2*Real.pi/ν)

theorem layeredBandSqrtConstant_pos {a c ν L : ℝ} (ha : 0 < a) (hc : 0 < c) (hν : 0 < ν) :
    0 < layeredBandSqrtConstant a c ν L := by
  unfold layeredBandSqrtConstant
  positivity

/-- The exact near/far bound is at most a constant times the square root
of the tolerance. The constant is independent of both energy and cutoff. -/
theorem layeredBandMeasureBound_le_sqrt {a c ν L g : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hν : 0 < ν) (hg : 0 ≤ g) (h₁ : g ≤ 1) :
    layeredBandMeasureBound a c ν L g ≤ ENNReal.ofReal (layeredBandSqrtConstant a c ν L*Real.sqrt g) := by
  let A := 2*Real.sqrt (2/a)
  let B := 2*Real.sqrt (6*(L+1)/ν^2)
  let C := (4*Real.sqrt c/a)*(2*Real.pi/ν)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfirst : 2*Real.sqrt (2*g/a) = A*Real.sqrt g := by
    rw [show 2*g/a = (2/a)*g by ring,Real.sqrt_mul (by positivity : 0 ≤ 2/a)]
    dsimp [A]
    ring
  have hsecond : 2*Real.sqrt (6*(L+g)/ν^2) ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (sq_nonneg ν)
    linarith
  have hs : g ≤ Real.sqrt g := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hg (sub_nonneg.mpr h₁)])
  have hnear : (2*Real.sqrt (2*g/a))*(2*Real.sqrt (6*(L+g)/ν^2)) ≤ A*B*Real.sqrt g := by
    rw [hfirst]
    calc
      _ ≤ (A*Real.sqrt g)*B := mul_le_mul_of_nonneg_left hsecond (by positivity)
      _ = _ := by ring
  have hfar : (4*Real.sqrt c/a)*(2*Real.pi*g/ν) ≤ C*Real.sqrt g := by
    calc
      _ = C*g := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hC
  unfold layeredBandMeasureBound
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.sqrt (2*g/a)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Real.sqrt c/a),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (add_le_add hnear hfar).trans_eq (by unfold layeredBandSqrtConstant A B C; ring)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The precise channel-existence consequence of the weak layered,
gauge and optical reduction. The two integer labels produce q and
choose the representative of η. -/
def LayeredChannelModel (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b : HilbertBasis ℤ ℂ H) (ν : ℝ) (V U : H →L[ℂ] H) (s : ℝ → ℝ) : Prop :=
  ∀ x ∈ transversePhaseBox (2*Real.pi), ∀ E : ℝ, TransverseWeakPresent G x E →
    ∃ j l : ℤ,
      let q := x 0+2*Real.pi*(j : ℝ)
      let η := x 1+2*Real.pi*(l : ℝ)+s q
      η ∈ Ioc 0 (2*Real.pi) ∧ LayeredCoefficientPresent b (2*Real.pi) ν V U η q E

/-- The explicit two-term area estimate carries over to the physical weak
fibre at every positive tolerance. -/
theorem volume_transverseWeak_thinBand_le_exact_of_layeredChannelModel
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b : HilbertBasis ℤ ℂ H) {ν : ℝ} (hν : 0 < ν)
    (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (haForm : ∀ u, a*‖u‖^2 ≤ (inner ℂ u (U u)).re)
    (hcForm : ∀ u, (inner ℂ u (U u)).re ≤ c*‖u‖^2)
    (s : ℝ → ℝ) (hs : Measurable s) (hmodel : LayeredChannelModel G b ν V U s)
    (e : ℝ) {g : ℝ} (hg : 0 < g) :
    volume {x ∈ transversePhaseBox (2*Real.pi) | ∃ E : ℝ, |E-e| < g ∧ TransverseWeakPresent G x E} ≤
      layeredBandMeasureBound a c ν ‖V‖ g := by
  apply volume_layered_phases_le_of_coefficient_model b (by positivity : 0 < 2*Real.pi) hν
    V U hV hU ha hc haForm hcForm s hs e hg
  rintro x ⟨hx,E,hE,hpres⟩
  obtain ⟨j,l,hη,hchannel⟩ := hmodel x hx E hpres
  exact ⟨hx 0,hx 1,j,l,hη,E,hE,hchannel⟩

/-- A fixed square-root bound is sufficient for small windows. -/
theorem volume_transverseWeak_thinBand_le_of_layeredChannelModel
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b : HilbertBasis ℤ ℂ H) {ν : ℝ} (hν : 0 < ν)
    (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (haForm : ∀ u, a*‖u‖^2 ≤ (inner ℂ u (U u)).re)
    (hcForm : ∀ u, (inner ℂ u (U u)).re ≤ c*‖u‖^2)
    (s : ℝ → ℝ) (hs : Measurable s) (hmodel : LayeredChannelModel G b ν V U s)
    (e : ℝ) {g : ℝ} (hg : 0 < g) (h₁ : g ≤ 1) :
    volume {x ∈ transversePhaseBox (2*Real.pi) | ∃ E : ℝ, |E-e| < g ∧ TransverseWeakPresent G x E} ≤
      ENNReal.ofReal (layeredBandSqrtConstant a c ν ‖V‖*Real.sqrt g) :=
  (volume_transverseWeak_thinBand_le_exact_of_layeredChannelModel G b hν V U hV hU
    ha hc haForm hcForm s hs hmodel e hg).trans (layeredBandMeasureBound_le_sqrt ha hc hν hg.le h₁)

/-- A uniform square-root volume bound gives the exact uniform thin-band
hypothesis required by the Class 37 all-energy theorem. -/
theorem uniformTransverseThinBand_of_volume_sqrt
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) {C : ℝ} (hC : 0 < C)
    (hvol : ∀ e g : ℝ, 0 < g → g ≤ 1 →
      volume {x ∈ transversePhaseBox (2*Real.pi) | ∃ E : ℝ, |E-e| < g ∧ TransverseWeakPresent G x E} ≤
        ENNReal.ofReal (C*Real.sqrt g)) : UniformTransverseThinBand G := by
  intro ε hε
  obtain ⟨r,hr,hrε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 1) ENNReal.one_ne_top hε.ne'
  have hrε' : ENNReal.ofReal (r : ℝ) < ε := by simpa using hrε
  let k := min 1 ((r : ℝ)/C)
  have hk : 0 < k := lt_min (by norm_num) (div_pos (by exact_mod_cast hr) hC)
  have hk₁ : k ≤ 1 := min_le_left _ _
  have hkr : C*k ≤ r := by
    have hh := (le_div_iff₀ hC).mp (min_le_right 1 ((r : ℝ)/C))
    simpa only [mul_comm] using hh
  refine ⟨k^2,sq_pos_of_pos hk,fun e => ?_⟩
  have hsmall : k^2 ≤ 1 := by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hk₁)]
  have hv := hvol e (k^2) (sq_pos_of_pos hk) hsmall
  rw [Real.sqrt_sq hk.le] at hv
  exact (hv.trans (ENNReal.ofReal_le_ofReal hkr)).trans_lt hrε'

/-- A square-root volume bound gives one central phase with a closed
omission radius gamma/(N+1)^2, with gamma uniform in N, energy and slope. -/
theorem exists_centralReferenceWeakGap_of_volume_sqrt
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {C : ℝ} (hC : 0 < C)
    (hvol : ∀ e g : ℝ, 0 < g → g ≤ 1 →
      volume {x ∈ transversePhaseBox (2*Real.pi) | ∃ E : ℝ, |E-e| < g ∧ TransverseWeakPresent G x E} ≤
        ENNReal.ofReal (C*Real.sqrt g)) :
    ∃ γ > 0, ∀ (N : ℕ) (c : TransversePhase) (E : ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi), CentralReferenceWeakGap G hG N b c E (γ/((N : ℝ)+1)^2) := by
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  let k := min 1 (p^2/(8*C))
  have hk : 0 < k := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have hk₁ : k ≤ 1 := min_le_left _ _
  have hkC : k*(8*C) ≤ p^2 := (le_div_iff₀ (by positivity : 0 < 8*C)).mp (min_le_right _ _)
  let γ := k^2/2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ,hγ,fun N c E => ?_⟩
  let n := (N : ℝ)+1
  let g := γ/n^2
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hn₁ : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hg : 0 < g := div_pos hγ (sq_pos_of_pos hn)
  have hkdiv₀ : 0 ≤ k/n := div_nonneg hk.le hn.le
  have hkdiv₁ : k/n ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  have hg₂ : 2*g = (k/n)^2 := by dsimp [g,γ]; rw [div_pow]; ring
  have hg₁ : 2*g ≤ 1 := by
    rw [hg₂]
    nlinarith only [mul_nonneg hkdiv₀ (sub_nonneg.mpr hkdiv₁),hkdiv₁]
  have hcard : (Fintype.card J : ℝ) ≤ 2*n := by
    rw [Fintype.card_coe,show J.card = centralAxialCount N by rfl,centralAxialCount_eq]
    push_cast
    dsimp [n]
    linarith
  have hbudget : (Fintype.card J : ℝ)*(C*(k/n)) < p^2 := by
    calc
      _ ≤ (2*n)*(C*(k/n)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2*C*k := by field_simp
      _ < _ := by nlinarith only [hkC,sq_pos_of_pos hp]
  let K := transverseWeakBadSet G E g
  have hmeas : MeasurableSet (transversePhaseBox p ∩ K) :=
    transverseWeakBadPhases_measurable G hG hGsym hGpos E g
  have hper (x : TransversePhase) (m : TransverseIndex) (hx : x ∈ K) :
      x+transverseLatticeShift p m ∈ K := by
    obtain ⟨F,hF,hpres⟩ := hx
    exact ⟨F,hF,(transverseWeakPresent_add_latticeShift_iff G hG hGsym hGpos x m F).mpr hpres⟩
  have hKvol : volume (transversePhaseBox p ∩ K) ≤ ENNReal.ofReal (C*(k/n)) := by
    have hsub : transversePhaseBox p ∩ K ⊆
        {x ∈ transversePhaseBox p | ∃ F : ℝ, |F-E| < 2*g ∧ TransverseWeakPresent G x F} := by
      rintro x ⟨hx,F,hF,hpres⟩
      exact ⟨hx,F,abs_lt.mpr ⟨by linarith only [hF.1,hg],by linarith only [hF.2,hg]⟩,hpres⟩
    have hv := hvol E (2*g) (by positivity) hg₁
    have hsqrt : Real.sqrt (2*g) = k/n := by rw [hg₂,Real.sqrt_sq hkdiv₀]
    rw [hsqrt] at hv
    exact (measure_mono hsub).trans hv
  have hsmall : (∑ _ : J, volume (transversePhaseBox p ∩ K)) < ENNReal.ofReal (p^2) := by
    refine (Finset.sum_le_sum (fun _ _ => hKvol)).trans_lt ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      show (Fintype.card J : ℝ≥0∞) = ENNReal.ofReal (Fintype.card J : ℝ) by simp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hp)).mpr hbudget
  obtain ⟨b,hb,havoid⟩ := exists_phase_avoiding_translated_periodic_sets hp (fun _ : J => K)
    (fun j => (p*(j.1 : ℝ)) • c) (fun _ => hmeas) (fun _ => hper) hsmall
  refine ⟨b,hb,centralReferenceWeakGap_of_transverse_omission G hG hGsym hGpos N b c E hg
    (transverseReferenceBounded G hG c) (fun r hr F hF hpres => ?_)⟩
  apply havoid ⟨r,hr⟩
  refine ⟨F,hF,?_⟩
  rw [← shiftedTransversePhase_eq_add_smul]
  exact hpres

/-- The weak physical channel model supplies both the usual thin-band
hypothesis and the quantitative central gap used for quartic stiffness. -/
theorem layeredChannelModel_uniformThinBand_and_centralGap
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (b : HilbertBasis ℤ ℂ H) {ν : ℝ} (hν : 0 < ν)
    (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (haForm : ∀ u, a*‖u‖^2 ≤ (inner ℂ u (U u)).re)
    (hcForm : ∀ u, (inner ℂ u (U u)).re ≤ c*‖u‖^2)
    (s : ℝ → ℝ) (hs : Measurable s) (hmodel : LayeredChannelModel G b ν V U s) :
    UniformTransverseThinBand G ∧
      ∃ γ > 0, ∀ (N : ℕ) (slope : TransversePhase) (E : ℝ),
        ∃ phase ∈ transversePhaseBox (2*Real.pi),
          CentralReferenceWeakGap G hG N phase slope E (γ/((N : ℝ)+1)^2) := by
  have hC := layeredBandSqrtConstant_pos (L := ‖V‖) ha hc hν
  have hvol := fun E g hg h₁ =>
    volume_transverseWeak_thinBand_le_of_layeredChannelModel G b hν V U hV hU
      ha hc haForm hcForm s hs hmodel E (g := g) hg h₁
  exact ⟨uniformTransverseThinBand_of_volume_sqrt G hC hvol,
    exists_centralReferenceWeakGap_of_volume_sqrt G hG hGsym hGpos hC hvol⟩

end PeriodicAcoustic.Class37

