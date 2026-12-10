import PeriodicAcoustic.BlochMultipliers
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Inverse wavepackets with arbitrary L² phase amplitudes. A compact
frequency box lets us differentiate in physical space before integrating. -/

noncomputable section
open MeasureTheory Filter Set UnitAddTorus
open scoped ContDiff
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev PacketBox := Fin 3 → Icc (-(1/2 : ℝ)) (1/2)

private def packetBoxPoint (q : Cell) (i : Fin 3) : Icc (-(1/2 : ℝ)) (1/2) :=
  let u := (measurableEquivPiIoc (fun _ : Fin 3 => -(1/2 : ℝ)) q)
  ⟨u.1 i,(u.2 i).1.le,(u.2 i).2.trans_eq (by norm_num)⟩

private theorem packetBoxPoint_measurable : Measurable packetBoxPoint := by
  have hm := measurable_subtype_coe.comp (measurableEquivPiIoc (fun _ : Fin 3 => -(1/2 : ℝ))).measurable
  exact measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp hm).subtype_mk

private def frequencyProfile (n : Index) (j : Fin 3) : C(PacketBox,ℂ) :=
  ⟨fun b => Complex.I * (((2*Real.pi)*(n j : ℝ) + (2*Real.pi)*(b j).1 : ℝ) : ℂ),
    by fun_prop⟩

private def profileArgument (n : Index) (x : Phase) : C(PacketBox,ℂ) :=
  ∑ j, x j • frequencyProfile n j

private theorem packetIntegrable (g : CellL2) (h : C(PacketBox,ℂ)) :
    Integrable (fun q => h (packetBoxPoint q) * g q) (volume : Measure Cell) :=
  ((Lp.memLp g).integrable (by norm_num)).bdd_mul
    (h.continuous.measurable.comp packetBoxPoint_measurable).aestronglyMeasurable
    (Eventually.of_forall fun q => h.norm_coe_le_norm (packetBoxPoint q))

private def packetFunctional (g : CellL2) : C(PacketBox,ℂ) →L[ℂ] ℂ :=
  let T : C(PacketBox,ℂ) →ₗ[ℂ] ℂ := {
    toFun h := ∫ q, h (packetBoxPoint q) * g q
    map_add' a b := by simp only [ContinuousMap.add_apply,add_mul,integral_add (packetIntegrable g a) (packetIntegrable g b)]
    map_smul' c a := by simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, integral_const_mul] }
  T.mkContinuous (∫ q, ‖g q‖) fun h => by
    change ‖∫ q, h (packetBoxPoint q) * g q‖ ≤ _
    calc
      _ ≤ ∫ q, ‖h (packetBoxPoint q) * g q‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q, ‖h‖ * ‖g q‖ := integral_mono (packetIntegrable g h).norm
        (((Lp.memLp g).integrable (by norm_num)).norm.const_mul _) (fun q => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (norm_nonneg _))
      _ = _ := by rw [integral_const_mul,mul_comm]

/-- Mode-n inverse Bloch wavepacket with an arbitrary square-integrable
amplitude g on the Brillouin torus. -/
def inverseBlochWavepacket (n : Index) (g : CellL2) (x : Phase) : ℂ :=
  ∫ q : Cell, blochGauge (-(momentum (blochPhaseLift q) n)) x * g q

private theorem profile_exp_eval (n : Index) (x : Phase) (q : Cell) :
    NormedSpace.exp (profileArgument n x) (packetBoxPoint q) =
      blochGauge (-(momentum (blochPhaseLift q) n)) x := by
  let b := packetBoxPoint q
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ b)
    (continuous_eval_const b) (profileArgument n x)
  change NormedSpace.exp (profileArgument n x) b =
    NormedSpace.exp (profileArgument n x b) at he
  rw [he, ← Complex.exp_eq_exp_ℂ]
  congr 1
  simp only [profileArgument,ContinuousMap.sum_apply,ContinuousMap.smul_apply,Complex.real_smul,
    frequencyProfile,ContinuousMap.coe_mk,blochDot,Pi.neg_apply, momentum,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, 
    blochPhaseLift,physicalPhase,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = -Complex.I * (-((_ : ℂ) + _) * _)
  dsimp only [b,packetBoxPoint]
  push_cast
  ring

private theorem inversePacket_functional (n : Index) (g : CellL2) (x : Phase) :
    inverseBlochWavepacket n g x = packetFunctional g (NormedSpace.exp (profileArgument n x)) := by
  change (∫ q, _) = ∫ q, NormedSpace.exp (profileArgument n x) (packetBoxPoint q) * g q
  simp only [profile_exp_eval]

/-- Smoothness of the inverse wavepacket requires no smoothness of its
phase amplitude. The exponential is analytic in the Banach algebra of
continuous frequency profiles, and integration is a bounded functional. -/
theorem inverseBlochWavepacket_contDiff (n : Index) (g : CellL2) : ContDiff ℝ ∞ (inverseBlochWavepacket n g) := by
  have hA : ContDiff ℝ ∞ (profileArgument n) :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).smul contDiff_const
  have he : ContDiff ℝ ∞ (NormedSpace.exp : C(PacketBox,ℂ) → C(PacketBox,ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun z => (NormedSpace.exp_analytic (𝕂 := ℝ) z).contDiffAt
  rw [show inverseBlochWavepacket n g = fun x => packetFunctional g (NormedSpace.exp (profileArgument n x)) from
    funext (inversePacket_functional n g)]
  exact ((packetFunctional g).restrictScalars ℝ).contDiff.comp (he.comp hA)

private theorem profileArgument_line (n : Index) (x : Phase) (j : Fin 3) (t : ℝ) :
    profileArgument n (x+t • coordinateUnit j) = profileArgument n x + t • frequencyProfile n j := by
  change (∑ i, (x i + t * coordinateUnit j i) • frequencyProfile n i) = _
  rw [show (∑ i, (x i + t * coordinateUnit j i) • frequencyProfile n i) =
      ∑ i, (x i • frequencyProfile n i + (t * coordinateUnit j i) • frequencyProfile n i) from
    Finset.sum_congr rfl fun i _ => by
      ext b
      simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,Complex.real_smul,Complex.ofReal_add,add_mul],
    Finset.sum_add_distrib]
  change ((∑ i, x i • frequencyProfile n i) + _) = (∑ i, x i • frequencyProfile n i) + _
  congr 1
  rw [Finset.sum_eq_single j (fun i _ hij => by
    ext b
    simp [coordinateUnit,Pi.single_eq_of_ne hij])
    (fun hj => (hj (Finset.mem_univ j)).elim)]
  ext b
  simp [coordinateUnit,Complex.real_smul]

/-- Each physical derivative multiplies the integrand by i(k_j+2πn_j). -/
theorem inverseBlochWavepacket_hasDerivAt (n : Index) (g : CellL2) (x : Phase) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => inverseBlochWavepacket n g (x+t • coordinateUnit j))
      (∫ q : Cell, (Complex.I * (momentum (blochPhaseLift q) n j : ℂ)) *
        blochGauge (-(momentum (blochPhaseLift q) n)) x * g q) 0 := by
  let a := NormedSpace.exp (profileArgument n x)
  let w := frequencyProfile n j
  have hF : (fun t : ℝ => inverseBlochWavepacket n g (x+t • coordinateUnit j)) =
      fun t => packetFunctional g (a * NormedSpace.exp (t • w)) := by
    funext t
    rw [inversePacket_functional,profileArgument_line,NormedSpace.exp_add]
  rw [hF]
  have hd := ((packetFunctional g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_exp_smul_const w (0:ℝ)).const_mul a)
  change HasDerivAt (fun t : ℝ => packetFunctional g (a * NormedSpace.exp (t • w)))
    (packetFunctional g (a * (NormedSpace.exp ((0:ℝ) • w) * w))) 0 at hd
  have hw0 : (0:ℝ) • w = 0 := by ext b; simp
  rw [hw0,NormedSpace.exp_zero,one_mul] at hd
  convert! hd using 1
  change (∫ q, _) = ∫ q, (a*w) (packetBoxPoint q) * g q
  apply integral_congr_ae
  apply Eventually.of_forall
  intro q
  simp only [ContinuousMap.mul_apply,a,profile_exp_eval]
  change Complex.I * (momentum (blochPhaseLift q) n j : ℂ) * _ * _ =
    _ * (Complex.I * (momentum (blochPhaseLift q) n j : ℂ)) * _
  ring

private theorem modeFrequency_memLp (n : Index) (j : Fin 3) :
    MemLp (fun q => (momentum (blochPhaseLift q) n j : ℂ)) ⊤ (volume : Measure Cell) := by
  have he (q : Cell) : (momentum (blochPhaseLift q) n j : ℂ) =
      -Complex.I * frequencyProfile n j (packetBoxPoint q) := by
    change (_ : ℂ) = -Complex.I * (Complex.I * _)
    rw [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
    rfl
  have hm := (frequencyProfile n j).continuous.measurable.comp packetBoxPoint_measurable
  apply memLp_top_of_bound (C := ‖frequencyProfile n j‖)
  · have hm' : Measurable (fun q : Cell => -Complex.I * frequencyProfile n j (packetBoxPoint q)) :=
      measurable_const.mul hm
    exact hm'.aestronglyMeasurable.congr (Eventually.of_forall fun q => (he q).symm)
  · exact Eventually.of_forall fun q => by
      rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact (frequencyProfile n j).norm_coe_le_norm _

def wavepacketMomentumAmplitude (n : Index) (j : Fin 3) : CellL2 →L[ℂ] CellL2 :=
  boundedSymbolL2 _ (modeFrequency_memLp n j)

theorem wavepacketMomentumAmplitude_ae (n : Index) (j : Fin 3) (g : CellL2) :
    (wavepacketMomentumAmplitude n j g : Cell → ℂ) =ᵐ[volume]
      fun q => (momentum (blochPhaseLift q) n j : ℂ) * g q :=
  boundedSymbolL2_ae _ _ _

theorem wholeSpaceMomentumValue_inverseBlochWavepacket (n : Index) (g : CellL2) (j : Fin 3) :
    wholeSpaceMomentumValue j (inverseBlochWavepacket n g) =
      inverseBlochWavepacket n (wavepacketMomentumAmplitude n j g) := by
  funext x
  have hline : HasDerivAt (fun t : ℝ => x+t • coordinateUnit j) (coordinateUnit j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (coordinateUnit j)).const_add x
  have hx := ((inverseBlochWavepacket_contDiff n g).differentiable (by simp) x).hasFDerivAt
  have ht := hx.comp_hasDerivAt_of_eq 0 hline (by simp)
  have he := ht.unique (inverseBlochWavepacket_hasDerivAt n g x j)
  unfold wholeSpaceMomentumValue
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [wavepacketMomentumAmplitude_ae n j g] with q hq
  change -Complex.I * (_ * _ * g q) = _ * wavepacketMomentumAmplitude n j g q
  rw [hq]
  linear_combination - (Complex.I_mul_I) * (momentum (blochPhaseLift q) n j : ℂ) *
    blochGauge (-(momentum (blochPhaseLift q) n)) x * g q

end PeriodicAcoustic
