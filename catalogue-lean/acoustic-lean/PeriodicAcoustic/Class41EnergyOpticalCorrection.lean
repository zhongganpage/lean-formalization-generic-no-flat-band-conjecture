import PeriodicAcoustic.Class41EnergyOpticalChart
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The scalar optical correction is bounded uniformly in the high-energy
channel parameters. Its formula in the original coordinate involves
jointly continuous derivatives on a fixed compact rectangle. -/

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace PeriodicAcoustic.Class41

private def energyOpticalSpeed (F B : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (layeredEnergyWeight B p.1 p.2 / F p.2)

private def energyOpticalAmplitude (F B : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (F p.2 * energyOpticalSpeed F B p)

private def zDeriv (f : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0,1)

private theorem zDeriv_smoothOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (zDeriv f) U :=
  (hf.fderiv_of_isOpen hU (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const

private theorem hasDerivAt_zDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {r z : ℝ} (hp : (r,z) ∈ U) :
    HasDerivAt (fun y : ℝ => f (r,y)) (zDeriv f (r,z)) z :=
  ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z r).prodMk (hasDerivAt_id z))

private def energyOpticalRegion (B : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < layeredEnergyWeight B p.1 p.2}

private theorem energyOpticalRegion_open (B : ℝ → ℝ) (hB : Continuous B) :
    IsOpen (energyOpticalRegion B) :=
  isOpen_lt continuous_const (continuous_const.sub (continuous_fst.mul (hB.comp continuous_snd)))

private theorem energyOpticalSpeed_pos (F B : ℝ → ℝ) (hFpos : ∀ z, 0 < F z)
    {p : ℝ × ℝ} (hp : p ∈ energyOpticalRegion B) : 0 < energyOpticalSpeed F B p :=
  Real.sqrt_pos.mpr (div_pos hp (hFpos _))

private theorem energyOpticalSpeed_smoothOn (F B : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hFpos : ∀ z, 0 < F z) :
    ContDiffOn ℝ ∞ (energyOpticalSpeed F B) (energyOpticalRegion B) := by
  let C : (ℝ × ℝ) → ℝ := fun p => layeredEnergyWeight B p.1 p.2
  have hC : ContDiff ℝ ∞ C := contDiff_const.sub (contDiff_fst.mul (hB.comp contDiff_snd))
  exact (hC.contDiffOn.div (hF.comp contDiff_snd).contDiffOn (fun _ _ => (hFpos _).ne')).sqrt
    (fun _ hp => (div_pos hp (hFpos _)).ne')

private theorem energyOpticalAmplitude_pos (F B : ℝ → ℝ) (hFpos : ∀ z, 0 < F z)
    {p : ℝ × ℝ} (hp : p ∈ energyOpticalRegion B) : 0 < energyOpticalAmplitude F B p :=
  Real.sqrt_pos.mpr (mul_pos (hFpos _) (energyOpticalSpeed_pos F B hFpos hp))

private theorem energyOpticalAmplitude_smoothOn (F B : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hFpos : ∀ z, 0 < F z) :
    ContDiffOn ℝ ∞ (energyOpticalAmplitude F B) (energyOpticalRegion B) :=
  ((hF.comp contDiff_snd).contDiffOn.mul (energyOpticalSpeed_smoothOn F B hF hB hFpos)).sqrt
    (fun _ hp => (mul_pos (hFpos _) (energyOpticalSpeed_pos F B hFpos hp)).ne')

private def energyOpticalCorrectionFactor (F B : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let m := energyOpticalSpeed F B
  let g := energyOpticalAmplitude F B
  (zDeriv (zDeriv g) p*m p-zDeriv g p*zDeriv m p)/(m p^3*g p)

private theorem energyOpticalCorrectionFactor_continuousOn (F B : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hFpos : ∀ z, 0 < F z) :
    ContinuousOn (energyOpticalCorrectionFactor F B) (energyOpticalRegion B) := by
  have U := energyOpticalRegion_open B hB.continuous
  have hm := energyOpticalSpeed_smoothOn F B hF hB hFpos
  have hg := energyOpticalAmplitude_smoothOn F B hF hB hFpos
  have hm' := zDeriv_smoothOn U hm
  have hg' := zDeriv_smoothOn U hg
  have hg'' := zDeriv_smoothOn U hg'
  exact ((hg''.continuousOn.mul hm.continuousOn).sub (hg'.continuousOn.mul hm'.continuousOn)).div
    ((hm.continuousOn.pow 3).mul hg.continuousOn) (fun _ hp =>
      mul_ne_zero (pow_ne_zero _ (energyOpticalSpeed_pos F B hFpos hp).ne')
        (energyOpticalAmplitude_pos F B hFpos hp).ne')

/-- The multiplier used in the scalar congruence after the coordinate
change. Its square is the product of the transported principal
coefficient and the inverse Jacobian. -/
def layeredEnergyDensity (F : ℝ → ℝ) {J : ℝ → ℝ} (chart : AxialOpticalChart J)
    (ζ : ℝ) : ℝ :=
  Real.sqrt (F (chart.map.symm ζ)*J (chart.map.symm ζ))

/-- The real zeroth-order term introduced by scalar congruence. -/
def layeredEnergyDensityCorrection (F : ℝ → ℝ) {J : ℝ → ℝ} (chart : AxialOpticalChart J)
    (ζ : ℝ) : ℝ :=
  deriv (deriv (layeredEnergyDensity F chart)) ζ / layeredEnergyDensity F chart ζ

private theorem layeredEnergyDensityCorrection_formula (F B : ℝ → ℝ) (r : ℝ)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hFpos : ∀ z, 0 < F z)
    (hWeight : ∀ z, 0 < layeredEnergyWeight B r z)
    (chart : AxialOpticalChart (opticalJacobian F (layeredEnergyWeight B r))) (ζ : ℝ) :
    layeredEnergyDensityCorrection F chart ζ =
      opticalLength F (layeredEnergyWeight B r)^2 *
        energyOpticalCorrectionFactor F B (r,chart.map.symm ζ) := by
  let C := layeredEnergyWeight B r
  let ℓ := opticalLength F C
  let m (z : ℝ) := energyOpticalSpeed F B (r,z)
  let g (z : ℝ) := energyOpticalAmplitude F B (r,z)
  let Z : ℝ → ℝ := chart.map.symm
  let G (s : ℝ) := g (Z s)
  have hℓ : 0 < ℓ := opticalLength_pos F C hF.continuous
    (continuous_const.sub (continuous_const.mul hB.continuous)) hFpos hWeight
  have hU := energyOpticalRegion_open B hB.continuous
  have hm := energyOpticalSpeed_smoothOn F B hF hB hFpos
  have hg := energyOpticalAmplitude_smoothOn F B hF hB hFpos
  have hg' := zDeriv_smoothOn hU hg
  have hmp (z : ℝ) : 0 < m z := energyOpticalSpeed_pos F B hFpos (hWeight z)
  have hgp (z : ℝ) : 0 < g z := energyOpticalAmplitude_pos F B hFpos (hWeight z)
  have hZ (s : ℝ) : HasDerivAt Z (ℓ/m (Z s)) s := by
    have hp := opticalJacobian_pos F C hF.continuous
      (continuous_const.sub (continuous_const.mul hB.continuous)) hFpos hWeight (Z s)
    have h := chart.inverse_deriv s hp.ne'
    have he : (opticalJacobian F C (Z s))⁻¹ = ℓ/m (Z s) := by
      change (m (Z s)/ℓ)⁻¹ = ℓ/m (Z s)
      exact inv_div _ _
    exact he ▸ h
  have hdens : layeredEnergyDensity F chart = fun s => G s / Real.sqrt ℓ := by
    funext s
    change Real.sqrt (F (Z s)*(m (Z s)/ℓ)) = Real.sqrt (F (Z s)*m (Z s))/Real.sqrt ℓ
    rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg (hFpos _).le (hmp _).le)]
  have hdG : deriv G = fun s => ℓ*(zDeriv (energyOpticalAmplitude F B) (r,Z s)/m (Z s)) := by
    funext s
    have h := (hasDerivAt_zDeriv hU hg (hWeight (Z s))).comp s (hZ s)
    exact h.deriv.trans (by ring)
  have hde := (((hasDerivAt_zDeriv hU hg' (hWeight (Z ζ))).div
    (hasDerivAt_zDeriv hU hm (hWeight (Z ζ))) (hmp (Z ζ)).ne').comp ζ (hZ ζ)).const_mul ℓ
  change HasDerivAt (fun s => ℓ*(zDeriv (energyOpticalAmplitude F B) (r,Z s)/m (Z s))) _ ζ at hde
  rw [layeredEnergyDensityCorrection,hdens]
  have hfirst : deriv (fun s => G s / Real.sqrt ℓ) = fun s => deriv G s / Real.sqrt ℓ :=
    funext fun _ => deriv_div_const _
  rw [hfirst,deriv_div_const,hdG,hde.deriv]
  have hℓs := (Real.sqrt_pos.mpr hℓ).ne'
  rw [div_div_div_cancel_right₀ hℓs]
  let H := zDeriv (zDeriv (energyOpticalAmplitude F B)) (r,Z ζ)*m (Z ζ) -
    zDeriv (energyOpticalAmplitude F B) (r,Z ζ)*zDeriv (energyOpticalSpeed F B) (r,Z ζ)
  change (ℓ*(H/(m (Z ζ))^2*(ℓ/m (Z ζ))))/g (Z ζ) =
    ℓ^2*(H/((m (Z ζ))^3*g (Z ζ)))
  field_simp [(hmp (Z ζ)).ne',(hgp (Z ζ)).ne']

/-- A single scalar-correction bound works throughout the high-energy
channel range. It is uniform in (r=q^2/E) and on the entire marked cell. -/
theorem exists_uniform_layeredEnergyDensityCorrection_bound
    (F B : ℝ → ℝ) {Bmax Flo Fhi : ℝ}
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc 0 (1/(2*Bmax)),
      ∀ (chart : AxialOpticalChart (opticalJacobian F (layeredEnergyWeight B r))) ζ,
        ζ ∈ Icc 0 1 → |layeredEnergyDensityCorrection F chart ζ| ≤ K := by
  let R := 1/(2*Bmax)
  let U := Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) 1
  let w := energyOpticalCorrectionFactor F B
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hFpos z := hFlo.trans_le (hFbounds z).1
  have hrmax (r : ℝ) (hr : r ∈ Icc 0 R) : r*Bmax ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*Bmax)).mp hr.2
    linarith
  have hWeight (r : ℝ) (hr : r ∈ Icc 0 R) (z : ℝ) : 0 < layeredEnergyWeight B r z :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le
      (layeredEnergyWeight_bounds hr.1 hB0 hBmax (hrmax r hr) z).1
  have hsubset : U ⊆ energyOpticalRegion B := fun p hp => hWeight p.1 hp.1 p.2
  have hCompact : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hMem : (0,0) ∈ U := ⟨⟨le_rfl,hR⟩,⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨p,hp,hpMax⟩ := hCompact.exists_isMaxOn ⟨_,hMem⟩
    ((energyOpticalCorrectionFactor_continuousOn F B hF hB hFpos).mono hsubset).abs
  refine ⟨(1/Flo)*|w p|,by positivity,?_⟩
  intro r hr chart ζ hζ
  let ℓ := opticalLength F (layeredEnergyWeight B r)
  let z := chart.map.symm ζ
  have hℓ : 0 < ℓ := opticalLength_pos F (layeredEnergyWeight B r) hF.continuous
    (continuous_const.sub (continuous_const.mul hB.continuous)) hFpos (hWeight r hr)
  have hChartMono : StrictMono chart.map := strictMono_of_deriv_pos fun z => by
    rw [(chart.deriv z).deriv]
    exact opticalJacobian_pos F (layeredEnergyWeight B r) hF.continuous
      (continuous_const.sub (continuous_const.mul hB.continuous)) hFpos (hWeight r hr) z
  have h0 : chart.map 0 = 0 := chart.map_zero
  have h1 : chart.map 1 = 1 := by exact_mod_cast chart.map_int 1
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply hChartMono.le_iff_le.mp
      simpa only [z,h0,chart.map.apply_symm_apply] using hζ.1
    · apply hChartMono.le_iff_le.mp
      simpa only [z,h1,chart.map.apply_symm_apply] using hζ.2
  have hℓhi := (layeredEnergyOpticalLength_bounds F B hF.continuous hB.continuous hFlo hFbounds
    hr.1 hB0 hBmax (hrmax r hr)).2
  have hsq : ℓ^2 ≤ 1/Flo := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 1/Flo)]
    exact pow_le_pow_left₀ hℓ.le hℓhi 2
  rw [layeredEnergyDensityCorrection_formula F B r hF hB hFpos (hWeight r hr),abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hsq (hpMax (show (r,z) ∈ U from ⟨hr,hz⟩)) (abs_nonneg _) (by positivity)

/-- The scalar term in the normalized equation stays bounded for every
spectral parameter in a fixed-size window around the channel energy. -/
theorem exists_uniform_layeredEnergyWindowCorrection_bound
    (F B : ℝ → ℝ) {Bmax Flo Fhi L : ℝ}
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q E : ℝ, 0 < E → q^2*Bmax ≤ E/2 →
      ∀ (chart : AxialOpticalChart (opticalJacobian F (layeredEnergyWeight B (q^2/E)))) ζ,
        ζ ∈ Icc 0 1 → ∀ l : ℝ, |l-E| ≤ L →
          |layeredEnergyDensityCorrection F chart ζ -
            (l-E)/layeredEnergyOpticalPrincipal F chart ζ| ≤ K := by
  obtain ⟨K,hK,hCorr⟩ := exists_uniform_layeredEnergyDensityCorrection_bound
    F B hF hB hFlo hFbounds hBmaxPos hB0 hBmax
  refine ⟨K + L/(Flo/2),by positivity,?_⟩
  intro q E hE hq chart ζ hζ l hl
  let r := q^2/E
  have hr0 : 0 ≤ r := div_nonneg (sq_nonneg _) hE.le
  have hrmax : r*Bmax ≤ 1/2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hE).mpr
    linarith
  have hr : r ∈ Icc 0 (1/(2*Bmax)) := by
    refine ⟨hr0,(le_div_iff₀ (by positivity : 0 < 2*Bmax)).mpr ?_⟩
    linarith
  have hA := (layeredEnergyOpticalPrincipal_bounds F B hF.continuous hB.continuous hFlo hFbounds
    hr0 hB0 hBmax hrmax chart ζ).1
  have hApos := (half_pos hFlo).trans_le hA
  have hrem : |(l-E)/layeredEnergyOpticalPrincipal F chart ζ| ≤ L/(Flo/2) := by
    rw [abs_div,abs_of_nonneg hApos.le]
    exact (div_le_div_of_nonneg_right hl hApos.le).trans
      (div_le_div_of_nonneg_left hL (half_pos hFlo) hA)
  exact (abs_sub _ _).trans (add_le_add (hCorr r hr chart ζ hζ) hrem)

end PeriodicAcoustic.Class41
