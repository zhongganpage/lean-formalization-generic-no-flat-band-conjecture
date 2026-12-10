import PeriodicAcoustic.R091TimeGauge

/-! Ordinary and rapid angular shifts in the exact physical time gauge. -/

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace PeriodicAcoustic.R090

open R091

def shiftedAngularMomentum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d h : ℝ) (μ g : E) : E :=
  μ+(((2*Real.pi*h*d : ℝ)) : ℂ) • g

/-- The exact diagonal gauge compares its values only at the two
angular arguments. The physical factor Md is retained. -/
theorem angularGaugeLog_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ψ : E → ℂ) (μ g : E) {M d h Λ : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hh : 0 < h) (hscale : M*d = Λ)
    {K : ℝ≥0} {V : Set E}
    (hLip : LipschitzOnWith K (fun z => (ψ z).im) V)
    (hμ : μ ∈ V) (hshift : shiftedAngularMomentum d h μ g ∈ V) :
    |gaugeLogRatio M h (ψ μ) (ψ (shiftedAngularMomentum d h μ g))| ≤
      2*Real.pi*Λ*(K : ℝ)*‖g‖ := by
  let t := shiftedAngularMomentum d h μ g
  have hLip' := hLip.norm_sub_le hμ hshift
  change ‖(ψ μ).im-(ψ t).im‖ ≤ (K : ℝ)*‖μ-t‖ at hLip'
  have ht : μ-t = -(((2*Real.pi*h*d : ℝ)) : ℂ) • g := by
    unfold t shiftedAngularMomentum
    rw [neg_smul]
    abel
  rw [Real.norm_eq_abs,ht,neg_smul,norm_neg,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi*h*d)] at hLip'
  rw [gaugeLogRatio_eq,abs_mul,abs_of_pos (div_pos hM hh)]
  refine (mul_le_mul_of_nonneg_left hLip' (div_nonneg hM.le hh.le)).trans_eq ?_
  rw [← hscale]
  field_simp [hh.ne']

/-- Ordinary labels use the slow scale δ. A rapid angular label adds
exactly the carrier factor N to the same upper estimate. -/
theorem ordinary_and_rapidAngularGaugeCosts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ψ : E → ℂ) (μ g j : E)
    {M d h Λ C δ N : ℝ} (hM : 0 < M) (hd : 0 < d) (hh : 0 < h) (hscale : M*d = Λ)
    (hN : 0 ≤ N) {K : ℝ≥0} {V : Set E}
    (hLip : LipschitzOnWith K (fun z => (ψ z).im) V) (hK : (K : ℝ) ≤ C*δ)
    (hμ : μ ∈ V) (h₁ : shiftedAngularMomentum d h μ g ∈ V)
    (h₂ : shiftedAngularMomentum d h μ ((N : ℂ) • j) ∈ V) :
    |gaugeLogRatio M h (ψ μ) (ψ (shiftedAngularMomentum d h μ g))| ≤
        2*Real.pi*Λ*C*δ*‖g‖ ∧
      |gaugeLogRatio M h (ψ μ) (ψ (shiftedAngularMomentum d h μ ((N : ℂ) • j)))| ≤
        2*Real.pi*Λ*C*δ*N*‖j‖ := by
  have hΛ : 0 < Λ := hscale ▸ (mul_pos hM hd)
  have hbound (v : E) (hv : shiftedAngularMomentum d h μ v ∈ V) :
      |gaugeLogRatio M h (ψ μ) (ψ (shiftedAngularMomentum d h μ v))| ≤
        2*Real.pi*Λ*C*δ*‖v‖ := by
    refine (angularGaugeLog_le ψ μ v hM hd hh hscale hLip hμ hv).trans ?_
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (show 0 ≤ 2*Real.pi*Λ by positivity)) (norm_nonneg v) using 1
    ring
  refine ⟨hbound _ h₁,?_⟩
  refine (hbound _ h₂).trans_eq ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN]
  ring

/-- A displacement entirely along the adapted time axis gives an
identity angular gauge ratio. -/
theorem purelyTemporal_gaugeRatio_eq_one {E : Type*} (ψ : E → ℂ)
    (M h η a : ℝ) (μ : E) :
    timeGauge M h ((fun q : ℝ × E => ψ q.2) (η,μ)) /
        timeGauge M h ((fun q : ℝ × E => ψ q.2) (η+a,μ)) = 1 :=
  div_self (timeGauge_ne_zero M h (ψ μ))

/-- The explicit cosine branch gives exponential growth beyond every
fixed native angular allowance at large carrier N. -/
theorem rapidAngularHop_exceeds_fixed_allowance {L u τ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≠ L) (hu : u^2 = L^2+τ^2) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ M d : ℝ, 0 < M → 0 < d → ∀ B : ℝ,
      ∃ N₀ > 0, ∀ N ≥ N₀,
      let ψ := fun h : ℝ => Complex.I * (rootPrimitive δ L (u+h*(2*Real.pi*d*N)) (1/4) : ℂ)
      ∀ᶠ h in 𝓝[>] (0 : ℝ), Real.exp B <
        max ‖timeGauge M h (ψ 0) / timeGauge M h (ψ h)‖
          ‖timeGauge M h (ψ 0) / timeGauge M h (ψ (-h))‖ := by
  obtain ⟨c,hc,hδ⟩ := eventually_cosineHop_amplification hL hτ hτL hu
  filter_upwards [hδ,self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with δ hδ hne
  intro M d hM hd B
  let s := c*(M*d)*|δ|
  have hδpos := abs_pos.mpr (show δ ≠ 0 from hne)
  have hs : 0 < s := by dsimp [s]; positivity
  let N₀ := (|B|+1)/s
  have hN₀ : 0 < N₀ := by dsimp [N₀]; positivity
  refine ⟨N₀,hN₀,fun N hN => ?_⟩
  have hcomp : |B|+1 ≤ s*N := by
    simpa only [N₀,mul_div_cancel₀ _ hs.ne'] using mul_le_mul_of_nonneg_left hN hs.le
  have hB : B < s*N := (le_abs_self B).trans_lt ((lt_add_one _).trans_le hcomp)
  filter_upwards [hδ M d N hM hd (hN₀.trans_le hN)] with h hh
  exact (Real.exp_lt_exp.mpr hB).trans_le hh

end PeriodicAcoustic.R090
