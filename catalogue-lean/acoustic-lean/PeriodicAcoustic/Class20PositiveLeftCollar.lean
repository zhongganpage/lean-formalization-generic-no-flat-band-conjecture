import PeriodicAcoustic.Class20RiccatiLeftInverseSymbol
import PeriodicAcoustic.Class20PeriodicSymbolCollar

/-! Positivity of the left coefficient at the real characteristic
oval yields a fixed complex collar, stable under the Riccati error. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class20

/-- A uniform Riccati correction changes the effective left
coefficient by at most three times its supremum norm. -/
theorem norm_jointRiccatiLeftCoefficient_sub_le {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r v : H → ℂ} (hr : ContinuousOn r U) (hv : ContinuousOn v U)
    {e : ℝ} (hDiff : ∀ y ∈ U, ‖r y-v y‖ ≤ e)
    {x : H} (hx : x ∈ U) :
    ‖jointRiccatiLeftCoefficient d r x-jointRiccatiLeftCoefficient d v x‖ ≤ 3*e := by
  have he : jointRiccatiLeftCoefficient d r x-jointRiccatiLeftCoefficient d v x =
      2*(r x-v x)-(jointAxialMean d r x-jointAxialMean d v x) := by
    unfold jointRiccatiLeftCoefficient
    ring
  rw [he]
  calc
    _ ≤ ‖2*(r x-v x)‖+‖jointAxialMean d r x-jointAxialMean d v x‖ :=
      norm_sub_le _ _
    _ ≤ 2*e+e := by
      rw [norm_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact add_le_add (mul_le_mul_of_nonneg_left (hDiff x hx) (by norm_num))
        (norm_jointAxialMean_sub_le hShift hr hv hx hDiff)
    _ = _ := by ring

/-- At the real characteristic oval the reference average is one.
The positive root supplies an actual complex collar for the left
coefficient, with fixed upper and lower bounds. -/
theorem exists_positiveReferenceLeftCoefficientCollar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {K : Set E} (hK : IsCompact K) {S : Set (ℂ × E)} (hS : IsOpen S)
    (hShift : ∀ x ∈ S, ∀ t : ℝ, x+(t : ℂ) • axialUnit ∈ S)
    {v : ℂ × E → ℂ} (hv : DifferentiableOn ℂ v S)
    (hvP : Function.Periodic v axialUnit) {c : ℝ} (hc : 0 < c)
    (hCore : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, ((t : ℂ), z) ∈ S)
    (hRoot : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, c ≤ (v ((t : ℂ), z)).re)
    (hMean : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, jointAxialMean axialUnit v ((t : ℂ), z) = 1) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧ periodicSymbolNeighborhood ρ K ⊆ S ∧
      ∀ x ∈ periodicSymbolNeighborhood ρ K,
        c ≤ (jointRiccatiLeftCoefficient axialUnit v x).re ∧
          ‖jointRiccatiLeftCoefficient axialUnit v x‖ ≤ B := by
  let q := jointRiccatiLeftCoefficient axialUnit v
  have hqP : Function.Periodic q axialUnit := fun x =>
    jointRiccatiLeftCoefficient_periodic (U := univ)
      (fun _ _ _ => mem_univ _) (fun y _ => hvP y) (mem_univ x)
  have hq : ContinuousOn q S :=
    (differentiableOn_jointRiccatiLeftCoefficient hS hShift hv).continuousOn
  have hqRe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : E) (hz : z ∈ K) :
      2*c ≤ (q ((t : ℂ), z)).re := by
    have h := hRoot t ht z hz
    have hTwoRe : (2 : ℂ).re = 2 := by norm_num
    have hTwoIm : (2 : ℂ).im = 0 := by norm_num
    simp only [q,jointRiccatiLeftCoefficient,hMean t ht z hz,Complex.sub_re,Complex.add_re,
      Complex.one_re,Complex.mul_re,hTwoRe,hTwoIm,zero_mul,sub_zero]
    linarith
  obtain ⟨ρ,B,hρ,hB,hSub,hQ⟩ :=
    exists_periodicSymbolNeighborhood hK hS hShift hq hqP (by positivity : 0 < 2*c) hCore hqRe
  exact ⟨ρ,B,hρ,hB,hSub,fun x hx => ⟨by linarith [(hQ x hx).1],(hQ x hx).2⟩⟩

/-- The left factor remains uniformly positive on the same collar
after the Riccati correction and a small imaginary momentum shift. -/
theorem positiveRiccatiLeftCoefficient_after_tilt
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U : Set H} {d x : H} (hx : x ∈ U)
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r v : H → ℂ} (hr : ContinuousOn r U) (hv : ContinuousOn v U)
    {c e : ℝ} (hReference : c ≤ (jointRiccatiLeftCoefficient d v x).re)
    (hDiff : ∀ y ∈ U, ‖r y-v y‖ ≤ e) (he : 3*e ≤ c/4)
    {η : ℂ} (hη : -c/4 ≤ η.im) :
    c/2 ≤ (jointRiccatiLeftCoefficient d r x-Complex.I*η).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (norm_jointRiccatiLeftCoefficient_sub_le hShift hr hv hDiff hx))).1
  rw [Complex.sub_re] at h
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
  linarith

end PeriodicAcoustic.Class20
