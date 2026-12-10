import PeriodicAcoustic.Class70StretchedStrip
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Floor.Ring

/-! A positive periodic analytic coefficient stays uniformly in the
right half-plane on one smaller complex strip. -/

noncomputable section

open Set Filter Metric

namespace PeriodicAcoustic.Class70

theorem isOpen_coordinateStrip (w : Fin 3 → ℝ) : IsOpen (coordinateStrip w) := by
  have he : coordinateStrip w = ⋂ i : Fin 3, {z : Fin 3 → ℂ | |(z i).im| < w i} := by
    ext z
    simp only [coordinateStrip,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    ((Complex.continuous_im.comp (continuous_apply i)).abs).isOpen_preimage _ isOpen_Iio

theorem exists_positive_real_part_coordinateStrip
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (α : (Fin 3 → ℂ) → ℂ) (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hPer : ∀ (z : Fin 3 → ℂ) (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      α (z+(fun i => (n i : ℂ))) = α z)
    (hPos : ∀ t : Fin 3 → ℝ, 0 < (α (fun i => (t i : ℂ))).re) :
    ∃ ρ > 0, ∃ m > 0, coordinateStrip (fun _ => ρ) ⊆ coordinateStrip w ∧
      ∀ z ∈ coordinateStrip (fun _ => ρ), m ≤ (α z).re := by
  let F (t : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (t i : ℂ)
  let B := Icc (0 : Fin 3 → ℝ) 1
  let K := F '' B
  have hF : Continuous F := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hK : IsCompact K := isCompact_Icc.image hF
  have hKne : K.Nonempty := ⟨F 0,mem_image_of_mem F ⟨le_rfl,fun _ => zero_le_one⟩⟩
  have hKs : K ⊆ coordinateStrip w := by
    rintro _ ⟨t,_,rfl⟩ i
    simpa only [F,Complex.ofReal_im,abs_zero] using hw i
  have hReCont : ContinuousOn (fun z => (α z).re) K := by
    intro z hz
    exact (Complex.continuous_re.continuousAt.comp (hα z (hKs hz)).continuousAt).continuousWithinAt
  obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hKne hReCont
  have hPos₀ : 0 < (α z₀).re := by
    obtain ⟨t,_,rfl⟩ := hz₀
    exact hPos t
  let m := (α z₀).re/2
  have hm : 0 < m := by dsimp only [m]; positivity
  let U := coordinateStrip w ∩ {z | m < (α z).re}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem ((isOpen_coordinateStrip w).mem_nhds hz.1)
      ((Complex.continuous_re.continuousAt.comp (hα z hz.1).continuousAt)
        (Ioi_mem_nhds hz.2))
  have hKU : K ⊆ U := fun z hz =>
    ⟨hKs hz,(half_lt_self hPos₀).trans_le (hmin hz)⟩
  obtain ⟨ρ,hρ,hTube⟩ := hK.exists_thickening_subset_open hU hKU
  have hTransport (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (fun _ => ρ)) :
      z ∈ coordinateStrip w ∧ m ≤ (α z).re := by
    let n : Fin 3 → ℤ := fun i => ⌊(z i).re⌋
    let y : Fin 3 → ℂ := z - fun i => (n i : ℂ)
    let t : Fin 3 → ℝ := fun i => (z i).re-(n i : ℝ)
    have ht : t ∈ B := by
      refine ⟨fun i => ?_,fun i => ?_⟩
      · exact sub_nonneg.mpr (Int.floor_le (z i).re)
      · have hi := Int.lt_floor_add_one (z i).re
        change (z i).re-(⌊(z i).re⌋ : ℝ) ≤ 1
        linarith only [hi]
    have hyIm (i : Fin 3) : (y i).im = (z i).im := by
      simp only [y,Pi.sub_apply,Complex.sub_im,Complex.intCast_im,sub_zero]
    have hDist : dist y (F t) < ρ := by
      rw [dist_eq_norm,pi_norm_lt_iff hρ]
      intro i
      have hi : (y-F t) i = ((z i).im : ℂ)*Complex.I := by
        apply Complex.ext
        · simp only [Pi.sub_apply,Complex.sub_re,F,Complex.ofReal_re,y,t,Complex.intCast_re,
            Complex.mul_re,Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_self]
        · simp only [Pi.sub_apply,Complex.sub_im,F,Complex.ofReal_im,sub_zero,hyIm,
            Complex.mul_im,Complex.I_im,Complex.ofReal_re,Complex.I_re,mul_one,zero_mul,add_zero]
      rw [hi,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hz i
    have hy : y ∈ U := hTube (mem_thickening_iff.mpr ⟨F t,mem_image_of_mem F ht,hDist⟩)
    have hyz : y+(fun i => (n i : ℂ)) = z := sub_add_cancel z _
    have hEq : α z = α y := by rw [← hyz,hPer y n hy.1]
    refine ⟨fun i => (hyIm i) ▸ hy.1 i,?_⟩
    rw [hEq]
    exact hy.2.le
  exact ⟨ρ,hρ,m,hm,fun z hz => (hTransport z hz).1,fun z hz => (hTransport z hz).2⟩

end PeriodicAcoustic.Class70
