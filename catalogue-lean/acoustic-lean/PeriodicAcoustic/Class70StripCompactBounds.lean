import PeriodicAcoustic.Class70StripFourierBox
import Mathlib.Algebra.Order.Floor.Ring

/-! A continuous lattice-periodic symbol is uniformly bounded on each
closed product strip strictly inside its domain. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class70

theorem exists_norm_le_closed_coordinateStrip
    (F : (Fin 3 → ℂ) → ℂ) (w ρ : Fin 3 → ℝ)
    (hWidth : ∀ j, ρ j < w j)
    (hF : ContinuousOn F (coordinateStrip w))
    (hPer : ∀ (z : Fin 3 → ℂ) (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      F (z+(fun j => (n j : ℂ))) = F z) :
    ∃ M > 0, ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) → ‖F z‖ ≤ M := by
  let P := Fin 3 → ℝ
  let B := Icc (0 : P) 1 ×ˢ Icc (-ρ) ρ
  let L (p : P × P) := stripHeightLift p.2 p.1
  have hBC : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hLC : Continuous L := by
    apply continuous_pi
    intro j
    exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)).mul continuous_const)
  have hL (p : P × P) (hp : p ∈ B) : L p ∈ coordinateStrip w := by
    intro j
    rw [show (L p j).im = p.2 j from stripHeightLift_im _ _ _]
    exact (abs_le.mpr ⟨hp.2.1 j,hp.2.2 j⟩).trans_lt (hWidth j)
  have hc : IsCompact ((F ∘ L) '' B) := hBC.image_of_continuousOn (hF.comp hLC.continuousOn hL)
  obtain ⟨M,hM,hBound⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨M,hM,fun z hz => ?_⟩
  let n (j : Fin 3) := ⌊(z j).re⌋
  let t (j : Fin 3) := (z j).re-(n j : ℝ)
  let s (j : Fin 3) := (z j).im
  have ht : t ∈ Icc (0 : P) 1 := by
    refine ⟨fun j => sub_nonneg.mpr (Int.floor_le (z j).re),fun j => ?_⟩
    have h := Int.lt_floor_add_one (z j).re
    change (z j).re-(⌊(z j).re⌋ : ℝ) ≤ 1
    linarith only [h]
  have hs : s ∈ Icc (-ρ) ρ := ⟨fun j => (abs_le.mp (hz j)).1,fun j => (abs_le.mp (hz j)).2⟩
  have hts : (t,s) ∈ B := ⟨ht,hs⟩
  have hPeriod := hPer (L (t,s)) n (hL (t,s) hts)
  have hEq : L (t,s)+(fun j => (n j : ℂ)) = z := by
    funext j
    apply Complex.ext
    · simp only [Pi.add_apply,L,stripHeightLift,t,s,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero]
      ring
    · simp only [Pi.add_apply,L,stripHeightLift,t,s,Complex.add_im,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_im,Complex.I_re,Complex.I_im,
        mul_zero,mul_one,zero_add,add_zero]
  rw [hEq] at hPeriod
  rw [hPeriod]
  exact hBound _ (mem_image_of_mem _ hts)

end PeriodicAcoustic.Class70
