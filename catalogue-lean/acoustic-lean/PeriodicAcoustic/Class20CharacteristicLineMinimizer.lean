import PeriodicAcoustic.Class20CharacteristicOval
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Each affine line transverse to the radial direction has exactly
one stationary point of the averaged characteristic norm. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Class20

/-- The tangency equation has exactly one root on a fixed affine line
that does not contain the radial origin. -/
theorem existsUnique_stationary_averagedTransverseLine
    (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hElliptic : ∀ t (z : ℝ × ℝ), z ≠ 0 → 0 < transverseQuadratic (a t) (b t) (c t) z)
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, D ≤ a t*c t-(b t)^2)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ,
      A*‖z‖^2 ≤ transverseQuadratic (a t) (b t) (c t) z ∧
      transverseQuadratic (a t) (b t) (c t) z ≤ B*‖z‖^2)
    {x u : ℝ × ℝ} (hu : u ≠ 0) (hCross : x.1*u.2-x.2*u.1 ≠ 0) :
    ∃! s : ℝ, deriv (fun t : ℝ => averagedTransverseNorm a b c (x+t • u)) s = 0 := by
  let J := averagedTransverseNorm a b c
  let F (t : ℝ) := J (x+t • u)
  let α := Real.sqrt A
  have hα : 0 < α := Real.sqrt_pos.mpr hA
  have hU : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hLB (z : ℝ × ℝ) : α*‖z‖ ≤ J z :=
    (averagedTransverseNorm_bounds a b c ha hb hc hA.le hB.le hQ z).1
  have hD₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ a t*c t-(b t)^2 :=
    hD.le.trans (hDet t ht)
  have hJ : Continuous J := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt B,Real.sqrt_nonneg _⟩) ?_).continuous
    intro x y
    simp only [dist_eq_norm]
    change ‖J x-J y‖ ≤ Real.sqrt B*‖x-y‖
    exact averagedTransverseNorm_sub_le a b c ha hb hc hB.le hD₀
      (fun t ht z => ⟨(mul_nonneg hA.le (sq_nonneg _)).trans (hQ t ht z).1,(hQ t ht z).2⟩) x y
  have hF : Continuous F := hJ.comp (by fun_prop)
  have hCrossShift (t : ℝ) :
      (x+t • u).1*u.2-(x+t • u).2*u.1 = x.1*u.2-x.2*u.1 := by
    change (x.1+t*u.1)*u.2-(x.2+t*u.2)*u.1 = _
    ring
  have hCurv (s : ℝ) : 0 < deriv (deriv F) s := by
    have hs : x+s • u ≠ 0 := by
      intro he
      have h := hCrossShift s
      rw [he] at h
      apply hCross
      simpa using h.symm
    obtain ⟨hPos,hBound⟩ := averagedTransverseNorm_line_secondDerivative_lower a b c ha hb hc hElliptic
      hs hD (abs_pos.mpr hCross) hDet
      (fun t ht => (hQ t ht (x+s • u)).2) (by rw [hCrossShift])
    have h := hPos.trans_le hBound
    have he : (fun t : ℝ => J (x+s • u+t • u)) = fun t => F (t+s) := by
      funext t
      simp only [F,add_smul,add_assoc,add_comm t s]
    change 0 < deriv (deriv (fun t : ℝ => J (x+s • u+t • u))) 0 at h
    rw [he,show deriv (fun t => F (t+s)) = (fun t => deriv F (t+s)) from
      funext (deriv_comp_add_const F s),deriv_comp_add_const,zero_add] at h
    exact h
  have hStrict : StrictMono (deriv F) := strictMono_of_deriv_pos hCurv
  let L := (F 0+α*‖x‖+1)/(α*‖u‖)
  have hF0 : 0 ≤ F 0 := (mul_nonneg hα.le (norm_nonneg _)).trans (hLB (x+(0 : ℝ) • u))
  have hL : 0 < L := by dsimp [L]; positivity
  have hLe (t : ℝ) (ht : t ∉ Icc (-L) L) : F 0 ≤ F t := by
    have hL1 : L ≤ |t| := by
      by_contra! h
      exact ht ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
    have hMove : |t| *‖u‖ ≤ ‖x+t • u‖+‖x‖ := by
      have h := norm_sub_le (x+t • u) x
      rw [add_comm x (t • u),add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at h
      simpa only [add_comm (t • u) x] using h
    have hMul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hL1 hU.le).trans hMove) hα.le
    have hConst : α*(L*‖u‖) = F 0+α*‖x‖+1 := by
      dsimp only [L]
      field_simp [hα.ne',hU.ne']
    rw [hConst] at hMul
    have hLow := hLB (x+t • u)
    change α*‖x+t • u‖ ≤ F t at hLow
    linarith
  have h0 : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith,hL.le⟩
  obtain ⟨s,hs,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ hF.continuousOn
  have hAll (t : ℝ) : F s ≤ F t := by
    by_cases ht : t ∈ Icc (-L) L
    · exact hMin ht
    · exact (hMin h0).trans (hLe t ht)
  have hLocal : IsLocalMin F s := Eventually.of_forall hAll
  refine ⟨s,hLocal.deriv_eq_zero,fun t ht => hStrict.injective ?_⟩
  exact ht.trans hLocal.deriv_eq_zero.symm

end PeriodicAcoustic.Class20
