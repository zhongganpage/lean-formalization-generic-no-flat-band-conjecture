import PeriodicAcoustic.Class47ParabolicTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A second-order Peano expansion for smooth two-parameter factors. -/

noncomputable section

open Asymptotics Filter Metric Set
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class47

private abbrev PhasePlane := ℝ × ℝ

private theorem secondOrderPeano {f : PhasePlane → ℂ} (hf : ContDiff ℝ 2 f) :
    let D := fderiv ℝ f
    let B := fderiv ℝ D 0
    (fun x => f x-(f 0+D 0 x+(1/2:ℝ) • B x x)) =o[𝓝 (0 : PhasePlane)] (fun x => ‖x‖^2) := by
  dsimp only
  let D := fderiv ℝ f
  let B := fderiv ℝ D 0
  have hCD : ContDiff ℝ 1 D := hf.fderiv_right (by norm_num)
  have hDD : HasFDerivAt D B 0 := (hCD.differentiable one_ne_zero 0).hasFDerivAt
  refine IsLittleO.of_bound ?_
  intro ε hε
  have hApprox : ∀ᶠ x in 𝓝 (0 : PhasePlane), ‖D x-D 0-B x‖ ≤ ε*‖x‖ := by
    simpa only [sub_zero] using hDD.isLittleO.bound hε
  obtain ⟨r,hr,hNear⟩ := Metric.mem_nhds_iff.mp hApprox
  filter_upwards [Metric.ball_mem_nhds (0 : PhasePlane) hr] with x hx
  let R (t : ℝ) := f (t • x)-t • D 0 x-(t^2/2) • B x x
  let R' (t : ℝ) := (D (t • x)-D 0-B (t • x)) x
  have hLine (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const x
  have hDeriv (t : ℝ) : HasDerivAt R (R' t) t := by
    have ht := ((hf.differentiable (by norm_num) (t • x)).hasFDerivAt.comp_hasDerivAt t (hLine t))
    have hLin : HasDerivAt (fun y : ℝ => y • D 0 x) (D 0 x) t := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const (D 0 x)
    have hQuad : HasDerivAt (fun y : ℝ => (y^2/2) • B x x) (t • B x x) t := by
      have h := (((hasDerivAt_id t).pow 2).div_const 2).smul_const (B x x)
      have heq : (2:ℝ)*t/2 = t := by ring
      simpa only [Pi.pow_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one,heq] using h
    have h := (ht.sub hLin).sub hQuad
    change HasDerivAt R (D (t • x) x-D 0 x-t • B x x) t at h
    simpa only [R',map_smul,sub_apply,smul_apply] using h
  have hR (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖R' t‖ ≤ ε*‖x‖^2 := by
    have hNorm : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
    have htX : t • x ∈ Metric.ball (0 : PhasePlane) r := by
      simpa only [Metric.mem_ball,dist_zero_right] using hNorm.trans_lt
        (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
    have hBound := hNear htX
    change ‖D (t • x)-D 0-B (t • x)‖ ≤ ε*‖t • x‖ at hBound
    change ‖(D (t • x)-D 0-B (t • x)) x‖ ≤ ε*‖x‖^2
    refine ((D (t • x)-D 0-B (t • x)).le_opNorm x).trans ?_
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hBound.trans (mul_le_mul_of_nonneg_left hNorm hε.le)) (norm_nonneg x)
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Icc (0:ℝ) 1) (x := (0:ℝ)) (y := 1) (C := ε*‖x‖^2)
      (fun t _ => (hDeriv t).differentiableAt) (fun t ht => by rw [(hDeriv t).deriv]; exact hR t ht)
      (convex_Icc _ _) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  have hEq : R 1 - R 0 = f x-(f 0+D 0 x+(1/2:ℝ) • B x x) := by
    simp only [R,one_smul,zero_smul,sub_zero,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    abel
  rw [hEq,norm_sub_rev 1 0] at hMean
  simpa only [zero_sub,norm_neg,norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg ‖x‖)] using hMean

/-- A C² complex-valued factor supplies the exact Taylor data needed
by the parabolic Schur tests, including both actual directional
derivatives at the crossing. -/
theorem exists_schurBivariateTaylor₂_of_contDiff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) :
    ∃ T : SchurBivariateTaylor₂ f,
      T.constant = f (0,0) ∧ T.axial = fderiv ℝ f (0,0) (1,0) ∧
        T.transverse = fderiv ℝ f (0,0) (0,1) := by
  let X := ℝ × ℝ
  let axial : X := (1,0)
  let transverse : X := (0,1)
  let A := fderiv ℝ f 0
  let B := (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) 0
  have hPoint (x : X) : x = x.1 • axial+x.2 • transverse := by
    rcases x with ⟨s,t⟩
    change (s,t) = (s*1,s*0)+(t*0,t*1)
    simp
  have hP (x : X) : f 0+A x+B x x = f (0,0)+(x.1:ℂ)*A axial+
      (x.2:ℂ)*A transverse+(x.1:ℂ)^2*B axial axial+
      (x.1:ℂ)*(x.2:ℂ)*(B axial transverse+B transverse axial)+(x.2:ℂ)^2*B transverse transverse := by
    rw [show A x = (x.1:ℂ)*A axial+(x.2:ℂ)*A transverse from by
      conv_lhs => rw [hPoint x]
      simp only [map_add,map_smul,Complex.real_smul]]
    rw [show B x x = B (x.1 • axial+x.2 • transverse) (x.1 • axial+x.2 • transverse) from
      congrArg (fun y => B y y) (hPoint x)]
    simp only [map_add,map_smul,add_apply,smul_apply,Complex.real_smul,
      show f (0,0) = f 0 from rfl]
    ring
  refine ⟨⟨f (0,0),A axial,A transverse,B axial axial,B axial transverse+B transverse axial,
    B transverse transverse,?_⟩,rfl,rfl,rfl⟩
  simp_rw [← hP]
  change (fun x : X => f x-(f 0+A x+B x x)) =o[𝓝 (0 : X)] (fun x => ‖x‖^2)
  exact secondOrderPeano hf

end PeriodicAcoustic.Class47
