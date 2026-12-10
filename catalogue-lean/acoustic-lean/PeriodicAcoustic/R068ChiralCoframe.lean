import PeriodicAcoustic.R068ChiralFrame
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FieldSimp

/-! A positive chiral momentum frame spans the local tangent plane.
Each one-form dual to the commuting frame is closed. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Remark068

theorem momentum_frame_spans_of_pos (V W : LocalPlane → LocalPlane) (x : LocalPlane)
    (hPos : ∀ p : LocalPlane, p ≠ 0 →
      0 < linearMomentum V (x,p)^2 + linearMomentum W (x,p)^2) :
    ∀ u : LocalPlane, ∃ a b : ℝ, u = a • V x + b • W x := by
  let v := V x
  let w := W x
  let d : ℝ := v.1*w.2-v.2*w.1
  have hPerp (a : LocalPlane) (ha : a ≠ 0) : (-a.2,a.1) ≠ (0 : LocalPlane) := by
    intro h
    apply ha
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    ext <;> simp_all
  have hDet : d ≠ 0 := by
    intro he
    by_cases hv : v = 0
    · by_cases hw : w = 0
      · have h := hPos (1,0) (by simp)
        change 0 < (v.1*1 + v.2*0)^2 + (w.1*1 + w.2*0)^2 at h
        simp [hv,hw] at h
      · have h := hPos (-w.2,w.1) (hPerp _ hw)
        change 0 < (v.1*(-w.2)+v.2*w.1)^2 + (w.1*(-w.2)+w.2*w.1)^2 at h
        have h' : w.1*(-w.2)+w.2*w.1 = 0 := by ring
        rw [hv,h'] at h
        norm_num at h
    · have h := hPos (-v.2,v.1) (hPerp _ hv)
      change 0 < (v.1*(-v.2)+v.2*v.1)^2 + (w.1*(-v.2)+w.2*v.1)^2 at h
      have hv' : v.1*(-v.2)+v.2*v.1 = 0 := by ring
      have hw' : w.1*(-v.2)+w.2*v.1 = d := by dsimp only [d]; ring
      rw [hv',hw',he] at h
      norm_num at h
  intro u
  let a : ℝ := (u.1*w.2-u.2*w.1)/d
  let b : ℝ := (v.1*u.2-v.2*u.1)/d
  refine ⟨a,b,?_⟩
  ext
  · change u.1 = a*v.1 + b*w.1
    dsimp only [a,b]
    field_simp [hDet]
    dsimp only [d]
    ring
  · change u.2 = a*v.2 + b*w.2
    dsimp only [a,b]
    field_simp [hDet]
    dsimp only [d]
    ring

/-- Evaluating a differentiable one-form on a vector field with constant
pairing determines its derivative by the product rule. -/
theorem derivative_coframe_pairing {θ : LocalPlane → LocalPlane →L[ℝ] ℝ}
    {V : LocalPlane → LocalPlane} {x : LocalPlane} {c : ℝ}
    (hθ : DifferentiableAt ℝ θ x) (hV : DifferentiableAt ℝ V x)
    (hPair : (fun y => θ y (V y)) =ᶠ[𝓝 x] fun _ => c) (a : LocalPlane) :
    (fderiv ℝ θ x a) (V x) = -θ x (fderiv ℝ V x a) := by
  have h := hPair.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hθ hV,fderiv_fun_const] at h
  have h₁ := congrArg (fun L : LocalPlane →L[ℝ] ℝ => L a) h
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Pi.zero_apply,zero_apply] at h₁
  linarith

/-- Every local one-form dual to a commuting frame is closed, stated as
the symmetry of the actual derivative of its coefficient map. -/
theorem commuting_frame_dual_closed_at {θ : LocalPlane → LocalPlane →L[ℝ] ℝ}
    {V W : LocalPlane → LocalPlane} {x : LocalPlane} {c₁ c₂ : ℝ}
    (hθ : DifferentiableAt ℝ θ x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x)
    (hSpan : ∀ u : LocalPlane, ∃ a b : ℝ, u = a • V x + b • W x)
    (hVPair : (fun y => θ y (V y)) =ᶠ[𝓝 x] fun _ => c₁)
    (hWPair : (fun y => θ y (W y)) =ᶠ[𝓝 x] fun _ => c₂)
    (hBr : VectorField.lieBracket ℝ V W x = 0)
    (u v : LocalPlane) :
    (fderiv ℝ θ x u) v = (fderiv ℝ θ x v) u := by
  have hVW : (fderiv ℝ θ x (V x)) (W x) = (fderiv ℝ θ x (W x)) (V x) := by
    rw [derivative_coframe_pairing hθ hW hWPair, derivative_coframe_pairing hθ hV hVPair]
    exact congrArg (fun z => -θ x z) (sub_eq_zero.mp hBr)
  obtain ⟨a,b,rfl⟩ := hSpan u
  obtain ⟨c,d,rfl⟩ := hSpan v
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hVW]
  ring

theorem calibrated_chiral_dual_closed_at {θ : LocalPlane → LocalPlane →L[ℝ] ℝ}
    {V W : LocalPlane → LocalPlane} {x : LocalPlane} {c₁ c₂ : ℝ}
    (hθ : DifferentiableAt ℝ θ x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x)
    (hPos : ∀ p : LocalPlane, p ≠ 0 →
      0 < linearMomentum V (x,p)^2 + linearMomentum W (x,p)^2)
    (hVPair : (fun y => θ y (V y)) =ᶠ[𝓝 x] fun _ => c₁)
    (hWPair : (fun y => θ y (W y)) =ᶠ[𝓝 x] fun _ => c₂)
    (hCommute : ∀ p : LocalPlane,
      canonicalPoisson (chiralReal (linearMomentum V) (linearMomentum W))
        (chiralImag (linearMomentum V) (linearMomentum W)) (x,p) = 0)
    (u v : LocalPlane) :
    (fderiv ℝ θ x u) v = (fderiv ℝ θ x v) u :=
  commuting_frame_dual_closed_at hθ hV hW (momentum_frame_spans_of_pos V W x hPos)
    hVPair hWPair (chiral_momentum_frame_commutes hV hW hPos hCommute) u v

end PeriodicAcoustic.Remark068
