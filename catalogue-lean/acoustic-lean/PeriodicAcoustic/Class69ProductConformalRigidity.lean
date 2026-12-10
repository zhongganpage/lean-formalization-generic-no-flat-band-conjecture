import PeriodicAcoustic.Class69MarkedRectangleRigidity

/-! Separate optical reparametrizations turn each marked product metric
into its constant rectangle and preserve the lattice marking. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace PeriodicAcoustic.Class69

structure PositiveMarkedAxis where
  profile : ℝ → ℝ
  smooth : ContDiff ℝ ∞ profile
  positive : ∀ t, 0 < profile t
  periodic : Function.Periodic profile 1

namespace PositiveMarkedAxis

def length (p : PositiveMarkedAxis) : ℝ := ∫ x in (0:ℝ)..1, p.profile x

theorem length_pos (p : PositiveMarkedAxis) : 0 < p.length :=
  intervalIntegral.intervalIntegral_pos_of_pos (p.smooth.continuous.intervalIntegrable _ _)
    p.positive zero_lt_one

def optical (p : PositiveMarkedAxis) : AxialOpticalChart (fun x => p.profile x/p.length) :=
  axialChartOfMeanOne _
    (p.smooth.div contDiff_const (fun _ => p.length_pos.ne'))
    (fun x => div_pos (p.positive x) p.length_pos)
    (fun x => congrArg (fun a => a/p.length) (p.periodic x))
    (by rw [intervalIntegral.integral_div]; exact div_self p.length_pos.ne')

private theorem optical_forward_add_one (p : PositiveMarkedAxis) (x : ℝ) :
    p.optical.map (x+1) = p.optical.map x+1 := by simpa using p.optical.forward_add_int x 1

private theorem optical_inverse_add_one (p : PositiveMarkedAxis) (x : ℝ) :
    p.optical.map.symm (x+1) = p.optical.map.symm x+1 := by simpa using p.optical.inverse_add_int x 1

private theorem optical_inverse_hasDerivAt (p : PositiveMarkedAxis) (x : ℝ) :
    HasDerivAt (p.optical.map.symm : ℝ → ℝ)
      (p.length/p.profile (p.optical.map.symm x)) x := by
  simpa only [inv_div] using p.optical.inverse_deriv x
    (div_pos (p.positive _) p.length_pos).ne'

end PositiveMarkedAxis

private theorem fderiv_separateAxes (f g : ℝ → ℝ) (z w : ℝ × ℝ) (a b : ℝ)
    (hf : HasDerivAt f a z.1) (hg : HasDerivAt g b z.2) :
    fderiv ℝ (fun y : ℝ × ℝ => (f y.1,g y.2)) z w = (a*w.1,b*w.2) := by
  have h₁ := hf.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₂ := hg.comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hd := h₁.prodMk h₂
  change HasFDerivAt (fun y : ℝ × ℝ => (f y.1,g y.2)) _ z at hd
  rw [hd.fderiv]
  rfl

/-- Equality of the aspect ratios for mark-preserving conformal maps
between positive smooth product metrics. The field relation is written
as orthogonality and the ratio of the two column lengths. -/
theorem product_marked_ratio_eq
    (p q P Q : PositiveMarkedAxis)
    (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ ∞ F)
    (hm₁ : ∀ z, F (z.1+1,z.2) = ((F z).1+1,(F z).2))
    (hm₂ : ∀ z, F (z.1,z.2+1) = ((F z).1,(F z).2+1))
    (hConformal : ∀ z,
      let X := fderiv ℝ F z (1,0)
      let Y := fderiv ℝ F z (0,1)
      let a := P.profile (F z).1*X.1
      let b := Q.profile (F z).2*X.2
      let c := P.profile (F z).1*Y.1
      let d := Q.profile (F z).2*Y.2
      0 < a^2+b^2 ∧ a*c+b*d = 0 ∧
      c^2+d^2 = (q.profile z.2/p.profile z.1)^2*(a^2+b^2)) :
    Q.length/P.length = q.length/p.length := by
  let S (z : ℝ × ℝ) := (p.optical.map.symm z.1,q.optical.map.symm z.2)
  let T (z : ℝ × ℝ) := (P.optical.map z.1,Q.optical.map z.2)
  let H := T ∘ F ∘ S
  have hS : ContDiff ℝ ∞ S :=
    (p.optical.inverse_smooth.comp contDiff_fst).prodMk (q.optical.inverse_smooth.comp contDiff_snd)
  have hT : ContDiff ℝ ∞ T :=
    (P.optical.forward_smooth.comp contDiff_fst).prodMk (Q.optical.forward_smooth.comp contDiff_snd)
  have hH : ContDiff ℝ ∞ H := hT.comp (hF.comp hS)
  have hHmark₁ (z : ℝ × ℝ) : H (z.1+1,z.2) = ((H z).1+1,(H z).2) := by
    have hS₁ : S (z.1+1,z.2) = ((S z).1+1,(S z).2) := by
      simp only [S,p.optical_inverse_add_one]
    change T (F (S (z.1+1,z.2))) = ((T (F (S z))).1+1,(T (F (S z))).2)
    rw [hS₁,hm₁]
    simp only [T,P.optical_forward_add_one]
  have hHmark₂ (z : ℝ × ℝ) : H (z.1,z.2+1) = ((H z).1,(H z).2+1) := by
    have hS₂ : S (z.1,z.2+1) = ((S z).1,(S z).2+1) := by
      simp only [S,q.optical_inverse_add_one]
    change T (F (S (z.1,z.2+1))) = ((T (F (S z))).1,(T (F (S z))).2+1)
    rw [hS₂,hm₂]
    simp only [T,Q.optical_forward_add_one]
  refine rectangular_marked_ratio_eq H hH P.length Q.length (q.length/p.length)
    P.length_pos Q.length_pos (div_pos q.length_pos p.length_pos) ?_ ?_ ?_
  · intro y
    have h := congrArg Prod.fst (hHmark₁ (0,y))
    simp only [zero_add] at h
    linarith
  · intro x
    have h := congrArg Prod.snd (hHmark₂ (x,0))
    simp only [zero_add] at h
    linarith
  · intro z
    let x := S z
    let y := F x
    let A := p.length/p.profile x.1
    let B := q.length/q.profile x.2
    let X := fderiv ℝ F x (1,0)
    let Y := fderiv ℝ F x (0,1)
    have hChain (w : ℝ × ℝ) :
        fderiv ℝ H z w = fderiv ℝ T y (fderiv ℝ F x (fderiv ℝ S z w)) := by
      have h := ((hT.differentiable (by simp) y).hasFDerivAt.comp x
        (hF.differentiable (by simp) x).hasFDerivAt).comp z
        (hS.differentiable (by simp) z).hasFDerivAt
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w) h.fderiv
    have hSder (w : ℝ × ℝ) : fderiv ℝ S z w = (A*w.1,B*w.2) :=
      fderiv_separateAxes _ _ z w A B (p.optical_inverse_hasDerivAt _) (q.optical_inverse_hasDerivAt _)
    have hTder (w : ℝ × ℝ) : fderiv ℝ T y w =
        (P.profile y.1/P.length*w.1,Q.profile y.2/Q.length*w.2) :=
      fderiv_separateAxes _ _ y w _ _ (P.optical.deriv _) (Q.optical.deriv _)
    have hFirst : fderiv ℝ H z (1,0) =
        (P.profile y.1/P.length*(A*X.1),Q.profile y.2/Q.length*(A*X.2)) := by
      rw [hChain,hSder,hTder]
      simp only [mul_one,mul_zero]
      have h := (fderiv ℝ F x).map_smul A ((1:ℝ),(0:ℝ))
      change (fderiv ℝ F x) (A*1,A*0) = A • X at h
      rw [mul_one,mul_zero] at h
      rw [h]
      rfl
    have hSecond : fderiv ℝ H z (0,1) =
        (P.profile y.1/P.length*(B*Y.1),Q.profile y.2/Q.length*(B*Y.2)) := by
      rw [hChain,hSder,hTder]
      simp only [mul_one,mul_zero]
      have h := (fderiv ℝ F x).map_smul B ((0:ℝ),(1:ℝ))
      change (fderiv ℝ F x) (B*0,B*1) = B • Y at h
      rw [mul_one,mul_zero] at h
      rw [h]
      rfl
    have hpw (v : ℝ) : P.length*(P.profile y.1/P.length*v) = P.profile y.1*v := by
      field_simp [P.length_pos.ne']
    have hqw (v : ℝ) : Q.length*(Q.profile y.2/Q.length*v) = Q.profile y.2*v := by
      field_simp [Q.length_pos.ne']
    obtain ⟨hpos,hort,hrel⟩ := hConformal x
    change _ < (P.length*(fderiv ℝ H z (1,0)).1)^2+(Q.length*(fderiv ℝ H z (1,0)).2)^2 ∧ _
    rw [hFirst,hSecond]
    dsimp only
    simp only [hpw,hqw,mul_left_comm (P.profile y.1),mul_left_comm (Q.profile y.2)]
    have hA : 0 < A := div_pos p.length_pos (p.positive _)
    have hRatio : B^2*(q.profile x.2/p.profile x.1)^2 = (q.length/p.length)^2*A^2 := by
      dsimp only [A,B]
      field_simp [(p.positive x.1).ne',(q.positive x.2).ne',p.length_pos.ne']
    refine ⟨?_,?_,?_⟩
    · calc
        0 < A^2*((P.profile y.1*X.1)^2+(Q.profile y.2*X.2)^2) := mul_pos (sq_pos_of_pos hA) hpos
        _ = _ := by ring
    · change A*(P.profile y.1*X.1)*(B*(P.profile y.1*Y.1)) +
        A*(Q.profile y.2*X.2)*(B*(Q.profile y.2*Y.2)) = 0
      linear_combination A*B*hort
    · change (P.profile y.1*Y.1)^2+(Q.profile y.2*Y.2)^2 =
        (q.profile x.2/p.profile x.1)^2*((P.profile y.1*X.1)^2+(Q.profile y.2*X.2)^2) at hrel
      calc
        _ = B^2*((P.profile y.1*Y.1)^2+(Q.profile y.2*Y.2)^2) := by ring
        _ = _ := by rw [hrel,← mul_assoc,hRatio]; ring

end PeriodicAcoustic.Class69

