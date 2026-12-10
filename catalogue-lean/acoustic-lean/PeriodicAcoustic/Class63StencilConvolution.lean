import PeriodicAcoustic.Class63LiftStencil

/-! Pointwise actions of exact finite transverse Fourier stencils. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

def transverseStencilAction (L : TransverseStencil) (v : TransverseMode → ℂ)
    (m : TransverseMode) : ℂ := (L.map (fun p => p.2.toComplex*v (m-p.1))).sum

theorem transverseStencilAction_append (L R : TransverseStencil) (v : TransverseMode → ℂ) (m : TransverseMode) :
    transverseStencilAction (L++R) v m = transverseStencilAction L v m+transverseStencilAction R v m := by
  simp [transverseStencilAction]

theorem transverseStencilAction_scale (c : GaussianRat) (L : TransverseStencil) (v : TransverseMode → ℂ)
    (m : TransverseMode) : transverseStencilAction (stencilScale c L) v m = c.toComplex*transverseStencilAction L v m := by
  simp only [stencilScale,transverseStencilAction,List.map_map,Function.comp_def,map_mul,mul_assoc,List.sum_map_mul_left]

theorem transverseStencilAction_mul (L R : TransverseStencil) (v : TransverseMode → ℂ) (m : TransverseMode) :
    transverseStencilAction (stencilMul L R) v m =
      transverseStencilAction L (transverseStencilAction R v) m := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change transverseStencilAction
        ((R.map (fun q => (p.1+q.1,p.2*q.2)))++stencilMul L R) v m =
      p.2.toComplex*transverseStencilAction R v (m-p.1)+transverseStencilAction L (transverseStencilAction R v) m
    rw [transverseStencilAction_append,ih]
    congr 1
    simp only [transverseStencilAction,List.map_map,Function.comp_def,map_mul,mul_assoc,sub_add_eq_sub_sub,
      List.sum_map_mul_left]

theorem transverseStencilAction_mul_input (c : ℂ) (L : TransverseStencil) (v : TransverseMode → ℂ)
    (m : TransverseMode) : transverseStencilAction L (fun k => c*v k) m = c*transverseStencilAction L v m := by
  unfold transverseStencilAction
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  ring

theorem transverseStencilAction_sum_input {ι : Type*} [Fintype ι] (L : TransverseStencil)
    (v : ι → TransverseMode → ℂ) (m : TransverseMode) :
    transverseStencilAction L (fun k => ∑ i, v i k) m = ∑ i, transverseStencilAction L (v i) m := by
  induction L with
  | nil => simp [transverseStencilAction]
  | cons p L ih =>
    simp only [transverseStencilAction,List.map_cons,List.sum_cons,Finset.mul_sum,Finset.sum_add_distrib] at *
    rw [ih]

end PeriodicAcoustic.Class63
