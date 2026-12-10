import PeriodicAcoustic.Class63TailDiskGain

/-! A large singular value of the return gain gives a kernel along the
Hermitian lift interpolation from the free off-diagonal block. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

def centeredReturnGain (M : X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y) : Y →L[ℂ] Y :=
  R.comp (M.symm.toContinuousLinearMap.comp L)

private theorem adjoint_symm_right (M : X ≃L[ℂ] X) (u : X) :
    M.toContinuousLinearMap.adjoint (M.symm.toContinuousLinearMap.adjoint u) = u := by
  have h : M.symm.toContinuousLinearMap.comp M.toContinuousLinearMap = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    exact M.symm_apply_apply x
  have h' := congrArg (fun T : X →L[ℂ] X => T.adjoint u) h
  simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_one,one_apply_eq_self] using h'

/-- If the return has a singular vector at `s ≥ 2`, the actual
interpolated lift has a nonzero kernel at interpolation parameter `2/s`. -/
theorem exists_interpolated_lift_kernel_of_large_singular_value
    (M : X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y)
    (v : Y) (hv : v ≠ 0) (s : ℝ) (hs : 2 ≤ s)
    (hSing : (centeredReturnGain M L R).adjoint (centeredReturnGain M L R v) = ((s:ℂ)^2) • v) :
    ∃ (t : ℝ), t ∈ Set.Icc 0 1 ∧ ∃ x y : X, x ≠ 0 ∧
      M.toContinuousLinearMap.adjoint y+((t/2:ℝ):ℂ) • R.adjoint (R x) = 0 ∧
      M x+((t/2:ℝ):ℂ) • L (L.adjoint y) = 0 := by
  let G := centeredReturnGain M L R
  let x := M.symm (L v)
  let y := -((s:ℂ)⁻¹ • M.symm.toContinuousLinearMap.adjoint (R.adjoint (G v)))
  have hsR : 0 < s := (by norm_num : (0:ℝ)<2).trans_le hs
  have hsC : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsR.ne'
  have hRx : R x = G v := rfl
  have hx : x ≠ 0 := by
    intro hx0
    have hG0 : G v = 0 := by rw [← hRx,hx0,map_zero]
    change G.adjoint (G v) = (s:ℂ)^2 • v at hSing
    rw [hG0,map_zero] at hSing
    exact hv ((smul_eq_zero.mp hSing.symm).resolve_left (pow_ne_zero _ hsC))
  have hCoeff : (((2/s/2:ℝ):ℂ)) = (s:ℂ)⁻¹ := by
    rw [show (2/s/2:ℝ)=s⁻¹ by ring,Complex.ofReal_inv]
  refine ⟨2/s,⟨by positivity,(div_le_one hsR).mpr hs⟩,x,y,hx,?_,?_⟩
  · rw [hCoeff,hRx]
    simp [y,map_neg,map_smul,adjoint_symm_right]
  · have hGadj : L.adjoint (M.symm.toContinuousLinearMap.adjoint (R.adjoint (G v))) = (s:ℂ)^2 • v := by
      simpa only [G,centeredReturnGain,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply] using hSing
    have hScalar : (s:ℂ)⁻¹*((s:ℂ)⁻¹*(s:ℂ)^2) = 1 := by
      field_simp [hsC]
    rw [hCoeff]
    change M (M.symm (L v))+(s:ℂ)⁻¹ • L (L.adjoint y) = 0
    simp only [M.apply_symm_apply,y,map_neg,map_smul,hGadj,smul_neg,smul_smul,hScalar,one_smul,add_neg_cancel]

end PeriodicAcoustic.Class63
