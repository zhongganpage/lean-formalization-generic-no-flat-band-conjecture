import PeriodicAcoustic.Class63CorePreconditioning

/-! Bounded kinetic preconditioning for the four-row core at an
arbitrary transverse phase encoded by a source window row. -/

noncomputable section

open scoped ENNReal

namespace PeriodicAcoustic.Class63

open Class59

def coreDetuningForRow (r : WindowRow) (e : ℝ) (m : TransverseIndex) : ℝ :=
  transverseEnergy r m-e

private theorem abs_coreInverseWeight_le_one (d : ℝ) : |coreInverseWeight d| ≤ 1 := by
  have h : 0 < 1+|d| := by positivity
  rw [coreInverseWeight,abs_of_nonneg (inv_nonneg.mpr h.le),inv_le_one₀ h]
  exact le_add_of_nonneg_right (abs_nonneg d)

private theorem abs_coreScaledKineticWeight_le_one (d : ℝ) : |coreScaledKineticWeight d| ≤ 1 := by
  rw [coreScaledKineticWeight,coreInverseWeight,abs_mul,abs_inv,
    abs_of_pos (by positivity : 0 < 1+|d|),← div_eq_mul_inv]
  exact (div_le_one (by positivity : 0 < 1+|d|)).mpr (le_add_of_nonneg_left zero_le_one)

def coreWeightInverseForRow (r : WindowRow) (e : ℝ) : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  coreDiagonal (fun m => coreInverseWeight (coreDetuningForRow r e m))
    (fun _ => abs_coreInverseWeight_le_one _)

def coreWeightedKineticForRow (r : WindowRow) (e : ℝ) : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  coreDiagonal (fun m => coreScaledKineticWeight (coreDetuningForRow r e m))
    (fun _ => abs_coreScaledKineticWeight_le_one _)

def preconditionedCoreForRow (r : WindowRow) (e : ℝ)
    (B : CoreTransverseRows →L[ℂ] CoreTransverseRows) : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  coreWeightedKineticForRow r e+B.comp (coreWeightInverseForRow r e)

theorem coreWeightedKineticForRow_apply (r : WindowRow) (e : ℝ)
    (v : CoreTransverseRows) (j : Fin 4) (m : TransverseIndex) :
    coreWeightedKineticForRow r e v j m = (coreDetuningForRow r e m : ℂ)*coreWeightInverseForRow r e v j m := by
  rw [coreWeightedKineticForRow,coreWeightInverseForRow,coreDiagonal_apply,coreDiagonal_apply,
    coreScaledKineticWeight,Complex.ofReal_mul,mul_assoc]

private def absoluteDetuningRows (r : WindowRow) (e : ℝ) (u : CoreTransverseRows)
    (h : ∀ j, Summable fun m : TransverseIndex => ‖(transverseEnergy r m : ℂ)*u j m‖^2) :
    CoreTransverseRows :=
  let Ku : CoreTransverseRows := WithLp.toLp 2 (fun j =>
    ⟨fun m => (transverseEnergy r m : ℂ)*u j m,
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h j)⟩)
  WithLp.toLp 2 (fun j => ⟨fun m => ((|coreDetuningForRow r e m| : ℝ) : ℂ)*u j m,by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    apply (transverseBlock_summable_sq ((Ku-(e : ℂ) • u) j)).congr
    intro m
    change ‖(transverseEnergy r m : ℂ)*u j m-(e : ℂ)*u j m‖^2 = _
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
    rfl⟩)

theorem exists_coreWeightInverseForRow_eq_of_strong (r : WindowRow) (e : ℝ)
    (u : CoreTransverseRows)
    (h : ∀ j, Summable fun m : TransverseIndex => ‖(transverseEnergy r m : ℂ)*u j m‖^2) :
    ∃ v : CoreTransverseRows, coreWeightInverseForRow r e v = u := by
  refine ⟨u+absoluteDetuningRows r e u h,?_⟩
  apply PiLp.ext
  intro j
  apply lp.ext
  funext m
  change coreWeightInverseForRow r e (u+absoluteDetuningRows r e u h) j m = u j m
  rw [coreWeightInverseForRow,coreDiagonal_apply]
  let d := coreDetuningForRow r e m
  change ((coreInverseWeight d : ℝ) : ℂ)*(u j m+((|d| : ℝ) : ℂ)*u j m) = u j m
  have hPos : (1+|d| : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hC : (1+((|d| : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hPos
  rw [coreInverseWeight,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,
    ← one_add_mul,← mul_assoc,inv_mul_cancel₀ hC,one_mul]

theorem exists_preconditionedCoreForRow_solution_of_strong (r : WindowRow) (e : ℝ)
    (B : CoreTransverseRows →L[ℂ] CoreTransverseRows) (u f : CoreTransverseRows)
    (h : ∀ j, Summable fun m : TransverseIndex => ‖(transverseEnergy r m : ℂ)*u j m‖^2)
    (hEq : ∀ j m, (coreDetuningForRow r e m : ℂ)*u j m+B u j m = f j m) :
    ∃ v : CoreTransverseRows, coreWeightInverseForRow r e v = u ∧ preconditionedCoreForRow r e B v = f := by
  obtain ⟨v,hv⟩ := exists_coreWeightInverseForRow_eq_of_strong r e u h
  refine ⟨v,hv,?_⟩
  apply PiLp.ext
  intro j
  apply lp.ext
  funext m
  change preconditionedCoreForRow r e B v j m = f j m
  simp only [preconditionedCoreForRow,add_apply,ContinuousLinearMap.comp_apply,
    PiLp.add_apply,lp.coeFn_add,Pi.add_apply,coreWeightedKineticForRow_apply,hv,hEq]

end PeriodicAcoustic.Class63
