import PeriodicAcoustic.Class63CorePreconditioning

/-! The strong Fourier domain maps back to the bounded preconditioned
chart, with the exact kinetic and material rows. -/

noncomputable section

open scoped ENNReal

namespace PeriodicAcoustic.Class63

open Class59

private def coreEnergyRows (i : Fin 7) (u : CoreTransverseRows)
    (h : ∀ r, Summable fun m : TransverseIndex => ‖(transverseEnergy (windowRow i) m : ℂ)*u r m‖^2) :
    CoreTransverseRows :=
  WithLp.toLp 2 (fun r => ⟨fun m => (transverseEnergy (windowRow i) m : ℂ)*u r m,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h r)⟩)

private theorem coreDetuningRows_apply (i : Fin 7) (e : ℝ) (u : CoreTransverseRows)
    (h : ∀ r, Summable fun m : TransverseIndex => ‖(transverseEnergy (windowRow i) m : ℂ)*u r m‖^2)
    (r : Fin 4) (m : TransverseIndex) :
    (coreEnergyRows i u h-(e : ℂ) • u) r m =
      (coreKineticParameter i e m : ℂ)*u r m := by
  simp only [coreKineticParameter,PiLp.sub_apply,lp.coeFn_sub,Pi.sub_apply,PiLp.smul_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,sub_mul]
  rfl

private def coreAbsDetuningRows (i : Fin 7) (e : ℝ) (u : CoreTransverseRows)
    (h : ∀ r, Summable fun m : TransverseIndex => ‖(transverseEnergy (windowRow i) m : ℂ)*u r m‖^2) :
    CoreTransverseRows := WithLp.toLp 2 (fun r => ⟨fun m => ((|coreKineticParameter i e m| : ℝ) : ℂ)*u r m, by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply (transverseBlock_summable_sq ((coreEnergyRows i u h-(e : ℂ) • u) r)).congr
  intro m
  rw [coreDetuningRows_apply,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]⟩)

/-- A strong value can be normalized by multiplying by one plus the
absolute kinetic detuning, and the inverse weight recovers it. -/
theorem exists_coreWeightInverse_eq_of_strong (i : Fin 7) (e : ℝ)
    (u : CoreTransverseRows)
    (h : ∀ r, Summable fun m : TransverseIndex => ‖(transverseEnergy (windowRow i) m : ℂ)*u r m‖^2) :
    ∃ v : CoreTransverseRows, coreWeightInverse i e v = u := by
  refine ⟨u+coreAbsDetuningRows i e u h,?_⟩
  apply PiLp.ext
  intro r
  apply lp.ext
  funext m
  change coreWeightInverse i e (u+coreAbsDetuningRows i e u h) r m = u r m
  rw [coreWeightInverse,coreDiagonal_apply]
  let d := coreKineticParameter i e m
  change ((coreInverseWeight d : ℝ) : ℂ)*(u r m+((|d| : ℝ) : ℂ)*u r m) = u r m
  have hp : (1+|d| : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hC : (1+((|d| : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hp
  rw [coreInverseWeight,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,
    ← one_add_mul,← mul_assoc,inv_mul_cancel₀ hC,one_mul]

/-- A strong equation is represented exactly by the bounded pencil. -/
theorem exists_preconditionedCore_solution_of_strong (i : Fin 7) (e : ℝ)
    (B : CoreTransverseRows →L[ℂ] CoreTransverseRows) (u f : CoreTransverseRows)
    (h : ∀ r, Summable fun m : TransverseIndex => ‖(transverseEnergy (windowRow i) m : ℂ)*u r m‖^2)
    (hEq : ∀ r m, (coreKineticParameter i e m : ℂ)*u r m+B u r m = f r m) :
    ∃ v : CoreTransverseRows, coreWeightInverse i e v = u ∧ preconditionedCore i e B v = f := by
  obtain ⟨v,hv⟩ := exists_coreWeightInverse_eq_of_strong i e u h
  refine ⟨v,hv,?_⟩
  apply PiLp.ext
  intro r
  apply lp.ext
  funext m
  change preconditionedCore i e B v r m = f r m
  simp only [preconditionedCore,add_apply,ContinuousLinearMap.comp_apply,
    PiLp.add_apply,lp.coeFn_add,Pi.add_apply,coreWeightedKinetic_apply,hv,hEq]

end PeriodicAcoustic.Class63

