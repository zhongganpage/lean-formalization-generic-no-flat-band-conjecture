import PeriodicAcoustic.Class69TransverseKineticWeak

/-! The two partial free kinetics on the common full transverse
domain, with exact Fourier action and all-test symmetry. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

theorem transverseL2_eq_of_fourierCoeff_eq {f g : TransverseL2}
    (h : ∀ m, mFourierCoeff f m = mFourierCoeff g m) : f = g := by
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  simpa only [mFourierBasis_repr] using h m

theorem transverseFourierCoeff_add (f g : TransverseL2) (n : TransverseFrequency) :
    mFourierCoeff (f+g) n = mFourierCoeff f n+mFourierCoeff g n := by
  simp only [← mFourierBasis_repr,map_add,lp.coeFn_add,Pi.add_apply]

theorem transverseFourierCoeff_smul (z : ℂ) (f : TransverseL2) (n : TransverseFrequency) :
    mFourierCoeff (z • f) n = z*mFourierCoeff f n := by
  simp only [← mFourierBasis_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

/-- The common full Fourier kinetic domain viewed as a submodule of
the actual transverse value space. -/
def transverseKineticDomain : Submodule ℂ TransverseL2 where
  carrier := {f | FreeTransverseKineticDomain 0 f}
  zero_mem' := by
    apply freeTransverseKineticDomain_of_coeff_eq 0 0 0
    simp only [← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply,mul_zero,implies_true]
  add_mem' {f g} hf hg := by
    apply freeTransverseKineticDomain_of_coeff_eq 0 (f+g)
      (freeTransverseKineticApply 0 f hf+freeTransverseKineticApply 0 g hg)
    intro m
    simp only [transverseFourierCoeff_add,freeTransverseKineticApply_coeff,mul_add]
  smul_mem' c f hf := by
    apply freeTransverseKineticDomain_of_coeff_eq 0 (c • f) (c • freeTransverseKineticApply 0 f hf)
    intro m
    simp only [transverseFourierCoeff_smul,freeTransverseKineticApply_coeff]
    ring

def transversePartialKineticSymbol (j : Fin 2) (m : TransverseFrequency) : ℝ :=
  (transverseMomentum 0 m j)^2

private theorem transversePartialKineticSymbol_nonneg (j : Fin 2) (m : TransverseFrequency) :
    0 ≤ transversePartialKineticSymbol j m := sq_nonneg _

private theorem transversePartialKineticSymbol_le (j : Fin 2) (m : TransverseFrequency) :
    transversePartialKineticSymbol j m ≤ freeTransverseKinetic 0 m := by
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private theorem transversePartialKinetic_summable (j : Fin 2) (f : transverseKineticDomain) :
    Summable (fun m => ‖(transversePartialKineticSymbol j m:ℂ)*mFourierCoeff f.val m‖^2) := by
  apply (show FreeTransverseKineticDomain 0 f.val from f.property).of_nonneg_of_le
    (fun _ => sq_nonneg _)
  intro m
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (transversePartialKineticSymbol_nonneg j m),
    Real.norm_of_nonneg ((transversePartialKineticSymbol_nonneg j m).trans
      (transversePartialKineticSymbol_le j m))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (transversePartialKineticSymbol_nonneg j m) (transversePartialKineticSymbol_le j m) 2)
    (sq_nonneg _)

private def transversePartialKineticValue (j : Fin 2) (f : transverseKineticDomain) : TransverseL2 :=
  (mFourierBasis (d := Fin 2)).repr.symm ⟨fun m => (transversePartialKineticSymbol j m:ℂ)*mFourierCoeff f.val m,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using transversePartialKinetic_summable j f)⟩

private theorem transversePartialKineticValue_coeff (j : Fin 2) (f : transverseKineticDomain)
    (m : TransverseFrequency) :
    mFourierCoeff (transversePartialKineticValue j f) m =
      (transversePartialKineticSymbol j m:ℂ)*mFourierCoeff f.val m := by
  rw [← mFourierBasis_repr,transversePartialKineticValue,LinearIsometryEquiv.apply_symm_apply]

def transversePartialKinetic (j : Fin 2) : transverseKineticDomain →ₗ[ℂ] TransverseL2 where
  toFun := transversePartialKineticValue j
  map_add' f g := by
    apply transverseL2_eq_of_fourierCoeff_eq
    intro m
    change mFourierCoeff (transversePartialKineticValue j (f+g)) m =
      mFourierCoeff (transversePartialKineticValue j f+transversePartialKineticValue j g) m
    simp only [transverseFourierCoeff_add,transversePartialKineticValue_coeff,Submodule.coe_add,mul_add]
  map_smul' c f := by
    apply transverseL2_eq_of_fourierCoeff_eq
    intro m
    change mFourierCoeff (transversePartialKineticValue j (c • f)) m =
      mFourierCoeff (c • transversePartialKineticValue j f) m
    simp only [transverseFourierCoeff_smul,transversePartialKineticValue_coeff,Submodule.coe_smul]
    ring

theorem transversePartialKinetic_coeff (j : Fin 2) (f : transverseKineticDomain)
    (m : TransverseFrequency) :
    mFourierCoeff (transversePartialKinetic j f) m =
      (transversePartialKineticSymbol j m:ℂ)*mFourierCoeff f.val m :=
  transversePartialKineticValue_coeff j f m

theorem transversePartialKinetic_symmetric (j : Fin 2) (f g : transverseKineticDomain) :
    inner ℂ (transversePartialKinetic j f) g.val = inner ℂ f.val (transversePartialKinetic j g) := by
  let b := mFourierBasis (d := Fin 2)
  rw [← b.repr.inner_map_map (transversePartialKinetic j f) g.val,
    ← b.repr.inner_map_map f.val (transversePartialKinetic j g),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  simp only [b,mFourierBasis_repr,transversePartialKinetic_coeff,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

theorem transversePartialKinetic_sum (f : transverseKineticDomain) :
    transversePartialKinetic 0 f+transversePartialKinetic 1 f =
      freeTransverseKineticApply 0 f.val f.property := by
  apply transverseL2_eq_of_fourierCoeff_eq
  intro m
  rw [transverseFourierCoeff_add,transversePartialKinetic_coeff,transversePartialKinetic_coeff]
  have h := freeTransverseKineticApply_coeff (0:TransversePhase) f.val f.property m
  rw [h]
  simp only [freeTransverseKinetic,transversePartialKineticSymbol,Complex.ofReal_add]
  ring

theorem transverseFourier_mem_kineticDomain (m : TransverseFrequency) :
    (mFourierBasis (d := Fin 2) m) ∈ transverseKineticDomain := by
  apply finitelySupportedTransverse_kineticDomain
  refine ⟨{m},fun i hi => ?_⟩
  have hne : i ≠ m := fun he => hi (Finset.mem_singleton.mpr he)
  rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne hne]

def transverseKineticMode (m : TransverseFrequency) : transverseKineticDomain :=
  ⟨mFourierBasis m,transverseFourier_mem_kineticDomain m⟩

theorem transversePartialKinetic_mode (j : Fin 2) (m : TransverseFrequency) :
    transversePartialKinetic j (transverseKineticMode m) =
      (transversePartialKineticSymbol j m:ℂ) • mFourierBasis m := by
  apply transverseL2_eq_of_fourierCoeff_eq
  intro n
  rw [transversePartialKinetic_coeff]
  change _*(mFourierCoeff (mFourierBasis m) n) = _
  simp only [← mFourierBasis_repr,HilbertBasis.repr_self,map_smul,lp.coeFn_smul,Pi.smul_apply,
    lp.single_apply,Pi.single_apply,smul_eq_mul]
  by_cases h : n = m
  · simp [h]
  · simp [h]

end PeriodicAcoustic.Class69

