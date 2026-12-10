import PeriodicAcoustic.Class49DirectEdgeGraphDomain
import PeriodicAcoustic.Class37TransversePotential

/-! The maximal transverse Fourier kinetic domain embeds in the true
weak form domain and gives the exact all-test free energy pairing. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

theorem freeTransverseKineticDomain_of_coeff_eq (β : TransversePhase) (f g : TransverseL2)
    (h : ∀ m, (freeTransverseKinetic β m:ℂ)*mFourierCoeff f m = mFourierCoeff g m) :
    FreeTransverseKineticDomain β f := by
  unfold FreeTransverseKineticDomain
  simp_rw [h]
  exact (hasSum_sq_mFourierCoeff g).summable

theorem freeTransverseKineticDomain_periodicH1_zero (f : TransverseL2)
    (hf : FreeTransverseKineticDomain 0 f) : TransversePeriodicH1 f := by
  intro j
  have hSum := (hasSum_sq_mFourierCoeff f).summable.add hf
  apply hSum.of_nonneg_of_le (fun _ => sq_nonneg _)
  intro m
  let u : ℝ := 2*Real.pi*(m j:ℝ)
  let K := freeTransverseKinetic 0 m
  have hK : u^2 ≤ K := by
    change (2*Real.pi*(m j:ℝ))^2 ≤ freeTransverseKinetic 0 m
    fin_cases j
    · change (2*Real.pi*(m 0:ℝ))^2 ≤ freeTransverseKinetic 0 m
      simp only [freeTransverseKinetic,transverseMomentum,Pi.zero_apply,add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · change (2*Real.pi*(m 1:ℝ))^2 ≤ freeTransverseKinetic 0 m
      simp only [freeTransverseKinetic,transverseMomentum,Pi.zero_apply,add_zero]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hK0 : 0 ≤ K := (sq_nonneg u).trans hK
  have hK' : K ≤ 1+K^2 := by nlinarith only [sq_nonneg (K-1)]
  change ‖(u:ℂ)*mFourierCoeff f m‖^2 ≤ ‖mFourierCoeff f m‖^2+‖(K:ℂ)*mFourierCoeff f m‖^2
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,abs_of_nonneg hK0,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (hK.trans hK') (sq_nonneg _)

private theorem transverseWeakForm_one (β : TransversePhase) (v u : TransverseFormVector β) :
    transverseWeakForm (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) v u =
      inner ℂ (v.grad 0) (u.grad 0)+inner ℂ (v.grad 1) (u.grad 1) := by
  change (∫ y, ∑ i : Fin 2, ∑ j : Fin 2,
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) i j : ℝ):ℂ)*inner ℂ (v.grad i y) (u.grad j y)) = _
  simp only [Fin.sum_univ_two,Matrix.one_apply,ite_true,ite_false,Fin.zero_ne_one,
    Ne.symm Fin.zero_ne_one,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,zero_add,add_zero]
  rw [integral_add (L2.integrable_inner (v.grad 0) (u.grad 0))
    (L2.integrable_inner (v.grad 1) (u.grad 1))]
  rw [L2.inner_def,L2.inner_def]

theorem transverseWeakForm_one_kinetic (β : TransversePhase) (v u : TransverseFormVector β)
    (hu : FreeTransverseKineticDomain β u.val) :
    transverseWeakForm (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) v u =
      inner ℂ v.val (freeTransverseKineticApply β u.val hu) := by
  rw [transverseWeakForm_one]
  let b := mFourierBasis (d := Fin 2)
  rw [← b.repr.inner_map_map (v.grad 0) (u.grad 0),← b.repr.inner_map_map (v.grad 1) (u.grad 1),
    ← b.repr.inner_map_map v.val (freeTransverseKineticApply β u.val hu)]
  have h₀ := (lp.hasSum_inner (𝕜 := ℂ) (b.repr (v.grad 0)) (b.repr (u.grad 0))).summable
  have h₁ := (lp.hasSum_inner (𝕜 := ℂ) (b.repr (v.grad 1)) (b.repr (u.grad 1))).summable
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,lp.inner_eq_tsum,← h₀.tsum_add h₁]
  apply tsum_congr
  intro m
  simp only [b,mFourierBasis_repr,v.grad_coeff,u.grad_coeff,freeTransverseKineticApply_coeff,
    freeTransverseKinetic,Complex.ofReal_add,Complex.ofReal_pow,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

end PeriodicAcoustic.Class69

