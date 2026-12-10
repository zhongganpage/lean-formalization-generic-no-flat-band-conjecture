import PeriodicAcoustic.Class69WeightedReferenceCompact
import PeriodicAcoustic.Class69TransverseResolventUniqueness

/-! A genuine weighted weak mode recovers the corresponding eigenvector
of the unweighted compact reference under the exact mass isomorphism. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped Matrix BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

theorem IsWeightedTransverseReferenceMode.fourier
    {m V : C(TransverseCell,ℝ)} {u : TransverseFormVector 0} {energy : ℝ}
    (h : IsWeightedTransverseReferenceMode m V u energy) (n : TransverseFrequency) :
    (freeTransverseKinetic 0 n:ℂ)*mFourierCoeff u.val n+
      mFourierCoeff (transversePotential V V.continuous u.val) n =
        (energy:ℂ)*mFourierCoeff (transversePotential m m.continuous u.val) n := by
  have hh := h (transversePlaneWave 0 n)
  rw [transverseWeakForm_const_mode_test 1 (fun i j => by
    simp only [Matrix.one_apply,eq_comm]) 0 n,← inner_transversePotential_weightedPair m] at hh
  have hk : Class37.freeTransverseEnergy 1 (2*Real.pi) 0 n = freeTransverseKinetic 0 n := by
    simp only [freeTransverseKinetic,transverseMomentum,Class37.freeTransverseEnergy,transverseQuadratic,
      transverseLatticeShift,Fin.sum_univ_two,Matrix.one_apply,ite_true,ite_false,Fin.zero_ne_one,
      Ne.symm Fin.zero_ne_one,zero_mul,one_mul,zero_add,add_zero,Pi.add_apply,Pi.zero_apply]
    ring
  rw [hk] at hh
  simpa only [transversePlaneWave,← HilbertBasis.repr_apply_apply,mFourierBasis_repr] using hh

theorem transversePotential_shift_mass (m V : C(TransverseCell,ℝ)) (a : ℝ) (f : TransverseL2) :
    transversePotential (fun x => V x+a*m x) (V.continuous.add (continuous_const.mul m.continuous)) f =
      transversePotential V V.continuous f+(a:ℂ) • transversePotential m m.continuous f := by
  let U := transversePotential V V.continuous f
  let M := transversePotential m m.continuous f
  apply Lp.ext
  filter_upwards [transversePotential_ae (fun x => V x+a*m x) (V.continuous.add
    (continuous_const.mul m.continuous)) f,transversePotential_ae V V.continuous f,
    transversePotential_ae m m.continuous f,Lp.coeFn_add U ((a:ℂ) • M),Lp.coeFn_smul (a:ℂ) M]
    with x h hU hM hAdd hSc
  change U x = (V x:ℂ)*f x at hU
  change M x = (m x:ℂ)*f x at hM
  rw [h,hAdd]
  change ((V x+a*m x:ℝ):ℂ)*f x = U x+((a:ℂ) • M) x
  rw [hSc]
  change _ = U x+(a:ℂ)*M x
  rw [hU,hM,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem IsWeightedTransverseReferenceMode.compact_eigen
    (m V : C(TransverseCell,ℝ)) (hm : ∀ x, 0 ≤ m x) (a l c : ℝ)
    (hl : 0 < l) (hlo : ∀ x, l ≤ V x+a*m x) (hhi : ∀ x, V x+a*m x ≤ c)
    (R : TransverseL2 →L[ℂ] TransverseL2)
    (hR : ∀ f : TransverseL2, ∀ n : TransverseFrequency,
      (freeTransverseKinetic 0 n:ℂ)*mFourierCoeff (R f) n+
        mFourierCoeff (transversePotential (fun x => V x+a*m x)
          (V.continuous.add (continuous_const.mul m.continuous)) (R f)) n = mFourierCoeff f n)
    (u : TransverseFormVector 0) (energy : ℝ) (h : IsWeightedTransverseReferenceMode m V u energy)
    (μ : ℂ) (hμ : μ*((energy+a:ℝ):ℂ) = 1) :
    transverseMassSqrt m (R (transverseMassSqrt m (transverseMassSqrt m u.val))) =
      μ • transverseMassSqrt m u.val := by
  have hRval : R (transversePotential m m.continuous u.val) = μ • u.val := by
    apply positiveTransverseKineticResidual_unique 0 (fun x => V x+a*m x)
      (V.continuous.add (continuous_const.mul m.continuous)) l c hl hlo hhi
      (transversePotential m m.continuous u.val)
    · exact hR _
    · intro n
      rw [map_smul,transversePotential_shift_mass]
      have hf := h.fourier n
      simp only [← mFourierBasis_repr,map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul,Complex.ofReal_add] at hf hμ ⊢
      linear_combination μ*hf + (mFourierBasis (d := Fin 2)).repr
        (transversePotential m m.continuous u.val) n*hμ
  rw [transverseMassSqrt_sq_action m hm,hRval,map_smul]

end PeriodicAcoustic.Class69

