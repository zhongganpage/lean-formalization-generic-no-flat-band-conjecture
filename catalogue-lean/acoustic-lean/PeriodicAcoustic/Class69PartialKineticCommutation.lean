import PeriodicAcoustic.Class69CellKineticRegularity
import PeriodicAcoustic.Class69TransverseComponentKinetic
import PeriodicAcoustic.Class69WeightedTransverseSpace

/-! On the common second-order domain, multiplication by a transverse
coefficient commutes with a kinetic component in a direction on which
the coefficient does not depend. -/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

private theorem cellL2_eq_coeff {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem cellPartialKinetic_summable (i : Fin 3) (f : CellL2) (hf : CellFreeKineticDomain f) :
    Summable (fun n => ‖(((momentum 0 n i)^2:ℝ):ℂ)*mFourierCoeff f n‖^2) := by
  apply ((cellFreeKineticDomain_iff_summable f).mp hf).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  have h (n : Index) : (momentum 0 n i)^2 ≤ cellFreeKinetic n :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change ‖(((momentum 0 n i)^2:ℝ):ℂ)*mFourierCoeff f n‖^2 ≤ _
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg ((sq_nonneg _).trans (h n))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (h n) 2) (sq_nonneg _)

def cellPartialKinetic (i : Fin 3) (f : CellL2) (hf : CellFreeKineticDomain f) : CellL2 :=
  synthesizeL2 (fun n => (((momentum 0 n i)^2:ℝ):ℂ)*mFourierCoeff f n)
    (cellPartialKinetic_summable i f hf)

theorem cellPartialKinetic_coeff (i : Fin 3) (f : CellL2)
    (hf : CellFreeKineticDomain f) (n : Index) :
    mFourierCoeff (cellPartialKinetic i f hf) n =
      (((momentum 0 n i)^2:ℝ):ℂ)*mFourierCoeff f n := by
  simp only [cellPartialKinetic,fourierCoeff_synthesizeL2]

private theorem cellPartialKinetic_eq_grad (i : Fin 3) (f : CellL2) (hf : CellFreeKineticDomain f)
    (u v : formGraph 0) (hu : formGraphValue 0 u = f) (hv : formGraphValue 0 v = formGraphGrad 0 i u) :
    cellPartialKinetic i f hf = formGraphGrad 0 i v := by
  apply cellL2_eq_coeff
  intro n
  rw [cellPartialKinetic_coeff,
    show mFourierCoeff (formGraphGrad 0 i v) n =
      (momentum 0 n i:ℂ)*mFourierCoeff (formGraphValue 0 v) n from (mem_formGraph 0 _).mp v.property i n,
    hv,show mFourierCoeff (formGraphGrad 0 i u) n =
      (momentum 0 n i:ℂ)*mFourierCoeff (formGraphValue 0 u) n from (mem_formGraph 0 _).mp u.property i n,
    hu,Complex.ofReal_pow,pow_two,mul_assoc]

theorem cellPartialKinetic_smooth_mul_comm (i : Fin 3) (f : CellL2) (hf : CellFreeKineticDomain f)
    (V : C(Cell,ℂ)) (hV : SmoothPeriodicScalar V) (h0 : scalarMomentum i V = 0) :
    cellPartialKinetic i (continuousScalarL2Mul V f) (hf.smooth_mul V hV) =
      continuousScalarL2Mul V (cellPartialKinetic i f hf) := by
  obtain ⟨u,hu⟩ := exists_cellFreeKineticDomain_graph f hf
  obtain ⟨v,hv⟩ := exists_cellFreeKineticDomain_gradientGraph u (hu.symm ▸ hf) i
  obtain ⟨U,hU,hUG⟩ := exists_smoothScalarGraphMultiplier V hV 0 u
  obtain ⟨W,hW,hWG⟩ := exists_smoothScalarGraphMultiplier V hV 0 v
  have hZero : (⟨scalarMomentum i V,(smooth_scalarMomentum hV i).continuous⟩ : C(Cell,ℂ)) = 0 :=
    ContinuousMap.ext fun x => congrFun h0 x
  have h₁ : formGraphValue 0 U = continuousScalarL2Mul V f := hU.trans (congrArg _ hu)
  have hUGi := hUG i
  have hWGi := hWG i
  dsimp only at hUGi hWGi
  have h₂ : formGraphValue 0 W = formGraphGrad 0 i U := by
    rw [hUGi,hZero,map_zero,zero_apply,add_zero,hW,hv]
  have h₃ : formGraphGrad 0 i W = continuousScalarL2Mul V (formGraphGrad 0 i v) := by
    rw [hWGi,hZero,map_zero,zero_apply,add_zero]
  rw [cellPartialKinetic_eq_grad i _ _ U W h₁ h₂,cellPartialKinetic_eq_grad i f hf u v hu hv,h₃]

theorem transverseL2Lift_potential (V : C(TransverseCell,ℝ)) (f : TransverseL2) :
    transverseL2Lift (transversePotential V V.continuous f) =
      continuousScalarL2Mul ⟨fun x => (V (transversePoint x):ℂ),
        Complex.continuous_ofReal.comp (V.continuous.comp (continuous_pi fun j => continuous_apply j.succ))⟩
        (transverseL2Lift f) := by
  let V' : C(Cell,ℂ) := ⟨fun x => (V (transversePoint x):ℂ),
    Complex.continuous_ofReal.comp (V.continuous.comp (continuous_pi fun j => continuous_apply j.succ))⟩
  apply Lp.ext
  filter_upwards [transverseL2Lift_ae (transversePotential V V.continuous f),transverseL2Lift_ae f,
    continuousScalarL2Mul_ae V' (transverseL2Lift f),
    transversePoint_measurePreserving.quasiMeasurePreserving.ae (transversePotential_ae V V.continuous f)]
    with x hV hf hs h
  rw [hV,hs,hf,h]
  rfl

theorem cellFreeKinetic_padTransverseFrequency (m : TransverseFrequency) :
    cellFreeKinetic (padTransverseFrequency m) = freeTransverseKinetic 0 m := by
  rw [cellFreeKinetic,Fin.sum_univ_succ]
  simp [freeTransverseKinetic,momentum,transverseMomentum,padTransverseFrequency,Fin.sum_univ_two]

theorem transverseKineticDomain_lift_iff (f : TransverseL2) :
    CellFreeKineticDomain (transverseL2Lift f) ↔ f ∈ transverseKineticDomain := by
  constructor
  · rintro ⟨g,hg⟩
    apply freeTransverseKineticDomain_of_coeff_eq 0 f (transverseL2Restriction g)
    intro m
    rw [transverseL2Restriction_coeff,hg,transverseL2Lift_coeff_padding,cellFreeKinetic_padTransverseFrequency]
  · intro hf
    change FreeTransverseKineticDomain 0 f at hf
    refine ⟨transverseL2Lift (freeTransverseKineticApply 0 f hf),fun n => ?_⟩
    by_cases hn : n 0 = 0
    · let m (i : Fin 2) := n i.succ
      have hm : padTransverseFrequency m = n := by
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        exact hn.symm
      rw [← hm,transverseL2Lift_coeff_padding,freeTransverseKineticApply_coeff,
        cellFreeKinetic_padTransverseFrequency,transverseL2Lift_coeff_padding]
    · rw [transverseL2Lift_coeff_off_axial_zero _ hn,transverseL2Lift_coeff_off_axial_zero _ hn,mul_zero]

theorem transversePotential_smooth_preservesKineticDomain (V : C(TransverseCell,ℝ))
    (hV : SmoothPeriodicScalar (fun x => (V (transversePoint x):ℂ))) (f : transverseKineticDomain) :
    transversePotential V V.continuous f.val ∈ transverseKineticDomain := by
  apply (transverseKineticDomain_lift_iff _).mp
  rw [transverseL2Lift_potential]
  exact ((transverseKineticDomain_lift_iff _).mpr f.property).smooth_mul _ hV

theorem transversePartialKinetic_lift (j : Fin 2) (f : transverseKineticDomain) :
    transverseL2Lift (transversePartialKinetic j f) =
      cellPartialKinetic j.succ (transverseL2Lift f.val) ((transverseKineticDomain_lift_iff _).mpr f.property) := by
  apply cellL2_eq_coeff
  intro n
  by_cases hn : n 0 = 0
  · let m (i : Fin 2) := n i.succ
    have hm : padTransverseFrequency m = n := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact hn.symm
    rw [← hm,transverseL2Lift_coeff_padding,transversePartialKinetic_coeff,cellPartialKinetic_coeff,
      transverseL2Lift_coeff_padding]
    simp [transversePartialKineticSymbol,transverseMomentum,momentum,padTransverseFrequency]
  · rw [transverseL2Lift_coeff_off_axial_zero _ hn,cellPartialKinetic_coeff,
      transverseL2Lift_coeff_off_axial_zero _ hn,mul_zero]

private theorem cellPartialKinetic_congr (i : Fin 3) {f g : CellL2} (h : f = g)
    (hf : CellFreeKineticDomain f) (hg : CellFreeKineticDomain g) :
    cellPartialKinetic i f hf = cellPartialKinetic i g hg := by
  subst g
  rfl

theorem transversePartialKinetic_smooth_mul_comm (j : Fin 2) (V : C(TransverseCell,ℝ))
    (hV : SmoothPeriodicScalar (fun x => (V (transversePoint x):ℂ)))
    (h0 : scalarMomentum j.succ (fun x => (V (transversePoint x):ℂ)) = 0)
    (f : transverseKineticDomain) :
    transversePartialKinetic j ⟨transversePotential V V.continuous f.val,
      transversePotential_smooth_preservesKineticDomain V hV f⟩ =
      transversePotential V V.continuous (transversePartialKinetic j f) := by
  let V' : C(Cell,ℂ) := ⟨fun x => (V (transversePoint x):ℂ),hV.continuous⟩
  let hf := (transverseKineticDomain_lift_iff f.val).mpr f.property
  apply transverseL2Lift.injective
  calc
    _ = cellPartialKinetic j.succ
        (transverseL2Lift (transversePotential V V.continuous f.val))
        ((transverseKineticDomain_lift_iff _).mpr
          (transversePotential_smooth_preservesKineticDomain V hV f)) :=
      transversePartialKinetic_lift j ⟨_,transversePotential_smooth_preservesKineticDomain V hV f⟩
    _ = cellPartialKinetic j.succ (continuousScalarL2Mul V' (transverseL2Lift f.val))
        (hf.smooth_mul V' hV) :=
      cellPartialKinetic_congr j.succ (transverseL2Lift_potential V f.val) _ _
    _ = continuousScalarL2Mul V' (cellPartialKinetic j.succ (transverseL2Lift f.val) hf) :=
      cellPartialKinetic_smooth_mul_comm j.succ _ hf V' hV h0
    _ = _ := by rw [← transversePartialKinetic_lift]; exact (transverseL2Lift_potential V _).symm

end PeriodicAcoustic.Class69

