import PeriodicAcoustic.Class69PartialKineticCommutation
import PeriodicAcoustic.Class69CoordinateMultiplierSupport

/-! A coefficient independent of one transverse direction may be
placed before its strong partial kinetic or inside the actual weak
gradient pairing. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem transversePotential_product (V W : C(TransverseCell,ℝ)) (f : TransverseL2) :
    transversePotential (V*W) (V*W).continuous f =
      transversePotential V V.continuous (transversePotential W W.continuous f) := by
  apply Lp.ext
  filter_upwards [transversePotential_ae (V*W) (V*W).continuous f,
    transversePotential_ae V V.continuous (transversePotential W W.continuous f),
    transversePotential_ae W W.continuous f] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  change ((V x*W x:ℝ):ℂ)*f x = (V x:ℂ)*((W x:ℂ)*f x)
  rw [Complex.ofReal_mul,mul_assoc]

def transversePotentialLinear : C(TransverseCell,ℝ) →ₗ[ℝ] (TransverseL2 →L[ℂ] TransverseL2) where
  toFun V := transversePotential V V.continuous
  map_add' V W := by
    ext1 f
    apply Lp.ext
    filter_upwards [transversePotential_ae (V+W) (V+W).continuous f,
      transversePotential_ae V V.continuous f,transversePotential_ae W W.continuous f,
      Lp.coeFn_add (transversePotential V V.continuous f) (transversePotential W W.continuous f)]
      with x h₁ h₂ h₃ h₄
    change transversePotential (V+W) (V+W).continuous f x =
      ((transversePotential V V.continuous f)+(transversePotential W W.continuous f) : TransverseL2) x
    rw [h₁,h₄]
    change ((V x+W x:ℝ):ℂ)*f x = transversePotential V V.continuous f x+transversePotential W W.continuous f x
    rw [h₂,h₃,Complex.ofReal_add,add_mul]
  map_smul' a V := by
    ext1 f
    apply Lp.ext
    filter_upwards [transversePotential_ae (a • V) (a • V).continuous f,
      transversePotential_ae V V.continuous f,Lp.coeFn_smul (a:ℂ) (transversePotential V V.continuous f)]
      with x h₁ h₂ h₃
    change transversePotential (a • V) (a • V).continuous f x =
      ((a:ℂ) • transversePotential V V.continuous f : TransverseL2) x
    rw [h₁,h₃]
    change ((a*V x:ℝ):ℂ)*f x = (a:ℂ)*transversePotential V V.continuous f x
    rw [h₂,Complex.ofReal_mul,mul_assoc]

@[simp] theorem transversePotentialLinear_apply (V : C(TransverseCell,ℝ)) :
    transversePotentialLinear V = transversePotential V V.continuous :=
  rfl

theorem transverseCoordinatePotential_smooth (j : Fin 2) (V : C(UnitAddCircle,ℝ))
    (hV : ContDiff ℝ ∞ (fun x : ℝ => (V x:ℂ))) :
    SmoothPeriodicScalar (fun x => (transverseCoordinatePotential j V (transversePoint x):ℂ)) :=
  hV.comp (contDiff_apply ℝ ℝ j.succ)

theorem transverseCoordinatePotential_off_momentum (i j : Fin 2) (hij : i ≠ j)
    (V : C(UnitAddCircle,ℝ)) :
    scalarMomentum i.succ (fun x => (transverseCoordinatePotential j V (transversePoint x):ℂ)) = 0 := by
  funext x
  have he : (fun t : ℝ => (transverseCoordinatePotential j V
      (transversePoint (x+coordinateShift i.succ t)):ℂ)) =
      fun _ => (transverseCoordinatePotential j V (transversePoint x):ℂ) := by
    funext t
    change (V ((x+coordinateShift i.succ t) j.succ):ℂ) = (V (x j.succ):ℂ)
    rw [Pi.add_apply,coordinateShift,Pi.single_eq_of_ne,add_zero]
    exact fun h => hij (Fin.succ_inj.mp h.symm)
  simp only [scalarMomentum,coordinateDeriv,he,deriv_const,mul_zero,Pi.zero_apply]

theorem transversePartialKinetic_weak (j : Fin 2) (v u : TransverseFormVector 0)
    (hU : u.val ∈ transverseKineticDomain) :
    inner ℂ (v.grad j) (u.grad j) = inner ℂ v.val (transversePartialKinetic j ⟨u.val,hU⟩) := by
  let b := mFourierBasis (d := Fin 2)
  rw [← b.repr.inner_map_map (v.grad j) (u.grad j),
    ← b.repr.inner_map_map v.val (transversePartialKinetic j ⟨u.val,hU⟩),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [b,mFourierBasis_repr,transversePartialKinetic_coeff,v.grad_coeff,u.grad_coeff,
    transversePartialKineticSymbol,Complex.ofReal_pow,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

theorem exists_transversePotential_form_off_momentum {b : TransversePhase}
    (i : Fin 2) (V : C(TransverseCell,ℝ))
    (hV : SmoothPeriodicScalar (fun x => (V (transversePoint x):ℂ)))
    (h0 : scalarMomentum i.succ (fun x => (V (transversePoint x):ℂ)) = 0)
    (v : TransverseFormVector b) :
    ∃ w : TransverseFormVector b, w.val = transversePotential V V.continuous v.val ∧
      w.grad i = transversePotential V V.continuous (v.grad i) := by
  let k := linkedPhase b 0 0
  let L := transverseFormLift b v
  let u := (formGraphEquiv k).symm L
  let V' : C(Cell,ℂ) := ⟨fun x => (V (transversePoint x):ℂ),hV.continuous⟩
  obtain ⟨X,hX,hXG⟩ := exists_smoothScalarGraphMultiplier V' hV k u
  let w := transverseFormRestriction b (formGraphEquiv k X)
  have hZ : (⟨scalarMomentum i.succ V',(smooth_scalarMomentum hV i.succ).continuous⟩ : C(Cell,ℂ)) =
      0 := ContinuousMap.ext (fun x => congrFun h0 x)
  refine ⟨w,?_,?_⟩
  · change transverseL2Restriction (formGraphValue k X) = _
    rw [hX]
    change transverseL2Restriction (continuousScalarL2Mul V' (transverseL2Lift v.val)) = _
    rw [← transverseL2Lift_potential,transverseL2Restriction_lift]
  · change transverseL2Restriction (formGraphGrad k i.succ X) = _
    have hGi := hXG i.succ
    dsimp only at hGi
    rw [hGi,hZ,map_zero,zero_apply,add_zero]
    change transverseL2Restriction (continuousScalarL2Mul V' (transverseL2Lift (v.grad i))) = _
    rw [← transverseL2Lift_potential,transverseL2Restriction_lift]

theorem transversePartialKinetic_potential_weak (j : Fin 2) (V : C(TransverseCell,ℝ))
    (hV : SmoothPeriodicScalar (fun x => (V (transversePoint x):ℂ)))
    (h0 : scalarMomentum j.succ (fun x => (V (transversePoint x):ℂ)) = 0)
    (v u : TransverseFormVector 0) (hu : u.val ∈ transverseKineticDomain) :
    inner ℂ (v.grad j) (transversePotential V V.continuous (u.grad j)) =
      inner ℂ v.val (transversePotential V V.continuous (transversePartialKinetic j ⟨u.val,hu⟩)) := by
  obtain ⟨w,hw,hg⟩ := exists_transversePotential_form_off_momentum j V hV h0 v
  calc
    _ = inner ℂ (w.grad j) (u.grad j) := by
      rw [hg]
      exact ((transversePotential_isSymmetric V V.continuous) _ _).symm
    _ = inner ℂ w.val (transversePartialKinetic j ⟨u.val,hu⟩) :=
      transversePartialKinetic_weak j w u hu
    _ = _ := by rw [hw]; exact (transversePotential_isSymmetric V V.continuous) _ _

end PeriodicAcoustic.Class69

