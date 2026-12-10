import PeriodicAcoustic.Class37LayeredOpticalChart

/-! The preliminary volume-one transverse shear removes the periodic
part of J/F while retaining the layered coefficient F and the mean tilt. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators ContDiff Interval Matrix

namespace PeriodicAcoustic.Class45

open Class37 Class43

private def transverseShear (u : UnitAddCircle → ℝ) : Fin 2 → TransverseCell → ℝ :=
  ![fun y => u (y 1),fun _ => 0]

private theorem transverseShear_lift (u : UnitAddCircle → ℝ) (y : TransversePhase) :
    transverseDisplacementLift (transverseShear u) y = ![y 0+u (y 1 : UnitAddCircle),y 1] := by
  funext i
  fin_cases i <;> simp [transverseDisplacementLift,transverseShear,transverseTorusProjection]

private theorem transverseShear_inverse (u : UnitAddCircle → ℝ) :
    Function.LeftInverse (transverseDisplacementLift (transverseShear (-u)))
      (transverseDisplacementLift (transverseShear u)) := by
  intro y
  rw [transverseShear_lift,transverseShear_lift]
  funext i
  fin_cases i <;> simp

private theorem transverseShear_smooth {u : ℝ → ℝ} (hp : Function.Periodic u 1)
    (hu : ContDiff ℝ ∞ u) (i : Fin 2) :
    ContDiff ℝ ∞ (transverseShear hp.lift i ∘ transverseTorusProjection) := by
  fin_cases i
  · change ContDiff ℝ ∞ (fun y : TransversePhase => hp.lift ((y 1 : ℝ) : UnitAddCircle))
    simp only [Function.Periodic.lift_coe]
    exact hu.comp (contDiff_apply ℝ ℝ (1 : Fin 2))
  · exact contDiff_const

private theorem transverseShear_matrix {u u' : ℝ → ℝ}
    (hp : Function.Periodic u 1) (hd : ∀ z, HasDerivAt u (u' z) z) (y : TransversePhase) :
    transverseDisplacementMatrix (transverseShear hp.lift) (transverseTorusProjection y) =
      !![1,u' (y 1);0,1] := by
  have he (t : ℝ) :
      hp.lift (transverseTorusProjection y 1+(t : UnitAddCircle)) = u (y 1+t) := by
    rw [show transverseTorusProjection y 1 = ((y 1 : ℝ) : UnitAddCircle) by rfl,
      ← AddCircle.coe_add,Function.Periodic.lift_coe]
  have hh : deriv (fun t : ℝ => u (y 1+t)) 0 = u' (y 1) :=
    (HasDerivAt.comp_const_add (y 1) 0 (by simpa only [add_zero] using hd (y 1))).deriv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transverseDisplacementMatrix,transverseShear,he,hh]

private theorem periodic_profile (f : UnitAddCircle → ℝ) :
    Function.Periodic (fun t : ℝ => f (t : UnitAddCircle)) 1 := by
  intro t
  change f ((t+1 : ℝ) : UnitAddCircle) = f (t : UnitAddCircle)
  have hOne : ((1 : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1,by norm_num⟩
  rw [AddCircle.coe_add,hOne,add_zero]

/-- The source's marked triangular shear fixes the last coordinate and
has exact Jacobian one. Its congruence replaces J by cF and D by B+c²F. -/
theorem exists_preliminaryTiltShear (D J F : UnitAddCircle → ℝ)
    (hJ : ContDiff ℝ ∞ (fun z : ℝ => J (z : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) :
    let c := layeredMeanSlope J F
    let B := layeredPerpendicularConductivity D J F
    ∃ (η ζ : Fin 2 → TransverseCell → ℝ),
      (∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) ∧
      (∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) ∧
      Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) ∧
      Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) ∧
      (∀ y, transverseDisplacementLift η y 1 = y 1) ∧
      (∀ z, Matrix.det (transverseDisplacementMatrix η z) = 1) ∧
      (∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η (transverseTorusProjection y) i p *
        layeredTransverseMatrix D J F (transverseTorusProjection y) p r *
        transverseDisplacementMatrix η (transverseTorusProjection y) j r) =
        layeredTransverseMatrix (fun z => B z+c^2*F z) (fun z => c*F z) F
          (transverseTorusProjection (transverseDisplacementLift η y)) i j) := by
  let c := layeredMeanSlope J F
  let r : ℝ → ℝ := fun p => J (p : UnitAddCircle)/F (p : UnitAddCircle)
  let g : ℝ → ℝ := fun p => c-r p
  have hRs : ContDiff ℝ ∞ r := hJ.div hF (fun _ => (hFpos _).ne')
  have hG : ContDiff ℝ ∞ g := contDiff_const.sub hRs
  have hP : Function.Periodic r 1 := fun t =>
    congrArg₂ (·/·) (periodic_profile J t) (periodic_profile F t)
  have hMean : (∫ p in (0:ℝ)..1,g p) = 0 := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hRs.continuous.intervalIntegrable 0 1),intervalIntegral.integral_const]
    simp [c,layeredMeanSlope,r]
  obtain ⟨u,hu,huS,huD⟩ := exists_smooth_periodic_primitive g hG
    (fun p => congrArg (c-·) (hP p)) hMean
  let η := transverseShear hu.lift
  let ζ := transverseShear (-hu.lift)
  have hNeg : Function.Periodic (-u) 1 := fun p => congrArg Neg.neg (hu p)
  have heq : hNeg.lift = -hu.lift := by
    funext z
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [Function.Periodic.lift_coe,Pi.neg_apply]
  have hLast (y : TransversePhase) : transverseDisplacementLift η y 1 = y 1 := by
    rw [transverseShear_lift]
    rfl
  refine ⟨η,ζ,transverseShear_smooth hu huS,?_,transverseShear_inverse hu.lift,?_,hLast,?_,?_⟩
  · simpa only [heq] using transverseShear_smooth hNeg huS.neg
  · have h := transverseShear_inverse (-hu.lift)
    simpa only [neg_neg] using h.rightInverse
  · intro z
    obtain ⟨p,hp⟩ := QuotientAddGroup.mk_surjective (z 0)
    obtain ⟨q,hq⟩ := QuotientAddGroup.mk_surjective (z 1)
    have hz : z = transverseTorusProjection ![p,q] := by
      funext i
      fin_cases i
      · exact hp.symm
      · exact hq.symm
    rw [hz,transverseShear_matrix hu huD,Matrix.det_fin_two]
    simp
  · intro y i j
    rw [transverseShear_matrix hu huD]
    have hz : transverseTorusProjection (transverseDisplacementLift η y) 1 =
        (y 1 : UnitAddCircle) := by
      change (transverseDisplacementLift η y 1 : UnitAddCircle) = _
      rw [hLast]
    have hFne := (hFpos (y 1 : UnitAddCircle)).ne'
    unfold layeredTransverseMatrix
    rw [hz]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two,Matrix.of_apply,layeredPerpendicularConductivity,
        transverseTorusProjection,g,r] <;>
      (try field_simp [hFne]) <;> ring

end PeriodicAcoustic.Class45

