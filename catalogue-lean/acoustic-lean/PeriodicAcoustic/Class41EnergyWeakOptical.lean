import PeriodicAcoustic.Class39OpticalPotentialTransport
import PeriodicAcoustic.Class39OpticalAxialDensity
import PeriodicAcoustic.Class41EnergyOpticalCorrection
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The energy-dependent layered optical change on the rank-one padded
weak fibre. The marked phase is retained throughout the change. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class39

attribute [local instance] circleHaarMeasureSpace

/-- The circle principal coefficient in the auxiliary three-torus. -/
def rankOneAxialField (a : Cell → ℝ) : Field :=
  fun x i j => if i = 0 ∧ j = 0 then a x else 0

/-- A marked axial optical change transports the scalar channel
potential with the same inverse Jacobian as the spectral parameter. -/
theorem axialOptical_rankOne_potential_present_iff_weighted
    {j : ℝ → ℝ} {chart : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement chart J) (α V : Cell → ℝ)
    (hV : BoundedPotential V) (hW : BoundedPotential (V ∘ displacementMap D.ψ)) :
    let a := axialOpticalTransportedProfile D.ψ J α
    let ρ := displacementJacobian D.ψ
    ∃ hρ : BoundedPotential ρ, ∀ (E : ℝ) (k : Phase),
      PresentWithPotential (rankOneAxialField α) (potentialOperator V hV) k E ↔
        PresentWithPotential (rankOneAxialField (ρ*a))
          ((potentialOperator ρ hρ).comp
            (potentialOperator (V ∘ displacementMap D.ψ) hW - (E : ℂ) • 1)) k 0 := by
  let a := axialOpticalTransportedProfile D.ψ J α
  let ρ := displacementJacobian D.ψ
  have hinverse (x : Cell) : displacementMap D.ψ (displacementMap D.χ x) = x := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends,← displacementLift_descends,D.left]
  refine smooth_displacement_potential_present_iff_weighted D.χ D.ψ
    D.smooth_forward D.smooth_inverse D.left D.right (rankOneAxialField α)
    (rankOneAxialField (ρ*a)) ?_ V (V ∘ displacementMap D.ψ) hV hW
    (Eventually.of_forall fun x => by simp only [Function.comp_apply,hinverse])
  intro x i l
  have hsum :
      (∑ p, ∑ r, displacementMatrix D.χ x i p * rankOneAxialField α x p r *
        displacementMatrix D.χ x l r) =
          displacementMatrix D.χ x i 0 * α x * displacementMatrix D.χ x l 0 := by
    rw [Finset.sum_eq_single 0 (fun p _ hp => by simp [rankOneAxialField,hp])
      (fun h => (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single 0 (fun r _ hr => by simp [rankOneAxialField,hr])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [rankOneAxialField,true_and,ite_true]
  have hAx : a (displacementMap D.χ x) = (J x)^2*α x := by
    simp only [a,axialOpticalTransportedProfile,hinverse]
  rw [hsum,D.matrix,D.matrix]
  by_cases hi : i = 0 <;> by_cases hl : l = 0
  · subst i; subst l
    simp only [rankOneAxialField,true_and,ite_true,Pi.mul_apply]
    rw [← mul_assoc,inverse_displacement_jacobian D.smooth_forward D.smooth_inverse D.left,one_mul,hAx]
    ring
  · simp only [rankOneAxialField,hi,hl,and_false,ite_false,mul_zero]
  · simp only [rankOneAxialField,hi,hl,false_and,ite_false,zero_mul,mul_zero]
  · simp only [rankOneAxialField,hi,hl,false_and,ite_false,zero_mul,mul_zero]

private theorem scalarMomentum_axial_imaginary (g : Cell → ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (x : Cell) :
    scalarMomentum 0 (fun y => -Complex.I*(g y : ℂ)) x =
      -(realCoordinateDeriv 0 g x : ℂ) := by
  have h := ((hg.hasDerivAt_translate x 0 0).const_mul (-Complex.I)).deriv
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal g hg 0] at h
  change coordinateDeriv 0 (fun y => -Complex.I*(g y : ℂ)) x = _ at h
  rw [scalarMomentum,h,← mul_assoc,neg_mul_neg,← pow_two,Complex.I_sq,neg_one_mul]

/-- The rank-one nondegenerate scalar congruence, with a common graph
multiplier and exact pairings for every vector at each phase. -/
theorem rankOneAxial_graphCongruence_weighted_symbol
    (a ρ f V : Cell → ℝ) (hρ : BoundedPotential ρ) (hV : BoundedPotential V)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfpos : ∀ x, 0 < f x)
    (ha : ∀ x, 0 < a x) (hEq : ∀ x, ρ x*a x = f x^2) (E : ℝ) :
    let z := fun x => (f x : ℂ)
    let M := smoothL2Mul z hf
    let Q := (potentialOperator ρ hρ).comp (potentialOperator V hV - (E : ℂ) • 1)
    ∃ W : CellL2 →L[ℂ] CellL2, Function.Injective M ∧
      (∀ k, ∃ G : formGraph k →L[ℂ] formGraph k,
        GraphMultiplier k M (fun i => smoothL2Mul (scalarMomentum i z) (smooth_scalarMomentum hf i)) G ∧
        Function.Bijective G ∧ ∀ v u : formGraph k,
          weakForm (rankOneAxialField 1) (formGraphEquiv k (G v)) (formGraphEquiv k (G u)) +
            inner ℂ (formGraphValue k (G v)) (W (formGraphValue k (G u))) =
          weakForm (rankOneAxialField (ρ*a)) (formGraphEquiv k v) (formGraphEquiv k u) +
            inner ℂ (formGraphValue k v) (Q (formGraphValue k u))) ∧
      ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), W u x =
        ((axialDensityCorrection 1 f x : ℂ) + ((V x : ℂ)-E)/(a x : ℂ))*u x := by
  let B := rankOneAxialField 1
  let Q := (potentialOperator ρ hρ).comp (potentialOperator V hV - (E : ℂ) • 1)
  let g := realCoordinateDeriv 0 f
  let p := scalarPhysicalFlux B f
  have hg : SmoothPeriodicScalar (fun x => (g x : ℂ)) :=
    coordinateDeriv_ofReal f hf 0 ▸ hf.coordinateDerivative 0
  have hBeq (i j : Fin 3) : (fun x => B x i j) = (fun _ : Cell => if i = 0 ∧ j = 0 then 1 else 0) := by
    funext x
    simp only [B,rankOneAxialField,Pi.one_apply]
  have hBc (i j : Fin 3) : Continuous (fun x => B x i j) := by rw [hBeq]; exact continuous_const
  have hBsym (x : Cell) (i j : Fin 3) : B x i j = B x j i := by
    simp only [B,rankOneAxialField,and_comm]
  have hp (i : Fin 3) : SmoothPeriodicScalar (p i) :=
    smooth_scalarPhysicalFlux B f (fun i j => by
      have h : (fun x => (B x i j : ℂ)) =
          (fun _ : Cell => ((if i = 0 ∧ j = 0 then 1 else 0 : ℝ) : ℂ)) := by
        funext x
        exact congrArg (fun z : ℝ => (z : ℂ)) (congrFun (hBeq i j) x)
      rw [h]
      exact contDiff_const) hf i
  have hpEq (i : Fin 3) (x : Cell) :
      p i x = if i = 0 then -Complex.I*(g x : ℂ) else 0 := by
    unfold p scalarPhysicalFlux
    by_cases hi : i = 0
    · subst i
      rw [Finset.sum_eq_single 0 (fun r _ hr => by simp [B,rankOneAxialField,hr])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [B,rankOneAxialField,true_and,Pi.one_apply,Complex.ofReal_one,one_mul,ite_true,
        scalarMomentum,coordinateDeriv_ofReal f hf 0,g]
    · simp only [B,rankOneAxialField,hi,false_and,ite_false,Complex.ofReal_zero,zero_mul,
        Finset.sum_const_zero]
  have hsymbol (x : Cell) : (axialDensityCorrection 1 f x : ℂ) =
      -(∑ i, scalarMomentum i (p i) x)/(f x : ℂ) := by
    have hp₀ : p 0 = fun y => -Complex.I*(g y : ℂ) := by
      funext y
      simpa only [ite_true] using hpEq 0 y
    have hz (i : Fin 3) (hi : i ≠ 0) : p i = 0 := funext fun y => by
      simpa only [hi,ite_false,Pi.zero_apply] using hpEq i y
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hz i hi,scalarMomentum,coordinateDeriv])
      (fun h => (h (Finset.mem_univ _)).elim), hp₀, scalarMomentum_axial_imaginary g hg, neg_neg]
    have hOne : SmoothPeriodicScalar (fun x => ((1 : Cell → ℝ) x : ℂ)) := by
      change ContDiff ℝ ∞ (fun _ : Phase => (1 : ℂ))
      exact contDiff_const
    rw [axialDensityCorrection_eq_flux (1 : Cell → ℝ) f hOne hf]
    simp only [Pi.one_apply,one_mul,Complex.ofReal_div,g]
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set Cell).Nonempty) hfc.continuousOn
  have hFloor : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x :=
    Eventually.of_forall fun x => hmin (mem_univ x)
  have hK (x : Cell) (i j : Fin 3) :
      rankOneAxialField (ρ*a) x i j = B x i j * f x^2 := by
    simp only [B,rankOneAxialField,Pi.mul_apply,hEq,ite_mul,Pi.one_apply,one_mul,zero_mul]
  have hA : BoundedField (rankOneAxialField (ρ*a)) := continuous_boundedField fun i j => by
    simp_rw [hK]
    exact (hBc i j).mul (hfc.pow 2)
  obtain ⟨W,hM,hG,hWsym⟩ := variableScalar_graph_congruence_with_symbol (rankOneAxialField (ρ*a)) B hA
    (continuous_boundedField hBc) hBsym f hf (hfpos x₀) hFloor hK p hp
      (fun _ => EventuallyEq.rfl) Q 0
  refine ⟨W,hM,?_,?_⟩
  · intro k
    obtain ⟨G,hGraph,hBij,hForm⟩ := hG k
    exact ⟨G,hGraph,hBij,fun v u => by simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using hForm v u⟩
  have hQ (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), Q u x =
      ((ρ x : ℂ)*((V x : ℂ)-E))*u x := by
    let w := potentialOperator V hV u
    filter_upwards [potentialOperator_ae ρ hρ (w-(E : ℂ) • u), potentialOperator_ae V hV u,
      Lp.coeFn_sub w ((E : ℂ) • u),Lp.coeFn_smul (E : ℂ) u] with x hx hVx hsub hsmul
    change (w-(E : ℂ) • u) x = w x + -(((E : ℂ) • u) x) at hsub
    simp only [Q,ContinuousLinearMap.comp_apply,sub_apply,smul_apply,one_apply_eq_self]
    rw [hx,hsub,hVx,hsmul]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro u
  filter_upwards [hWsym _ hQ u] with x hx
  rw [hx,Complex.ofReal_zero,sub_zero,sub_eq_add_neg,← neg_div,← hsymbol]
  have hratio : ((ρ x : ℂ)*((V x : ℂ)-E))/(f x : ℂ)^2 = ((V x : ℂ)-E)/(a x : ℂ) := by
    apply (div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hfpos x).ne'))).mpr
    erw [← Complex.ofReal_pow,← hEq,Complex.ofReal_mul]
    have ha' : (a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha x).ne'
    field_simp
  rw [hratio]
  ring

/-- Congruence by the square root of the weighted principal coefficient
turns the rank-one kinetic term into the unit circle kinetic term.
The weighted spectral parameter divides by the unweighted coefficient. -/
theorem rankOneAxial_congruence_weighted_symbol
    (a ρ f V : Cell → ℝ) (hρ : BoundedPotential ρ) (hV : BoundedPotential V)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfpos : ∀ x, 0 < f x)
    (ha : ∀ x, 0 < a x) (hEq : ∀ x, ρ x*a x = f x^2) (E : ℝ) :
    ∃ W : CellL2 →L[ℂ] CellL2,
      (∀ k : Phase, PresentWithPotential (rankOneAxialField (ρ*a))
        ((potentialOperator ρ hρ).comp (potentialOperator V hV - (E : ℂ) • 1)) k 0 ↔
          PresentWithPotential (rankOneAxialField 1) W k 0) ∧
      ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), W u x =
        ((axialDensityCorrection 1 f x : ℂ) + ((V x : ℂ)-E)/(a x : ℂ))*u x := by
  obtain ⟨W,_,hG,hSymbol⟩ := rankOneAxial_graphCongruence_weighted_symbol a ρ f V hρ hV hf hfpos ha hEq E
  refine ⟨W,fun k => ?_,hSymbol⟩
  obtain ⟨G,_,hBij,hForm⟩ := hG k
  refine potential_present_congr _ _ k k 0 _ W G hBij ?_
  intro v u
  simpa only [Complex.ofReal_zero,zero_mul,sub_zero] using hForm v u

private theorem realCoordinateDeriv_axial_lift (f : Cell → ℝ) (g : ℝ → ℝ)
    (hLift : ∀ y : Phase, f (torusProjection y) = g (y 0)) (y : Phase) :
    realCoordinateDeriv 0 f (torusProjection y) = deriv g (y 0) := by
  have hline : (fun t : ℝ => f (torusProjection y+coordinateShift 0 t)) =
      fun t : ℝ => g (y 0+t) := by
    funext t
    rw [← torusProjection_translate,hLift]
    simp [coordinateUnit]
  rw [realCoordinateDeriv,hline,deriv_comp_const_add,add_zero]

/-- The scalar correction of the padded weak fibre is the ordinary
one-dimensional correction on every real lift. -/
theorem axialDensityCorrection_unit_lift (f : Cell → ℝ) (g : ℝ → ℝ)
    (hLift : ∀ y : Phase, f (torusProjection y) = g (y 0)) (y : Phase) :
    axialDensityCorrection 1 f (torusProjection y) = deriv (deriv g) (y 0)/g (y 0) := by
  have h₁ : ∀ y : Phase, realCoordinateDeriv 0 f (torusProjection y) = deriv g (y 0) :=
    realCoordinateDeriv_axial_lift f g hLift
  have h₂ := realCoordinateDeriv_axial_lift (realCoordinateDeriv 0 f) (deriv g) h₁ y
  have hconst := realCoordinateDeriv_axial_lift (1 : Cell → ℝ) (fun _ => 1) (fun _ => rfl) y
  rw [axialDensityCorrection,h₂,hLift,hconst]
  simp

/-- The single density that performs the two scalar congruences after
the coordinate change. Its square is precisely the weighted kinetic
coefficient, even when the unweighted coefficient is variable. -/
def rankOneOpticalDensity (ψ : Fin 3 → Cell → ℝ) (J α : Cell → ℝ) (x : Cell) : ℝ :=
  Real.sqrt (J (displacementMap ψ x)*α (displacementMap ψ x))

theorem rankOneOpticalDensity_properties
    {j : ℝ → ℝ} {chart : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement chart J) (α : Cell → ℝ)
    (hJ : ContDiff ℝ ∞ (J ∘ torusProjection)) (hα : ContDiff ℝ ∞ (α ∘ torusProjection))
    (hJpos : ∀ x, 0 < J x) (hαpos : ∀ x, 0 < α x) :
    let f := rankOneOpticalDensity D.ψ J α
    SmoothPeriodicScalar (fun x => (f x : ℂ)) ∧ (∀ x, 0 < f x) ∧
      ∀ x, displacementJacobian D.ψ x*axialOpticalTransportedProfile D.ψ J α x = f x^2 := by
  let f := rankOneOpticalDensity D.ψ J α
  have hm (x : Cell) : 0 < J (displacementMap D.ψ x)*α (displacementMap D.ψ x) :=
    mul_pos (hJpos _) (hαpos _)
  have hMs : ContDiff ℝ ∞ (fun y : Phase =>
      J (displacementMap D.ψ (torusProjection y))*α (displacementMap D.ψ (torusProjection y))) := by
    simp_rw [← displacementLift_descends]
    exact (hJ.comp D.smooth_inverse.lift).mul (hα.comp D.smooth_inverse.lift)
  refine ⟨Complex.ofRealCLM.contDiff.comp (hMs.sqrt fun y => (hm (torusProjection y)).ne'),
    fun x => Real.sqrt_pos.mpr (hm x),?_⟩
  intro x
  have hi : displacementMap D.χ (displacementMap D.ψ x) = x := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends,← displacementLift_descends,D.right]
  have hj := inverse_displacement_jacobian D.smooth_forward D.smooth_inverse D.left
    (displacementMap D.ψ x)
  rw [D.jacobian,hi] at hj
  rw [show f x^2 = _ from Real.sq_sqrt (hm x).le]
  change displacementJacobian D.ψ x*(J (displacementMap D.ψ x)^2*α (displacementMap D.ψ x)) = _
  calc
    _ = (J (displacementMap D.ψ x)*displacementJacobian D.ψ x)*
        (J (displacementMap D.ψ x)*α (displacementMap D.ψ x)) := by ring
    _ = _ := by rw [hj,one_mul]

/-- The coordinate pullback and scalar congruence identify the actual
rank-one weak fibre, including the explicit new potential symbol. -/
theorem axialOptical_rankOne_present_iff_congruence_symbol
    {j : ℝ → ℝ} {chart : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement chart J) (α V f : Cell → ℝ)
    (hV : BoundedPotential V) (hV' : BoundedPotential (V ∘ displacementMap D.ψ))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfpos : ∀ x, 0 < f x)
    (ha : ∀ x, 0 < axialOpticalTransportedProfile D.ψ J α x)
    (hEq : ∀ x, displacementJacobian D.ψ x*axialOpticalTransportedProfile D.ψ J α x = f x^2)
    (E : ℝ) :
    let a := axialOpticalTransportedProfile D.ψ J α
    ∃ W : CellL2 →L[ℂ] CellL2,
      (∀ k : Phase, PresentWithPotential (rankOneAxialField α) (potentialOperator V hV) k E ↔
        PresentWithPotential (rankOneAxialField 1) W k 0) ∧
      ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), W u x =
        ((axialDensityCorrection 1 f x : ℂ)
          + ((V (displacementMap D.ψ x) : ℂ)-E)/(a x : ℂ))*u x := by
  obtain ⟨hρ,hTrans⟩ := axialOptical_rankOne_potential_present_iff_weighted D α V hV hV'
  obtain ⟨W,hCong,hSym⟩ := rankOneAxial_congruence_weighted_symbol
    (axialOpticalTransportedProfile D.ψ J α) (displacementJacobian D.ψ) f
      (V ∘ displacementMap D.ψ) hρ hV' hf hfpos ha hEq E
  exact ⟨W,fun k => (hTrans E k).trans (hCong k),hSym⟩

/-- Exact energy-dependent optical normalization of the padded circle
channel at the same marked phase, with the large scalar absorbed into
the normalized spectral parameter. -/
theorem layeredEnergy_rankOne_present_normalized
    (F B : ℝ → ℝ) {q E : ℝ}
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hFper : Function.Periodic F 1) (hBper : Function.Periodic B 1)
    (hFpos : ∀ z, 0 < F z) (hE : 0 < E)
    (hWeight : ∀ z, 0 < layeredEnergyWeight B (q^2/E) z)
    (l : ℝ) :
    let chart := layeredEnergyOpticalChart F B (q^2/E) hF hB hFper hBper hFpos hWeight
    let e := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
    let V := axialProfile (fun z => q^2*B z)
    ∃ (hV : BoundedPotential V) (W : CellL2 →L[ℂ] CellL2),
      (∀ k : Phase, PresentWithPotential (rankOneAxialField (axialProfile F)) (potentialOperator V hV) k l ↔
        PresentWithPotential (rankOneAxialField 1) W k e) ∧
      ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), ∀ y : Phase, torusProjection y = x →
        W u x = ((layeredEnergyDensityCorrection F chart (y 0) -
          (l-E)/layeredEnergyOpticalPrincipal F chart (y 0) : ℝ) : ℂ)*u x := by
  let C := layeredEnergyWeight B (q^2/E)
  let j := opticalJacobian F C
  let J := axialProfile j
  let chart := layeredEnergyOpticalChart F B (q^2/E) hF hB hFper hBper hFpos hWeight
  let e := E*opticalLength F C^2
  have hjper := opticalJacobian_periodic F C hFper (layeredEnergyWeight_periodic hBper _)
  have hjpos := opticalJacobian_pos F C hF.continuous
    (layeredEnergyWeight_smooth hB _).continuous hFpos hWeight
  have hJs := axialProfile_smooth j hjper
    (opticalJacobian_smooth F C hF (layeredEnergyWeight_smooth hB _) hFpos hWeight)
  let D := chart.displacements J (axialProfile_lift j hjper) hjpos
  let α := axialProfile F
  let V := axialProfile (fun z => q^2*B z)
  let a := axialOpticalTransportedProfile D.ψ J α
  let f := rankOneOpticalDensity D.ψ J α
  have hVper : Function.Periodic (fun z => q^2*B z) 1 := fun z => by
    change q^2*B (z+1) = q^2*B z
    rw [hBper z]
  have hVs := axialProfile_smooth _ hVper (contDiff_const.mul hB)
  have hV := continuous_boundedPotential (torusProjection_quotient.continuous_iff.mpr hVs.continuous)
  have hV' := continuous_boundedPotential
    ((torusProjection_quotient.continuous_iff.mpr hVs.continuous).comp D.smooth_inverse.map_continuous)
  obtain ⟨hf,hfpos,hEq⟩ := rankOneOpticalDensity_properties D α hJs
    (axialProfile_smooth F hFper hF) (axialProfile_positive j hjpos) (axialProfile_positive F hFpos)
  have ha (x : Cell) : 0 < a x :=
    mul_pos (sq_pos_of_pos (axialProfile_positive j hjpos _)) (axialProfile_positive F hFpos _)
  obtain ⟨P,hTransport,hSymbol⟩ :=
    axialOptical_rankOne_present_iff_congruence_symbol D α V f hV hV' hf hfpos ha hEq l
  let W := P+(e : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hVlift (y : Phase) : V (displacementMap D.ψ (torusProjection y)) =
      q^2*B (chart.map.symm (y 0)) := by
    unfold V
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift _ hVper]
    simp [axialCoordinateLift]
  have halift (y : Phase) : a (torusProjection y) = layeredEnergyOpticalPrincipal F chart (y 0) := by
    unfold a α
    rw [axialOpticalTransportedProfile_lift D (axialProfile_lift j hjper),axialProfile_lift F hFper]
    simp [layeredEnergyOpticalPrincipal,axialCoordinateLift,mul_comm]
  have hflift (y : Phase) : f (torusProjection y) = layeredEnergyDensity F chart (y 0) := by
    unfold f rankOneOpticalDensity J α
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift j hjper,axialProfile_lift F hFper]
    simp [layeredEnergyDensity,axialCoordinateLift,mul_comm,j,C]
  refine ⟨hV,W,?_⟩
  constructor
  · intro k
    have hShift := presentWithPotential_shift_iff (rankOneAxialField 1) P k 0 e
    rw [zero_add] at hShift
    exact (hTransport k).trans hShift.symm
  · intro u
    have hSc : ((e : ℂ) • (1 : CellL2 →L[ℂ] CellL2)) u = (e : ℂ) • u := by
      simp only [smul_apply,one_apply_eq_self]
    filter_upwards [hSymbol u,Lp.coeFn_add (P u) ((e : ℂ) • u),Lp.coeFn_smul (e : ℂ) u]
      with x hx hadd hsmul
    intro y hy
    subst x
    change P u (torusProjection y) =
      ((axialDensityCorrection 1 f (torusProjection y) : ℂ)
        + ((V (displacementMap D.ψ (torusProjection y)) : ℂ)-l)/(a (torusProjection y) : ℂ))*
        u (torusProjection y) at hx
    simp only [W,add_apply,hSc]
    change (P u+(e : ℂ) • u) (torusProjection y) =
      P u (torusProjection y)+((e : ℂ) • u) (torusProjection y) at hadd
    rw [hadd,hx,hsmul,axialDensityCorrection_unit_lift f _ hflift,hVlift,halift]
    simp only [Pi.smul_apply,smul_eq_mul,← Complex.ofReal_sub,← Complex.ofReal_div]
    have hSplit : (q^2*B (chart.map.symm (y 0))-l)/layeredEnergyOpticalPrincipal F chart (y 0) =
        -e-(l-E)/layeredEnergyOpticalPrincipal F chart (y 0) := by
      have hLarge : (q^2*B (chart.map.symm (y 0))-E)/layeredEnergyOpticalPrincipal F chart (y 0) = -e := by
        simpa only [e,neg_mul] using layeredEnergyOptical_largeTerm_div F B hE hFpos hWeight
          hF.continuous hB.continuous chart (y 0)
      rw [← hLarge,← sub_div]
      congr 1
      ring
    rw [hSplit]
    unfold layeredEnergyDensityCorrection
    push_cast
    ring

end PeriodicAcoustic.Class41
