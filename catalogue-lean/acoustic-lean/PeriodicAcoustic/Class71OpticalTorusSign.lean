import PeriodicAcoustic.Class71OpticalCoordinateSign
import PeriodicAcoustic.Class71OpticalTorusDisplacements
import PeriodicAcoustic.AdjugateConductivity

/-! The harmonic axial chart supplies the physical unitary optical sign
on both the periodic L² space and the weak form graph. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff Matrix InnerProductSpace

namespace PeriodicAcoustic.Class71

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem opticalMap_left {a a' : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift a') (displacementLift a)) :
    Function.LeftInverse (displacementMap a') (displacementMap a) := by
  intro x
  obtain ⟨p,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,h]

private theorem opticalMap_inverseShift {a a' : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift a') (displacementLift a)) (x : Cell) (i : Fin 3) :
    a' i (displacementMap a x) = -a i x := by
  obtain ⟨p,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends]
  have hh := congrFun (h p) i
  change p i+a i (torusProjection p)+a' i (torusProjection (displacementLift a p)) = p i at hh
  linarith

private theorem opticalMap_bounded {a a' : Fin 3 → Cell → ℝ}
    (ha : SmoothDisplacement a) (ha' : SmoothDisplacement a')
    (hl : Function.LeftInverse (displacementLift a') (displacementLift a))
    (hr : Function.RightInverse (displacementLift a') (displacementLift a)) :
    BoundedChartMap (displacementMap a) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    ha.jacobian_continuous.continuousOn
  exact BoundedChartMap.of_integral_substitution _ ha.map_continuous.measurable _
    (ha.jacobian_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ (displacementJacobian_pos_of_inverse ha ha' hl x)
    (Eventually.of_forall fun y => hx (mem_univ y)) (ha.integral_substitution ⟨hl.injective,hr.surjective⟩)

private def opticalDisplacementPhaseMap (a : Fin 3 → Cell → ℝ) (ha : SmoothDisplacement a) : C(Cell,ℂ) :=
  ⟨displacementPhase opticalHalfPeriodPhase a,
    Complex.continuous_exp.comp (continuous_finsetSum _ (fun i _ =>
      (continuous_const.mul (ha.complex_coord i).continuous).mul continuous_const))⟩

private theorem opticalDisplacementPhase_inverse (a a' : Fin 3 → Cell → ℝ) (x y : Cell)
    (h : ∀ i, a' i y = -a i x) :
    displacementPhase opticalHalfPeriodPhase a x * displacementPhase opticalHalfPeriodPhase a' y = 1 := by
  simp only [displacementPhase,← Complex.exp_add,h,Complex.ofReal_neg,mul_neg,neg_mul,
    Finset.sum_neg_distrib,add_neg_cancel,Complex.exp_zero]

private theorem optical_pullback_character_ae (k : Phase) (a : Fin 3 → Cell → ℝ)
    (T : CellL2 →L[ℂ] CellL2) (hF : Measure.QuasiMeasurePreserving (displacementMap a)
      (volume : Measure Cell) volume)
    (hT : ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T g x =
      displacementPhase k a x * g (displacementMap a x)) (n : Index) :
    ∀ᵐ x ∂(volume : Measure Cell), T (mFourierBasis n) x =
      displacementPhase k a x * mFourier n (displacementMap a x) := by
  have he : (fun x => mFourierBasis (d := Fin 3) n x) =ᵐ[volume] mFourier n := by
    rw [coe_mFourierBasis]
    exact coeFn_mFourierLp 2 n
  filter_upwards [hT (mFourierBasis n),hF.ae_eq_comp he] with x hx h
  exact hx.trans (congrArg (fun z => displacementPhase k a x * z) h)

private theorem exists_opticalDisplacementPullbacks (a a' : Fin 3 → Cell → ℝ)
    (ha : SmoothDisplacement a) (ha' : SmoothDisplacement a')
    (hl : Function.LeftInverse (displacementLift a') (displacementLift a))
    (hr : Function.RightInverse (displacementLift a') (displacementLift a))
    (hF : BoundedChartMap (displacementMap a)) (hG : BoundedChartMap (displacementMap a')) :
    ∃ (P : FibreCoordinatePullback (displacementMap a) (displacementMatrix a) opticalHalfPeriodPhase opticalHalfPeriodPhase)
      (T : CellL2 ≃L[ℂ] CellL2),
      ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T u x = P.phase x * u (displacementMap a x) := by
  let D := displacementMatrix a
  let R := displacementMatrix a'
  let k := opticalHalfPeriodPhase
  let phase := displacementPhase k a
  have hDb := continuous_boundedField ha.matrix_continuous
  have hRb := continuous_boundedField ha'.matrix_continuous
  obtain ⟨T,hT,hT'⟩ := exists_phasePullbackEquiv hF hG (opticalMap_left hl) (opticalMap_left hr)
    (opticalDisplacementPhaseMap a ha) (opticalDisplacementPhaseMap a' ha')
    (fun x => opticalDisplacementPhase_inverse a a' x _ (opticalMap_inverseShift hl x))
    (fun y => opticalDisplacementPhase_inverse a' a y _ (opticalMap_inverseShift hr y))
  have hChain := chainOnCharacters_of_displacement k a ha.complex_coord D hDb ha.matrix_complex
    T.toContinuousLinearMap (optical_pullback_character_ae k a _ hF.quasiMeasurePreserving hT)
  have hChain' := chainOnCharacters_of_displacement k a' ha'.complex_coord R hRb ha'.matrix_complex
    T.symm.toContinuousLinearMap (optical_pullback_character_ae k a' _ hG.quasiMeasurePreserving hT')
  let J := chartJacobianFactor D hDb T.toContinuousLinearMap
  obtain ⟨U,hv,hg⟩ := exists_graphEquiv_of_character_chains k k T J _ hChain hChain'
  let P : FibreCoordinatePullback (displacementMap a) D k k :=
    { map := U
      phase := phase
      phase_unit := Eventually.of_forall (displacementPhase_unit k a)
      value_ae := by
        intro u
        rw [hv]
        exact hT _
      grad_ae := by
        intro u p
        let g (i : Fin 3) := formGraphGrad k i u
        have he (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell), J p i (g i) x =
            (D x i p : ℂ)*(phase x*g i (displacementMap a x)) := by
          filter_upwards [fieldEntryCLM_ae D hDb i p (T (g i)),hT (g i)] with x h1 h2
          exact h1.trans (by rw [h2]; rfl)
        rw [hg]
        filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => J p i (g i)),ae_all_iff.mpr he]
          with x hx hterm
        change (∑ i, J p i (g i)) x = phase x * ∑ i, (D x i p : ℂ)*g i (displacementMap a x)
        rw [hx]
        simp only [Finset.sum_apply,hterm,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  exact ⟨P,T,hT⟩

structure HarmonicAxialOpticalSignData (b : C(Cell,ℝ)) where
  forward : Fin 3 → Cell → ℝ
  inverse : Fin 3 → Cell → ℝ
  hSmoothForward : SmoothDisplacement forward
  hSmoothInverse : SmoothDisplacement inverse
  hLeft : Function.LeftInverse (displacementLift inverse) (displacementLift forward)
  hRight : Function.RightInverse (displacementLift inverse) (displacementLift forward)
  hTransverse : ∀ x (i : Fin 2), displacementMap forward x i.succ = x i.succ
  P : FibreCoordinatePullback (displacementMap forward) (displacementMatrix forward)
    opticalHalfPeriodPhase opticalHalfPeriodPhase
  g : C(Cell,ℝ)
  hg : ContDiff ℝ ∞ (g ∘ torusProjection)
  hgPos : ∀ x, 0 < g x
  U : CellL2 ≃L[ℂ] CellL2
  UG : formGraph 0 ≃L[ℂ] formGraph 0
  hF : Measure.QuasiMeasurePreserving (displacementMap forward) (volume : Measure Cell) volume
  hInt : ∀ f : Cell → ℂ, (∫ x, f x) =
    ∫ x, ((opticalHarmonicTorusValue b x/b x : ℝ) : ℂ)*f (displacementMap forward x)
  hColumn : ∀ x i, displacementMatrix forward x i 0 =
    if i = 0 then opticalHarmonicTorusValue b x/b x else 0
  hRows : ∀ x (i : Fin 2) k, displacementMatrix forward x i.succ k = if i.succ = k then 1 else 0
  hgSq : ∀ x, g x^2 = opticalHarmonicTorusValue b x/b x
  hU : ∀ u : CellL2, ∀ᵐ x ∂(volume : Measure Cell),
    U u x = P.phase x * (g x : ℂ)*u (displacementMap forward x)
  hUG : ∀ u, UG u = opticalHalfDensityPullback P g hg u

/-- The chart, Jacobian, and half-density operators are determined from
the smooth positive physical axial coefficient. -/
theorem exists_harmonicAxialOpticalSign (b : C(Cell,ℝ))
    (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hpos : ∀ x, 0 < b x) :
    Nonempty (HarmonicAxialOpticalSignData b) := by
  obtain ⟨a,a',ha,ha',hl,hr,hCoords,hCol,hRows,hJac⟩ := exists_harmonicAxialDisplacements b hb hpos
  let j (x : Cell) := opticalHarmonicTorusValue b x/b x
  have hjp (x : Cell) : 0 < j x := div_pos (opticalHarmonicTorus_pos b hb hpos x) (hpos x)
  have hjs : ContDiff ℝ ∞ (j ∘ torusProjection) :=
    (opticalHarmonicTorus_contDiff b hb hpos).div hb (fun x => (hpos (torusProjection x)).ne')
  have hjc : Continuous j := torusProjection_quotient.continuous_iff.mpr hjs.continuous
  let g : C(Cell,ℝ) := ⟨fun x => Real.sqrt (j x),Real.continuous_sqrt.comp hjc⟩
  have hg : ContDiff ℝ ∞ (g ∘ torusProjection) := hjs.sqrt (fun x => (hjp (torusProjection x)).ne')
  have hgp (x : Cell) : 0 < g x := Real.sqrt_pos.2 (hjp x)
  have hF := opticalMap_bounded ha ha' hl hr
  have hG := opticalMap_bounded ha' ha hr hl
  obtain ⟨P,T,hT⟩ := exists_opticalDisplacementPullbacks a a' ha ha' hl hr hF hG
  obtain ⟨UG,hUG⟩ := exists_opticalHalfDensityGraphEquiv P g hg hgp
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    g.continuous.continuousOn
  have hc := physical_scalar_coercive g (realProfileMul g) (realProfileMul_ae g) (g x₀)
    (Eventually.of_forall (fun x => hmin (mem_univ x)))
  let U := T.trans (hc.equiv (hgp x₀))
  refine ⟨⟨a,a',ha,ha',hl,hr,?_,P,g,hg,hgp,U,UG,hF.quasiMeasurePreserving,?_,hCol,hRows,
    (fun x => Real.sq_sqrt (hjp x).le),?_,hUG⟩⟩
  · intro x i
    obtain ⟨p,rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends,hCoords]
    fin_cases i <;> rfl
  · intro f
    simpa only [hJac] using ha.integral_substitution ⟨hl.injective,hr.surjective⟩ f
  · intro v
    change ∀ᵐ x ∂(volume : Measure Cell), realProfileMul g (T v) x = _
    filter_upwards [realProfileMul_ae g (T v),hT v] with x hx hy
    rw [hx,hy]
    ring

namespace HarmonicAxialOpticalSignData

variable {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)

def transportedProfile (a : C(Cell,ℝ)) : C(Cell,ℝ) :=
  a.comp ⟨displacementMap D.inverse,D.hSmoothInverse.map_continuous⟩

theorem transportedProfile_at_forward (a : C(Cell,ℝ)) (x : Cell) :
    D.transportedProfile a (displacementMap D.forward x) = a x :=
  congrArg a (opticalMap_left D.hLeft x)

theorem transportedProfile_contDiff (a : C(Cell,ℝ))
    (ha : ContDiff ℝ ∞ (a ∘ torusProjection)) :
    ContDiff ℝ ∞ (D.transportedProfile a ∘ torusProjection) := by
  have h := ha.comp D.hSmoothInverse.lift
  have he : D.transportedProfile a ∘ torusProjection =
      (a ∘ torusProjection) ∘ displacementLift D.inverse := by
    funext p
    change a (displacementMap D.inverse (torusProjection p)) =
      a (torusProjection (displacementLift D.inverse p))
    rw [displacementLift_descends]
  rw [he]
  exact h

theorem stationary_value (a : C(Cell,ℝ)) (ha : AxiallyStationary a) (x : Cell) :
    a (displacementMap D.forward x) = a x := by
  let F := displacementMap D.forward
  obtain ⟨t,ht⟩ := Quotient.exists_rep (F x 0 - x 0)
  change (t : UnitAddCircle) = F x 0 - x 0 at ht
  have hEq : F x = x + coordinateShift 0 t := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change F x 0 = x 0 + (t : UnitAddCircle)
      rw [ht]
      abel
    · simp only [F,D.hTransverse,Pi.add_apply,coordinateShift,Pi.single_eq_of_ne (Fin.succ_ne_zero i),add_zero]
  change a (F x) = a x
  rw [hEq]
  exact ha x t

theorem sign_isSymmetric :
    (opticalConjugatedSign D.U).toLinearMap.IsSymmetric :=
  opticalConjugatedSign_isSymmetric D.U
    (opticalHalfDensityL2_inner D.P _ D.g D.hgSq D.hInt D.U D.hU)

theorem sign_norm (f : CellL2) : ‖opticalConjugatedSign D.U f‖ = ‖f‖ :=
  opticalConjugatedSign_norm D.U
    (opticalHalfDensityL2_inner D.P _ D.g D.hgSq D.hInt D.U D.hU) f

theorem sign_matches_value (u : formGraph 0) :
    formGraphValue 0 (opticalConjugatedSignGraph D.UG u) =
      opticalConjugatedSign D.U (formGraphValue 0 u) :=
  opticalConjugatedSign_matches_value D.U D.UG
    (opticalHalfDensityGraphEquiv_matches_value D.P D.g D.hg D.U D.UG D.hU D.hUG) u

theorem sign_commutes_stationary (a : C(Cell,ℝ)) (ha : AxiallyStationary a) (f : CellL2) :
    opticalConjugatedSign D.U (realProfileMul a f) = realProfileMul a (opticalConjugatedSign D.U f) :=
  opticalConjugatedSign_commutes_stationary D.P D.g D.hF D.U D.hU a a
    (fun x => (D.stationary_value a ha x).symm) ha f

theorem sign_axialSupply (hb : ContDiff ℝ ∞ (b ∘ torusProjection))
    (hpos : ∀ x, 0 < b x) (u : formGraph 0) :
    2*Real.pi*opticalWeightedMass (opticalHarmonicTorusProfile b hb hpos) (formGraphValue 0 u) ≤
      (opticalAxialTransportPairing b (opticalConjugatedSignGraph D.UG u) u).re := by
  let bbar := opticalHarmonicTorusProfile b hb hpos
  have hs : AxiallyStationary bbar := opticalHarmonicTorus_stationary b
  have hf (x : Cell) : bbar x = bbar (displacementMap D.forward x) :=
    (D.stationary_value bbar hs x).symm
  have hJ (x : Cell) : b x*(opticalHarmonicTorusValue b x/b x) = bbar (displacementMap D.forward x) := by
    rw [← hf]
    change b x*(opticalHarmonicTorusValue b x/b x) = opticalHarmonicTorusValue b x
    rw [mul_comm,div_mul_cancel₀ _ (hpos x).ne']
  exact opticalConjugatedSignGraph_axialSupply D.P _ D.hColumn D.hInt D.hF D.g b bbar bbar D.hg D.hgSq
    hJ hf hs (fun x => (opticalHarmonicTorus_pos b hb hpos x).le) D.UG D.hUG u

end HarmonicAxialOpticalSignData

end PeriodicAcoustic.Class71

