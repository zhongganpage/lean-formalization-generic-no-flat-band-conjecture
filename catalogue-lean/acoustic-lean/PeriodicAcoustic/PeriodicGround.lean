import PeriodicAcoustic.Class18FrozenCircleGraph
import PeriodicAcoustic.Class43TransverseRayleighAttainment
import PeriodicAcoustic.Class44LowEnergyRankPaddedLift
import PeriodicAcoustic.Class44HighEnergyRankCircle
import PeriodicAcoustic.FastMatchingObstructions
import PeriodicAcoustic.Class69WeakFluxSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone

/-! Actual normalized periodic ground states for the constant-stiffness scalar circle pencil.
The lowest Rayleigh level is attained, strictly increases for a nonconstant potential,
and has positive stiffness derivative at each differentiability point. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace Topology BigOperators

namespace PeriodicAcoustic.Remark066

open Class18 Class37 Class41 Class43 Class44 Class69
open private compact_ground_state from PeriodicAcoustic.Class43TransverseRayleighAttainment
open private axialCircleLift axialCoordinate_measurePreserving from
  PeriodicAcoustic.Class69CircleProfileMultiplier

attribute [local instance] circleHaarMeasureSpace

private def asShiftedCircle : frozenCircleGraph →ₗ[ℂ] ShiftedCircleGraph 0 where
  toFun u := ⟨(frozenCircleValue u, frozenCircleMomentum u),
    (mem_shiftedCircleGraph_iff _ _).mpr (by
      intro n
      rw [add_zero]
      exact frozenCircleMomentum_weak u n)⟩
  map_add' u v := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' c u := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

private theorem complex_re_inner_self_eq_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H) : (inner ℂ u u).re = ‖u‖^2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

private theorem frozenCircle_norm_sq (u : frozenCircleGraph) :
    ‖u‖^2 = ‖frozenCircleValue u‖^2 + ‖frozenCircleMomentum u‖^2 := by
  have h := congrArg Complex.re (frozenCircleGraph_inner u u)
  simpa only [Complex.add_re, complex_re_inner_self_eq_sq] using h

private theorem paddedCircleLift_formula (u : ShiftedCircleGraph 0) :
    formGraphEquiv 0 (paddedCirclePhysicalGraphLift 0 0 u) = paddedCircleFormLift 0 0 u := by
  let v := paddedCircleFormLift (0:Phase) 0 u
  let g : paddedChannelGraph (0:Phase) 0 :=
    ⟨(formGraphEquiv 0).symm v, paddedCircleValueLift_support 0 _⟩
  have hg : paddedChannelGraphEquiv 0 0 g = u := paddedCircleForm_restrict_lift 0 0 u
  change formGraphEquiv 0 ((paddedChannelGraphEquiv 0 0).symm u).val = v
  rw [← hg, LinearEquiv.symm_apply_apply]
  exact (formGraphEquiv 0).apply_symm_apply v

private def frozenGraphEmbed : frozenCircleGraph →L[ℂ] formGraph 0 :=
  ((paddedCirclePhysicalGraphLift 0 0).comp asShiftedCircle).mkContinuous 1 (by
    intro u
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := formGraph_norm_sq 0 (((paddedCirclePhysicalGraphLift 0 0).comp asShiftedCircle) u)
    change ‖((paddedCirclePhysicalGraphLift 0 0).comp asShiftedCircle) u‖^2 =
      ‖(formGraphEquiv 0 (paddedCirclePhysicalGraphLift 0 0 (asShiftedCircle u))).val‖^2 +
        ∑ j, ‖(formGraphEquiv 0 (paddedCirclePhysicalGraphLift 0 0 (asShiftedCircle u))).grad j‖^2 at h
    rw [paddedCircleLift_formula] at h
    rw [h, frozenCircle_norm_sq]
    simp [paddedCircleFormLift, Fin.sum_univ_three, paddedCircleValueLift_norm,
      asShiftedCircle, shiftedCircleValue, shiftedCircleMomentum])

/-- The one-dimensional form-domain embedding into physical L² is compact. -/
theorem isCompactOperator_frozenCircleValue : IsCompactOperator frozenCircleValue := by
  let R := layeredChannelRestriction 0 0 0
  have h := (isCompactOperator_formGraphValue.comp_clm frozenGraphEmbed).clm_comp R
  have he : frozenCircleValue = R.comp ((formGraphValue 0).comp frozenGraphEmbed) := by
    apply ContinuousLinearMap.ext
    intro u
    change frozenCircleValue u = R (formGraphValue 0 (paddedCirclePhysicalGraphLift 0 0 (asShiftedCircle u)))
    change frozenCircleValue u = R (formGraphEquiv 0 (paddedCirclePhysicalGraphLift 0 0 (asShiftedCircle u))).val
    rw [paddedCircleLift_formula]
    exact (paddedCircleValue_restrict_lift 0 (frozenCircleValue u)).symm
  rwa [he]

private theorem circleMultiplier_selfAdjoint (V : C(UnitAddCircle,ℝ)) :
    IsSelfAdjoint (axialCircleProfileMultiplier V) := by
  let J := axialCircleLift.toContinuousLinearMap
  let W := potentialOperator (fun x : Cell => V (x 0))
    (continuous_boundedPotential (V.continuous.comp (continuous_apply 0)))
  have hW : IsSelfAdjoint W := potentialOperator_isSelfAdjoint _ _
  change W.adjoint = W at hW
  change IsSelfAdjoint (J.adjoint.comp (W.comp J))
  change (J.adjoint.comp (W.comp J)).adjoint = J.adjoint.comp (W.comp J)
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc, hW]

def circleGroundPencil (a : ℝ) (V : C(UnitAddCircle,ℝ)) : frozenCircleGraph →L[ℂ] frozenCircleGraph :=
  (a : ℂ) • frozenCircleMomentum.adjoint.comp frozenCircleMomentum +
    frozenCircleValue.adjoint.comp ((axialCircleProfileMultiplier V).comp frozenCircleValue)

theorem circleGroundPencil_pairing (a : ℝ) (V : C(UnitAddCircle,ℝ)) (v u : frozenCircleGraph) :
    inner ℂ v (circleGroundPencil a V u) =
      (a : ℂ) * inner ℂ (frozenCircleMomentum v) (frozenCircleMomentum u) +
        inner ℂ (frozenCircleValue v) (axialCircleProfileMultiplier V (frozenCircleValue u)) := by
  simp only [circleGroundPencil, add_apply, smul_apply,
    inner_add_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  congr 1
  calc
    _ = (a : ℂ) * inner ℂ v (frozenCircleMomentum.adjoint (frozenCircleMomentum u)) :=
      inner_smul_right v _ (a : ℂ)
    _ = _ := congrArg ((a : ℂ) * ·) (frozenCircleMomentum.adjoint_inner_right v _)

private theorem circleGroundPencil_selfAdjoint (a : ℝ) (V : C(UnitAddCircle,ℝ)) :
    IsSelfAdjoint (circleGroundPencil a V) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (circleGroundPencil a V u) v = inner ℂ u (circleGroundPencil a V v)
  rw [← inner_conj_symm (circleGroundPencil a V u) v, circleGroundPencil_pairing,
    circleGroundPencil_pairing, map_add, map_mul, Complex.conj_ofReal,
    inner_conj_symm, inner_conj_symm]
  congr 1
  exact (circleMultiplier_selfAdjoint V).isSymmetric (frozenCircleValue u) (frozenCircleValue v)

def normalizedCircleGroundEnergy (a : ℝ) (V : C(UnitAddCircle,ℝ)) : ℝ :=
  sInf {e : ℝ | ∃ u : frozenCircleGraph,
    ‖frozenCircleValue u‖ = 1 ∧ (inner ℂ u (circleGroundPencil a V u)).re = e}

theorem normalizedCircleGroundEnergy_attained {a : ℝ} (ha : 0 < a) (V : C(UnitAddCircle,ℝ)) :
    let e := normalizedCircleGroundEnergy a V
    ∃ u : frozenCircleGraph, ‖frozenCircleValue u‖ = 1 ∧
      (∀ v, e * ‖frozenCircleValue v‖^2 ≤ (inner ℂ v (circleGroundPencil a V v)).re) ∧
      (∀ v, inner ℂ v (circleGroundPencil a V u) = (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u)) := by
  let M := frozenCircleValue.adjoint.comp frozenCircleValue
  let c := ‖axialCircleProfileMultiplier V‖ + 1
  let P := circleGroundPencil a V + (c : ℂ) • M
  have hc : 0 < c := by dsimp [c]; positivity
  have hM (v u : frozenCircleGraph) : inner ℂ v (M u) = inner ℂ (frozenCircleValue v) (frozenCircleValue u) :=
    frozenCircleValue.adjoint_inner_right v (frozenCircleValue u)
  have hP (v u : frozenCircleGraph) : inner ℂ v (P u) = inner ℂ v (circleGroundPencil a V u) +
      (c : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u) := by
    simp only [P, add_apply, smul_apply, inner_add_right]
    congr 1
    calc
      _ = (c : ℂ) * inner ℂ v (M u) := inner_smul_right v _ (c : ℂ)
      _ = _ := congrArg ((c : ℂ) * ·) (hM v u)
  have hPs : IsSelfAdjoint P := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change inner ℂ (P u) v = inner ℂ u (P v)
    rw [← inner_conj_symm (P u) v, hP, hP, map_add, map_mul, Complex.conj_ofReal,
      inner_conj_symm, inner_conj_symm]
    congr 1
    exact (circleGroundPencil_selfAdjoint a V).isSymmetric u v
  have hd : 0 < min a 1 := lt_min ha zero_lt_one
  have hPc : ComplexCoercive P (min a 1) := by
    intro u
    let f := frozenCircleValue u
    let g := frozenCircleMomentum u
    have hq : -(‖axialCircleProfileMultiplier V‖*‖f‖^2) ≤
        (inner ℂ f (axialCircleProfileMultiplier V f)).re := by
      have h₀ := neg_le_abs (inner ℂ f (axialCircleProfileMultiplier V f)).re
      have h₁ := Complex.abs_re_le_norm (inner ℂ f (axialCircleProfileMultiplier V f))
      have h₂ := norm_inner_le_norm (𝕜 := ℂ) f (axialCircleProfileMultiplier V f)
      have h₃ := mul_le_mul_of_nonneg_left ((axialCircleProfileMultiplier V).le_opNorm f) (norm_nonneg f)
      nlinarith only [h₀, h₁, h₂, h₃]
    rw [hP, circleGroundPencil_pairing, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      complex_re_inner_self_eq_sq, complex_re_inner_self_eq_sq, frozenCircle_norm_sq]
    have hf := mul_le_mul_of_nonneg_right (min_le_right a 1) (sq_nonneg ‖f‖)
    have hg := mul_le_mul_of_nonneg_right (min_le_left a 1) (sq_nonneg ‖g‖)
    dsimp [c]
    dsimp [f,g] at hf hg hq
    nlinarith only [hf, hg, hq]
  have hVnz : ∃ x, frozenCircleValue x ≠ 0 := by
    refine ⟨frozenCircleBasisVector 0, ?_⟩
    change (fourierBasis 0 : AxialCircleL2) ≠ 0
    exact fourierBasis.orthonormal.ne_zero 0
  obtain ⟨q,u,hu,hLow,hEig⟩ := compact_ground_state P frozenCircleValue
    hPs.isSymmetric isCompactOperator_frozenCircleValue hVnz hd hPc
  have hELow (v : frozenCircleGraph) :
      (q-c) * ‖frozenCircleValue v‖^2 ≤ (inner ℂ v (circleGroundPencil a V v)).re := by
    have h := hLow v
    rw [hP, Complex.add_re, Complex.re_ofReal_mul, complex_re_inner_self_eq_sq] at h
    linarith only [h]
  have hEEig (v : frozenCircleGraph) : inner ℂ v (circleGroundPencil a V u) =
      ((q-c) : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u) := by
    have h := hEig v
    rw [hP] at h
    linear_combination h
  have hEn : (inner ℂ u (circleGroundPencil a V u)).re = q-c := by
    rw [hEEig, ← Complex.ofReal_sub, Complex.re_ofReal_mul, complex_re_inner_self_eq_sq, hu, one_pow, mul_one]
  have hLeast : IsLeast {e : ℝ | ∃ u : frozenCircleGraph,
      ‖frozenCircleValue u‖ = 1 ∧ (inner ℂ u (circleGroundPencil a V u)).re = e} (q-c) := by
    refine ⟨⟨u,hu,hEn⟩, ?_⟩
    rintro y ⟨v,hv,rfl⟩
    simpa [hv] using hELow v
  have he : normalizedCircleGroundEnergy a V = q-c := hLeast.csInf_eq
  exact ⟨u,hu,by simpa only [he] using hELow,by simpa only [he, Complex.ofReal_sub] using hEEig⟩

private def constCircle (a : ℝ) : C(UnitAddCircle,ℝ) := ContinuousMap.const UnitAddCircle a

private theorem circlePotential_add_const (a : C(UnitAddCircle,ℝ)) (c : ℝ) (u : AxialCircleL2) :
    axialCircleProfileMultiplier (a+constCircle c) u =
      axialCircleProfileMultiplier a u+(c:ℂ) • u := by
  apply Lp.ext
  filter_upwards [axialCircleProfileMultiplier_ae (a+constCircle c) u,
    axialCircleProfileMultiplier_ae a u,Lp.coeFn_add (axialCircleProfileMultiplier a u) ((c:ℂ) • u),
    Lp.coeFn_smul (c:ℂ) u] with x h₀ h₁ h₂ h₃
  rw [h₀,h₂,Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul,h₁,ContinuousMap.add_apply,
    constCircle,ContinuousMap.const_apply,Complex.ofReal_add,add_mul]

private theorem circleMultiplier_const (a : ℝ) (u : AxialCircleL2) :
    axialCircleProfileMultiplier (constCircle a) u = (a:ℂ) • u := by
  apply Lp.ext
  filter_upwards [axialCircleProfileMultiplier_ae (constCircle a) u,
    Lp.coeFn_smul (a:ℂ) u] with t h₀ h₁
  exact h₀.trans h₁.symm

private def shiftedGroundPotential (V : C(UnitAddCircle,ℝ)) (e : ℝ) : C(UnitAddCircle,ℝ) :=
  V + constCircle (-e)

private theorem groundEigen_frozenPencil_eq_zero (a e : ℝ) (V : C(UnitAddCircle,ℝ))
    (u : frozenCircleGraph)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) = (e:ℂ) *
      inner ℂ (frozenCircleValue v) (frozenCircleValue u)) :
    frozenCirclePencil (constCircle a) (shiftedGroundPotential V e) 0 u = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_zero_right, frozenCirclePencil_pairing]
  simp only [map_zero, frozenCircleKinetic, zero_smul, add_zero, circleMultiplier_const,
    inner_smul_right, shiftedGroundPotential, circlePotential_add_const,
    inner_add_right, Complex.ofReal_neg]
  rw [← add_assoc, ← circleGroundPencil_pairing, he]
  ring

/-- The physical ground state gives its exact value and derivative/flux on the circle. -/
def groundEigen_toWeakScalarFlux (a e : ℝ) (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) = (e:ℂ) *
      inner ℂ (frozenCircleValue v) (frozenCircleValue u)) :
    WeakScalarFlux (constCircle a) (shiftedGroundPotential V e) 0 where
  value := frozenCircleValue u
  flux := (a:ℂ) • frozenCircleMomentum u
  valueMomentum := frozenCircleMomentum u
  fluxMomentum := -axialCircleProfileMultiplier (shiftedGroundPotential V e) (frozenCircleValue u)
  value_momentum := frozenCircleMomentum_weak u
  flux_momentum := by
    have h := frozenCirclePencil_flux_residual_momentum (constCircle a) (shiftedGroundPotential V e) 0 u
    dsimp only at h
    simpa only [groundEigen_frozenPencil_eq_zero a e V u he, map_zero, zero_smul, sub_zero,
      zero_sub, frozenCircleKinetic, add_zero, circleMultiplier_const] using h
  flux_ae := by
    filter_upwards [Lp.coeFn_smul (a:ℂ) (frozenCircleMomentum u)] with t ht
    simpa only [Pi.smul_apply, smul_eq_mul, constCircle, ContinuousMap.const_apply, zero_mul, add_zero] using ht
  equation_ae := by
    filter_upwards [Lp.coeFn_neg (axialCircleProfileMultiplier (shiftedGroundPotential V e) (frozenCircleValue u)),
      axialCircleProfileMultiplier_ae (shiftedGroundPotential V e) (frozenCircleValue u)] with t h₀ h₁
    rw [h₀, Pi.neg_apply, h₁, zero_mul, add_zero, neg_add_cancel]

/-- The circle form minimizer lifts to a normalized classical period-one state. -/
theorem normalizedCircleGroundEnergy_has_classical_state {a : ℝ} (ha : 0 < a)
    (V : C(UnitAddCircle,ℝ)) :
    let e := normalizedCircleGroundEnergy a V
    ∃ U P : C(UnitAddCircle,ℂ), ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U‖ = 1 ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s:UnitAddCircle))
        (Complex.I*(P (t:UnitAddCircle)/(a:ℂ))) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => P (s:UnitAddCircle))
        (-Complex.I*((V (t:UnitAddCircle)-e:ℝ):ℂ)*U (t:UnitAddCircle)) t) := by
  dsimp only
  obtain ⟨u,hu,_,he⟩ := normalizedCircleGroundEnergy_attained ha V
  let e := normalizedCircleGroundEnergy a V
  let w := groundEigen_toWeakScalarFlux a e V u he
  obtain ⟨U,P,hU,_,hUd,hPd⟩ := w.exists_continuous_system (fun _ => ha)
  refine ⟨U,P,by rw [hU]; exact hu, ?_, ?_⟩
  · intro t
    simpa only [constCircle, ContinuousMap.const_apply, zero_mul, sub_zero] using hUd t
  · intro t
    have ht := hPd t
    simp only [zero_mul, neg_zero, zero_sub] at ht
    convert ht using 1
    simp only [shiftedGroundPotential, constCircle, ContinuousMap.add_apply,
      ContinuousMap.const_apply, sub_eq_add_neg]
    ring

private theorem groundEigen_nonconstant_has_momentum {a e : ℝ} (ha : 0 < a)
    (V : C(UnitAddCircle,ℝ)) (hV : ∃ x y, V x ≠ V y) (u : frozenCircleGraph)
    (hu : ‖frozenCircleValue u‖ = 1)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) = (e:ℂ) *
      inner ℂ (frozenCircleValue v) (frozenCircleValue u)) : frozenCircleMomentum u ≠ 0 := by
  intro hm
  let w := groundEigen_toWeakScalarFlux a e V u he
  obtain ⟨U,P,hU,hP,hUd,hPd⟩ := w.exists_continuous_system (fun _ => ha)
  have hP₀ : P = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    rw [hP, map_zero]
    change (a:ℂ) • frozenCircleMomentum u = 0
    rw [hm, smul_zero]
  have hUder (t : ℝ) : HasDerivAt (fun s : ℝ => U (s:UnitAddCircle)) 0 t := by
    simpa [hP₀] using hUd t
  have hUc (x : UnitAddCircle) : U x = U 0 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    have hdiff : Differentiable ℝ (fun s : ℝ => U (s:UnitAddCircle)) := fun t => (hUder t).differentiableAt
    simpa using is_const_of_deriv_eq_zero hdiff (fun t => (hUder t).deriv) t 0
  have hUne : U 0 ≠ 0 := by
    intro hz
    have hU₀ : U = 0 := ContinuousMap.ext fun x => (hUc x).trans hz
    rw [hU₀, map_zero] at hU
    change (0 : AxialCircleL2) = frozenCircleValue u at hU
    rw [← hU, norm_zero] at hu
    exact zero_ne_one hu
  have hVc (x : UnitAddCircle) : V x = e := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    have ht := hPd t
    simp only [hP₀, ContinuousMap.zero_apply, zero_mul, neg_zero, zero_sub] at ht
    have hz := ht.unique (hasDerivAt_const t (0:ℂ))
    have h₁ := (mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
    have h₂ := (mul_eq_zero.mp (neg_eq_zero.mp h₁)).resolve_right ((hUc _).trans_ne hUne)
    have h₃ := Complex.ofReal_eq_zero.mp h₂
    change V (t:UnitAddCircle) + -e = 0 at h₃
    linarith
  obtain ⟨x,y,hxy⟩ := hV
  exact hxy ((hVc x).trans (hVc y).symm)

private theorem groundEnergy_eq_form (a : ℝ) (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph)
    {e : ℝ} (hu : ‖frozenCircleValue u‖ = 1)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) = (e:ℂ) *
      inner ℂ (frozenCircleValue v) (frozenCircleValue u)) :
    e = a * ‖frozenCircleMomentum u‖^2 +
      (inner ℂ (frozenCircleValue u) (axialCircleProfileMultiplier V (frozenCircleValue u))).re := by
  have h := congrArg Complex.re (he u)
  rw [circleGroundPencil_pairing, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at h
  have hU : (inner ℂ (frozenCircleValue u) (frozenCircleValue u)).re = 1 := by
    have h' : (inner ℂ (frozenCircleValue u) (frozenCircleValue u)).re = ‖frozenCircleValue u‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [h', hu, one_pow]
  have hD : (inner ℂ (frozenCircleMomentum u) (frozenCircleMomentum u)).re = ‖frozenCircleMomentum u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hU, hD, mul_one] at h
  exact h.symm

theorem normalizedCircleGroundEnergy_strictMono
    (V : C(UnitAddCircle,ℝ)) (hV : ∃ x y, V x ≠ V y) :
    StrictMonoOn (fun a => normalizedCircleGroundEnergy a V) (Ioi (0:ℝ)) := by
  intro a ha b hb hab
  obtain ⟨u,hu,_,he⟩ := normalizedCircleGroundEnergy_attained hb V
  obtain ⟨_,_,hle,_⟩ := normalizedCircleGroundEnergy_attained ha V
  have hK : 0 < ‖frozenCircleMomentum u‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (groundEigen_nonconstant_has_momentum hb V hV u hu he))
  have h := hle u
  rw [hu, one_pow, mul_one, circleGroundPencil_pairing, Complex.add_re, Complex.re_ofReal_mul] at h
  have hD : (inner ℂ (frozenCircleMomentum u) (frozenCircleMomentum u)).re = ‖frozenCircleMomentum u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hD] at h
  change normalizedCircleGroundEnergy a V < normalizedCircleGroundEnergy b V
  rw [groundEnergy_eq_form b V u hu he]
  linarith only [h, mul_lt_mul_of_pos_right hab hK]

theorem normalizedCircleGroundEnergy_derivative_positive
    (V : C(UnitAddCircle,ℝ)) (hV : ∃ x y, V x ≠ V y) {a speed : ℝ} (ha : 0 < a)
    (hDeriv : HasDerivAt (fun a => normalizedCircleGroundEnergy a V) speed a) :
    ∃ u : frozenCircleGraph, ‖frozenCircleValue u‖ = 1 ∧
      (∀ v, inner ℂ v (circleGroundPencil a V u) = (normalizedCircleGroundEnergy a V:ℂ) *
        inner ℂ (frozenCircleValue v) (frozenCircleValue u)) ∧
      speed = ‖frozenCircleMomentum u‖^2 ∧ 0 < speed := by
  obtain ⟨u,hu,_,he⟩ := normalizedCircleGroundEnergy_attained ha V
  have hline : ∀ᶠ b in 𝓝 a, normalizedCircleGroundEnergy b V ≤
      b * ‖frozenCircleMomentum u‖^2 +
        (inner ℂ (frozenCircleValue u) (axialCircleProfileMultiplier V (frozenCircleValue u))).re := by
    filter_upwards [Ioi_mem_nhds ha] with b hb
    obtain ⟨_,_,h,_⟩ := normalizedCircleGroundEnergy_attained hb V
    have hh := h u
    rw [hu, one_pow, mul_one, circleGroundPencil_pairing, Complex.add_re, Complex.re_ofReal_mul] at hh
    have hD : (inner ℂ (frozenCircleMomentum u) (frozenCircleMomentum u)).re = ‖frozenCircleMomentum u‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rwa [hD] at hh
  have hs := stiffness_derivative_of_active_rayleigh_line hDeriv (groundEnergy_eq_form a V u hu he) hline
  exact ⟨u,hu,he,hs,hs ▸ sq_pos_of_pos
    (norm_pos_iff.mpr (groundEigen_nonconstant_has_momentum ha V hV u hu he))⟩

theorem normalizedCircleGroundEnergy_ae_derivative_positive
    (V : C(UnitAddCircle,ℝ)) (hV : ∃ x y, V x ≠ V y) :
    ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))),
      0 < deriv (fun a => normalizedCircleGroundEnergy a V) a := by
  have hm := (normalizedCircleGroundEnergy_strictMono V hV).monotoneOn
  filter_upwards [hm.ae_differentiableWithinAt measurableSet_Ioi,
    ae_restrict_mem measurableSet_Ioi] with a ha hpos
  have hd := ha.differentiableAt (isOpen_Ioi.mem_nhds hpos)
  obtain ⟨_, _, _, _, hp⟩ := normalizedCircleGroundEnergy_derivative_positive V hV hpos hd.hasDerivAt
  exact hp


end PeriodicAcoustic.Remark066
