import PeriodicAcoustic.AnalyticSchur
import PeriodicAcoustic.ExteriorInverse
import PeriodicAcoustic.FormGraphShift
import PeriodicAcoustic.FormGraphSplit
import PeriodicAcoustic.FormPencil

/-! Analytic continuation for the actual weak Bloch fibre. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem formGraph_zero_of_value_zero (k : Phase) (u : formGraph k)
    (hu : formGraphValue k u = 0) : u = 0 := by
  have hval : u.1 none = 0 := hu
  apply Subtype.ext
  apply PiLp.ext
  intro j
  cases j with
  | none => exact hval
  | some i =>
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    change mFourierBasis.repr (u.1 (some i)) n = mFourierBasis.repr 0 n
    rw [mFourierBasis_repr, (mem_formGraph k u.1).mp u.2 i n, hval, ← mFourierBasis_repr]
    simp

theorem inner_formPencil_physical (A : Field) (hA : BoundedField A) (E : ℝ)
    (k : Phase) (v u : formGraph 0) :
    inner ℂ v (formPencil A hA E k u) =
      weakForm A (formGraphEquiv k (formGraphShift 0 k v)) (formGraphEquiv k (formGraphShift 0 k u)) -
        (E : ℂ) * inner ℂ (formGraphValue 0 v) (formGraphValue 0 u) := by
  rw [inner_formPencil, weakForm_eq_fieldEntryCLM A hA]
  change _ = (∑ i, ∑ j, inner ℂ (formGraphGrad k i (formGraphShift 0 k v))
    (fieldEntryCLM A hA i j (formGraphGrad k j (formGraphShift 0 k u)))) - _
  simp [shiftedFormGrad, formGraphGrad_shift]

theorem kernel_under_chart {H W V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Zero V] (J : H ≃ W) (P : H → H) (v₀ : W → V)
    (b d : W → W → ℂ) (hv : ∀ u, v₀ (J u) = 0 ↔ u = 0)
    (hb : ∀ v u, inner ℂ v (P u) = b (J v) (J u) - d (J v) (J u)) :
    (∃ u, v₀ u ≠ 0 ∧ ∀ v, b v u = d v u) ↔ ∃ u : H, u ≠ 0 ∧ P u = 0 := by
  constructor
  · rintro ⟨u, hu, hw⟩
    refine ⟨J.symm u, ?_, ?_⟩
    · intro hz
      exact hu (by simpa only [J.apply_symm_apply] using (hv _).mpr hz)
    · apply ext_inner_left ℂ
      intro z
      rw [hb, J.apply_symm_apply, hw, sub_self, inner_zero_right]
  · rintro ⟨u, hu, hker⟩
    refine ⟨J u, fun hz => hu ((hv u).mp hz), ?_⟩
    intro v
    obtain ⟨z, rfl⟩ := J.surjective v
    have h := hb z u
    rw [hker, inner_zero_right] at h
    exact sub_eq_zero.mp h.symm

def fibreChart (k : Phase) : formGraph 0 ≃ FormVector k :=
  (formGraphShift 0 k).toEquiv.trans (formGraphEquiv k)

theorem chart_apply (k : Phase) (u : formGraph 0) :
    fibreChart k u = formGraphEquiv k (formGraphShift 0 k u) := rfl

private theorem graph_equiv_value (k : Phase) (u : formGraph k) :
    (formGraphEquiv k u).val = formGraphValue k u := rfl

theorem chart_value (k : Phase) (u : formGraph 0) :
    (fibreChart k u).val = formGraphValue 0 u := by
  rw [chart_apply, graph_equiv_value, formGraphValue_shift]

theorem present_iff_formPencil_kernel (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase) :
    Present A k E ↔ ∃ u : formGraph 0, u ≠ 0 ∧ formPencil A hA E k u = 0 := by
  apply kernel_under_chart (fibreChart k) (formPencil A hA E k) FormVector.val
    (weakForm A) (fun v u => (E : ℂ) * inner ℂ v.val u.val)
  · intro u
    rw [chart_value]
    exact ⟨formGraph_zero_of_value_zero 0 u, fun h => h ▸ (formGraphValue 0).map_zero⟩
  · intro v u
    rw [chart_value, chart_value, chart_apply, chart_apply]
    exact inner_formPencil_physical A hA E k v u

theorem exists_exterior_floor (k : Phase) (w : ℝ) (hw : 0 ≤ w) :
    ∃ K : ℕ, ∀ n ∉ modeCube K, w ≤ modeWeight k n := by
  let b := ∑ j : Fin 3, |k j|
  obtain ⟨K, hK⟩ := exists_nat_gt (b + Real.sqrt w)
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, n j ∉ Finset.Icc (-(K : ℤ)) ↑K := by
    simpa only [modeCube, Fintype.mem_piFinset, not_forall] using hn
  have hnj : (K : ℤ) ≤ |n j| := by
    have h : ¬ |n j| ≤ (K : ℤ) := by simpa only [Finset.mem_Icc, abs_le] using hj
    exact (lt_of_not_ge h).le
  have hnR : (K : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast hnj
  have hkj : |k j| ≤ b := Finset.single_le_sum (fun i _ => abs_nonneg (k i)) (Finset.mem_univ j)
  have ht := abs_sub (momentum k n j) (k j)
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  simp only [momentum, add_sub_cancel_right, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)] at ht
  have haux := mul_le_mul_of_nonneg_right hp (abs_nonneg (n j : ℝ))
  have hroot : Real.sqrt w ≤ |momentum k n j| := by
    change |2 * Real.pi * (n j : ℝ) + k j| + |k j| ≥ _ at ht
    unfold momentum
    linarith
  calc
    w = (Real.sqrt w)^2 := (Real.sq_sqrt hw).symm
    _ ≤ |momentum k n j|^2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mpr hroot
    _ = momentum k n j ^ 2 := sq_abs _
    _ ≤ modeWeight k n :=
      Finset.single_le_sum (fun i _ => sq_nonneg (momentum k n i)) (Finset.mem_univ j)

private def adjointEquiv {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (J : H ≃L[ℂ] G) : G ≃L[ℂ] H := by
  let C := J.toContinuousLinearMap
  let B := J.symm.toContinuousLinearMap
  have hCB : C.comp B = ContinuousLinearMap.id ℂ G :=
    ContinuousLinearMap.ext (fun v => J.apply_symm_apply v)
  have hBC : B.comp C = ContinuousLinearMap.id ℂ H :=
    ContinuousLinearMap.ext (fun v => J.symm_apply_apply v)
  have h₁ : B.adjoint.comp C.adjoint = ContinuousLinearMap.id ℂ G := by
    rw [← ContinuousLinearMap.adjoint_comp, hCB, ContinuousLinearMap.adjoint_id]
  have h₂ : C.adjoint.comp B.adjoint = ContinuousLinearMap.id ℂ H := by
    rw [← ContinuousLinearMap.adjoint_comp, hBC, ContinuousLinearMap.adjoint_id]
  exact ContinuousLinearEquiv.equivOfInverse' C.adjoint B.adjoint h₂ h₁

private theorem isUnit_of_inner_equiv {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (D : H →L[ℂ] H) (J : H ≃L[ℂ] G) (T : G ≃L[ℂ] G)
    (h : ∀ v u, inner ℂ v (D u) = inner ℂ (J v) (T (J u))) : IsUnit D := by
  let Q := (J.trans T).trans (adjointEquiv J)
  refine ⟨Q.toUnit, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change inner ℂ v (J.toContinuousLinearMap.adjoint (T (J u))) = inner ℂ v (D u)
  exact (J.toContinuousLinearMap.adjoint_inner_right _ _).trans (h v u).symm

private theorem analytic_sandwich {H X Y : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : H →L[ℂ] X) (R : Y →L[ℂ] H) {P : Phase → (H →L[ℂ] H)} {y : Phase}
    (hp : AnalyticAt ℝ P y) : AnalyticAt ℝ (fun z => L.comp ((P z).comp R)) y :=
  Schur.analyticAt_comp analyticAt_const (Schur.analyticAt_comp hp analyticAt_const)

set_option maxHeartbeats 1600000 in
theorem local_det_of_unit_high (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase)
    (S : Finset Index) (hD : IsUnit ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
      ((formPencil A hA E k).comp (exteriorGraph 0 S).subtypeL))) :
    ∃ U : Set Phase, k ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : Phase → ℂ, AnalyticOnNhd ℝ f U ∧ ∀ y ∈ U, (Present A y E ↔ f y = 0) := by
  let nh : NormedSpace ℂ (formGraph 0) := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let nl : NormedSpace ℂ (lowGraph 0 S) := (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace
  let ne : NormedSpace ℂ (exteriorGraph 0 S) :=
    (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let P := formPencil A hA E
  let lo := (lowGraph 0 S).orthogonalProjectionOnto
  let hi := (exteriorGraph 0 S).orthogonalProjectionOnto
  let il := (lowGraph 0 S).subtypeL
  let ih := (exteriorGraph 0 S).subtypeL
  let Al (y : Phase) := lo.comp ((P y).comp il)
  let Bl (y : Phase) := lo.comp ((P y).comp ih)
  let Cl (y : Phase) := hi.comp ((P y).comp il)
  let Dl (y : Phase) := hi.comp ((P y).comp ih)
  have hP := analyticAt_formPencil A hA E
  obtain ⟨U, hk, hOpen, hconn, f, hf, htest⟩ :=
    @Schur.exists_local_det Phase (lowGraph 0 S) (exteriorGraph 0 S) _ _ _ nl _ ne _ _
      Al Bl Cl Dl
      (fun y => @analytic_sandwich _ _ _ _ nh _ nl _ nl lo il _ y (hP y))
      (fun y => @analytic_sandwich _ _ _ _ nh _ nl _ ne lo ih _ y (hP y))
      (fun y => @analytic_sandwich _ _ _ _ nh _ ne _ nl hi il _ y (hP y))
      (fun y => @analytic_sandwich _ _ _ _ nh _ ne _ ne hi ih _ y (hP y)) k hD
  refine ⟨U, hk, hOpen, hconn, f, hf, fun y hy => ?_⟩
  rw [← htest y hy, present_iff_formPencil_kernel A hA]
  let L := formGraphSplit 0 S
  have hL (v : lowGraph 0 S × exteriorGraph 0 S) :
      (L.symm (P y (L v))) = (Al y v.1 + Bl y v.2, Cl y v.1 + Dl y v.2) := by
    apply Prod.ext <;>
      simp only [L, Al, Bl, Cl, Dl, il, ih, lo, hi, formGraphSplit_symm_fst,
        formGraphSplit_symm_snd, formGraphSplit_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, map_add, Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨u, hu, huv⟩
    refine ⟨L.symm u, fun hz => hu (L.symm.map_eq_zero_iff.mp hz), ?_⟩
    rw [← hL, L.apply_symm_apply, huv, map_zero]
  · rintro ⟨v, hv, hvu⟩
    refine ⟨L v, fun hz => hv (L.map_eq_zero_iff.mp hz), ?_⟩
    apply L.symm.injective
    rw [hL, hvu, map_zero]

/-- Physical open persistence follows as soon as the fixed-domain exterior
compression is known invertible at one finite cutoff for each centre. -/
theorem flat_iff_open_persistence_of_invertible_compression
    (A : Field) (hA : BoundedField A) (E : ℝ)
    (hinv : ∀ k : Phase, ∃ S : Finset Index,
      IsUnit ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
        ((formPencil A hA E k).comp (exteriorGraph 0 S).subtypeL))) :
    Flat A E ↔ ∃ U : Set Phase, IsOpen U ∧ U.Nonempty ∧ ∀ k ∈ U, Present A k E := by
  apply flat_iff_open_persistence_of_local_analytic_tests
  intro k
  obtain ⟨S, hS⟩ := hinv k
  exact local_det_of_unit_high A hA E k S hS

end PeriodicAcoustic
