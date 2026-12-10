import PeriodicAcoustic.Class42WoundRatePairing
import PeriodicAcoustic.Class43FastAxialBounds

/-! The exact slow-fast chain rule carries a smooth periodic primitive
of the fast divergence to the physical quantitative pairing estimate. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class42

open Class43

attribute [local instance] circleHaarMeasureSpace

private abbrev WoundRealCell := (Fin 2 ⊕ Fin 3) → ℝ

/-- A coordinate derivative with every other slow or fast variable fixed. -/
def woundProfilePartial (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (x : TransverseFastCell) : ℝ :=
  deriv (fun t : ℝ => F (x + Pi.single i (t : UnitAddCircle))) 0

private theorem transverseFastProjection_translate (y : WoundRealCell) (i : Fin 2 ⊕ Fin 3) (t : ℝ) :
    transverseFastProjection (y + t • Pi.single i (1 : ℝ)) =
      transverseFastProjection y + Pi.single i (t : UnitAddCircle) := by
  funext a
  change (↑(y a + t * (Pi.single i 1 : WoundRealCell) a) : UnitAddCircle) =
    (y a : UnitAddCircle) + _
  rw [AddCircle.coe_add]
  by_cases h : a = i
  · subst a
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem woundProfilePartial_lift (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection)) (y : WoundRealCell) :
    woundProfilePartial i F (transverseFastProjection y) =
      fderiv ℝ (F ∘ transverseFastProjection) y (Pi.single i 1) := by
  let e : WoundRealCell := Pi.single i 1
  have hline : HasDerivAt (fun t : ℝ => y+t • e) e 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h := (hF.differentiable (by simp) (y + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hline
  simpa only [e,woundProfilePartial,Function.comp_def,zero_smul,add_zero,
    transverseFastProjection_translate] using h.deriv

theorem woundProfilePartial_smooth (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection)) :
    ContDiff ℝ ∞ (woundProfilePartial i F ∘ transverseFastProjection) := by
  rw [show woundProfilePartial i F ∘ transverseFastProjection =
    (fun y => fderiv ℝ (F ∘ transverseFastProjection) y (Pi.single i 1)) from
    funext (woundProfilePartial_lift i F hF)]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private def windingRealLift (N : ℕ) (y : Phase) : WoundRealCell :=
  Sum.elim (fun j => (N : ℝ) * y j.succ) y

private theorem windingRealLift_projection (N : ℕ) (y : Phase) :
    transverseFastPoint (torusProjection y) (N • transversePoint (torusProjection y)) =
      transverseFastProjection (windingRealLift N y) := by
  funext i
  cases i with
  | inl j =>
    change N • (y j.succ : UnitAddCircle) = (((N : ℝ) * y j.succ : ℝ) : UnitAddCircle)
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
  | inr j => rfl

private theorem windingRealLift_line (N : ℕ) (y : Phase) (j : Fin 2) (t : ℝ) :
    windingRealLift N (y+t • coordinateUnit j.succ) =
      windingRealLift N y+t •
        (Pi.single (Sum.inr j.succ) (1 : ℝ) + (N : ℝ) • Pi.single (Sum.inl j) (1 : ℝ)) := by
  classical
  funext i
  cases i with
  | inl q =>
    by_cases h : q = j
    · subst q
      simp [windingRealLift,coordinateUnit]
      ring
    · simp [windingRealLift,coordinateUnit,h,Pi.single_eq_of_ne]
  | inr q => by_cases h : q = j.succ <;> simp [windingRealLift,coordinateUnit,h,Pi.single_eq_of_ne]

/-- The physical transverse derivative has one ordinary slow part and
one fast part multiplied by the winding degree. -/
theorem woundProfile_realCoordinateDeriv (j : Fin 2) (N : ℕ) (F : TransverseFastCell → ℝ)
    (hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection)) (x : Cell) :
    realCoordinateDeriv j.succ (fun z => F (transverseFastPoint z (N • transversePoint z))) x =
      woundProfilePartial (Sum.inr j.succ) F (transverseFastPoint x (N • transversePoint x)) +
        N * woundProfilePartial (Sum.inl j) F (transverseFastPoint x (N • transversePoint x)) := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  let e : WoundRealCell := Pi.single (Sum.inr j.succ) 1 + (N : ℝ) • Pi.single (Sum.inl j) 1
  have he : HasDerivAt (fun t : ℝ => windingRealLift N y+t • e) e 0 := by
    simpa only [id_eq,one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (windingRealLift N y)
  have h := (hF.differentiable (by simp) (windingRealLift N y+(0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 he
  have hd : deriv (fun t : ℝ => F (transverseFastProjection (windingRealLift N y+t • e))) 0 =
      fderiv ℝ (F ∘ transverseFastProjection) (windingRealLift N y) e := by
    simpa only [Function.comp_def,zero_smul,add_zero] using h.deriv
  simp only [realCoordinateDeriv]
  simp_rw [← torusProjection_translate y j.succ,windingRealLift_projection,windingRealLift_line]
  change deriv (fun t : ℝ => F (transverseFastProjection (windingRealLift N y+t • e))) 0 = _
  rw [hd,woundProfilePartial_lift _ F hF,woundProfilePartial_lift _ F hF]
  simp only [e,map_add,map_smul,smul_eq_mul]

private theorem norm_bound_of_smooth_profile (F : TransverseFastCell → ℝ)
    (hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection)) :
    ∃ C ≥ 0, ∀ z, |F z| ≤ C := by
  have hc := transverseFastProjection_quotient.continuous_iff.mpr hF.continuous
  obtain ⟨C,hC,hB⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
  exact ⟨C,hC.le,fun z => by simpa only [Real.norm_eq_abs] using hB _ (mem_range_self z)⟩

/-- A fixed jointly smooth periodic fast divergence primitive gives an
energy- and phase-uniform inverse-degree rate on form-domain pairings. -/
theorem exists_woundPairing_rate_of_fastPrimitive
    (β : TransverseFastCell → ℝ) (P : Fin 2 → TransverseFastCell → ℝ)
    (hP : ∀ j, ContDiff ℝ ∞ (P j ∘ transverseFastProjection))
    (hFastDiv : ∀ x, β x = ∑ j, woundProfilePartial (Sum.inl j) (P j) x)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, BoundedPotential (d N))
    (hWound : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x))) :
    ∃ C ≥ 0, ∀ (N : ℕ), 0 < N → ∀ (k : Phase) (v u : FormVector k) (V U : ℝ),
      ‖v.val‖ ≤ V → (∀ i, ‖v.grad i‖ ≤ V) →
      ‖u.val‖ ≤ U → (∀ i, ‖u.grad i‖ ≤ U) →
      ‖inner ℂ v.val (potentialOperator (d N) (hd N) u.val)‖ ≤ C/(N : ℝ)*V*U := by
  choose M hM hM' using fun j => norm_bound_of_smooth_profile (P j) (hP j)
  let D (j : Fin 2) := woundProfilePartial (Sum.inr j.succ) (P j)
  have hD (j : Fin 2) : ContDiff ℝ ∞ (D j ∘ transverseFastProjection) :=
    woundProfilePartial_smooth _ _ (hP j)
  choose K hK hK' using fun j => norm_bound_of_smooth_profile (D j) (hD j)
  let m := ∑ j, M j
  let r := ∑ j, K j
  have hm₀ : 0 ≤ m := Finset.sum_nonneg fun i _ => hM i
  have hr₀ : 0 ≤ r := Finset.sum_nonneg fun i _ => hK i
  refine ⟨4*m+r,add_nonneg (mul_nonneg (by norm_num) hm₀) hr₀,?_⟩
  intro N hN k v u V U hv hvg hu hug
  let A (j : Fin 2) (x : Cell) := P j (transverseFastPoint x (N • transversePoint x))
  let S (x : Cell) := ∑ j, D j (transverseFastPoint x (N • transversePoint x))
  have hA (j : Fin 2) : SmoothPeriodicScalar (fun x => (A j x : ℂ)) :=
    transverseFastWinding_smooth (hP j) N
  have hDA (j : Fin 2) : BoundedPotential (realCoordinateDeriv j.succ (A j)) := by
    apply continuous_boundedPotential
    have h := ((hA j).coordinateDerivative j.succ).continuous
    rw [coordinateDeriv_ofReal _ (hA j)] at h
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp h
  have hS : BoundedPotential S := by
    apply continuous_boundedPotential
    apply continuous_finsetSum Finset.univ
    intro j _
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp
      (transverseFastWinding_smooth (hD j) N).continuous
  have hDiv (x : Cell) :
      (N : ℝ)*d N x = (∑ j, realCoordinateDeriv (Fin.succ j) (A j) x) - S x := by
    rw [hWound,hFastDiv,Finset.mul_sum]
    simp_rw [A,woundProfile_realCoordinateDeriv _ _ _ (hP _)]
    simp only [Finset.sum_add_distrib,S,D]
    ring
  have hm : ∀ j x, |A j x| ≤ m := fun j x =>
    (hM' j _).trans (Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ j))
  have hr : ∀ x, |S x| ≤ r := fun x => by
    rw [← Real.norm_eq_abs]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      simpa only [Real.norm_eq_abs] using hK' j (transverseFastPoint x (N • transversePoint x)))
  exact woundPairing_le_of_transverseDivergence (by exact_mod_cast hN) (d N) S (hd N) hS
    A hA hDA hDiv hm hr v u V U hv hvg hu hug

end PeriodicAcoustic.Class42
