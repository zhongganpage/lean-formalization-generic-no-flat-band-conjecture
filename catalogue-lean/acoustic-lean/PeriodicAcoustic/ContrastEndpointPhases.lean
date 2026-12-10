import PeriodicAcoustic.ContrastJoinMomentum
import PeriodicAcoustic.FreeShellMaterialSaturation
import Mathlib.Logic.Equiv.Fintype

/-! The corner comparison and endpoint material saturation at any choice
of shifted axes of the prescribed cardinality. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

@[simp] theorem prefixHalfShiftAxes_card (m : Fin 4) : (prefixHalfShiftAxes m).card = m.val := by
  rw [prefixHalfShiftAxes,Fin.card_filter_val_lt,Nat.min_eq_right (by omega)]

/-- Relabeling a subset of axes of the standard cardinality preserves the
free momentum weights. -/
theorem halfShiftAxes_exists_relabel (axes : Finset (Fin 3)) (m : Fin 4) (hm : axes.card = m.val) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ n : Index,
      modeWeight (halfShiftAxesPhase axes) n = modeWeight (halfPeriodPhase m) (n ∘ σ) := by
  let e : (prefixHalfShiftAxes m) ≃ axes :=
    Finset.equivOfCardEq ((prefixHalfShiftAxes_card m).trans hm.symm)
  let σ : Equiv.Perm (Fin 3) := e.extendSubtype
  have hmem (j : Fin 3) : σ j ∈ axes ↔ j ∈ prefixHalfShiftAxes m := by
    refine ⟨?_,e.extendSubtype_mem j⟩
    intro hj
    by_contra hne
    exact e.extendSubtype_not_mem j hne hj
  refine ⟨σ,fun n => ?_⟩
  rw [← halfShiftAxesPhase_eq_halfPeriodPhase m]
  unfold modeWeight
  symm
  apply Fintype.sum_equiv σ
  intro j
  simp only [momentum, halfShiftAxesPhase, Function.comp_apply, hmem j]

/-- The standard corner free gap persists when the same number of axes
is shifted in any order. -/
theorem halfShiftAxes_cornerShellPair_has_free_gap (axes : Finset (Fin 3)) (r : Fin 3)
    (m : Fin 4) (hm : axes.card = m.val) (n : Index)
    (hn : Real.pi^2 * ((cornerShellPair r m).1 : ℝ) < modeWeight (halfShiftAxesPhase axes) n) :
    Real.pi^2 * ((cornerShellPair r m).2 : ℝ) ≤ modeWeight (halfShiftAxesPhase axes) n := by
  obtain ⟨σ,hσ⟩ := halfShiftAxes_exists_relabel axes m hm
  rw [hσ] at hn ⊢
  exact cornerShellPair_has_free_gap r m (n ∘ σ) hn

private theorem halfShiftAxes_outside_modeCube_three (axes : Finset (Fin 3)) (n : Index)
    (hn : n ∉ modeCube 3) : Real.pi^2 * 49 ≤ modeWeight (halfShiftAxesPhase axes) n := by
  have hk (j : Fin 3) : |halfShiftAxesPhase axes j| ≤ Real.pi := by
    unfold halfShiftAxesPhase
    split
    · exact (abs_of_nonneg Real.pi_nonneg).le
    · exact abs_zero.le.trans Real.pi_nonneg
  have h := outside_modeCube_floor 3 (halfShiftAxesPhase axes) hk n hn
  calc
    _ = (2*Real.pi*((3 : ℕ) + (1/2 : ℝ)))^2 := by norm_num; ring
    _ ≤ _ := h

/-- The finite exact free shell of level `s` in the radius-three cube. -/
def exactHalfShiftShell (axes : Finset (Fin 3)) (s : ℤ) : Finset Index :=
  (modeCube 3).filter fun n => halfShiftAxesFreeLevel axes n = s

theorem mem_exactHalfShiftShell_iff (axes : Finset (Fin 3)) (s : ℤ) (hs : s < 49) (n : Index) :
    n ∈ exactHalfShiftShell axes s ↔ halfShiftAxesFreeLevel axes n = s := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun he => Finset.mem_filter.mpr ⟨?_,he⟩⟩
  by_contra hn
  have hout := halfShiftAxes_outside_modeCube_three axes n hn
  rw [halfShiftAxes_modeWeight,he] at hout
  have hs' : (s : ℝ) < 49 := by exact_mod_cast hs
  exact (not_lt_of_ge hout) (mul_lt_mul_of_pos_left hs' (by positivity))

theorem exactHalfShiftShell_weight_const (axes : Finset (Fin 3)) (s : ℤ) (n : Index)
    (h : n ∈ exactHalfShiftShell axes s) :
    modeWeight (halfShiftAxesPhase axes) n = Real.pi^2*(s : ℝ) :=
  (halfShiftAxes_modeWeight_eq_iff_freeLevel axes n s).mpr (Finset.mem_filter.mp h).2

/-- The retained indices through the lower level of the free comparison. -/
def halfShiftAxesCornerRetained (axes : Finset (Fin 3)) (r : Fin 3) (m : Fin 4) : Finset Index :=
  (modeCube 3).filter fun n => halfShiftAxesFreeLevel axes n ≤ (cornerShellPair r m).1

private theorem cornerShellPair_levels_lt_49 :
    ∀ (r : Fin 3) (m : Fin 4), (cornerShellPair r m).1 < 49 ∧ (cornerShellPair r m).2 < 49 := by
  decide +kernel

theorem halfShiftAxesCornerRetained_mem_iff (axes : Finset (Fin 3)) (r : Fin 3) (m : Fin 4) (n : Index) :
    n ∈ halfShiftAxesCornerRetained axes r m ↔
      modeWeight (halfShiftAxesPhase axes) n ≤ Real.pi^2 * ((cornerShellPair r m).1 : ℝ) := by
  rw [halfShiftAxes_modeWeight]
  have hpi : 0 < Real.pi^2 := by positivity
  constructor
  · intro h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_filter.mp h).2) hpi.le
  · intro h
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · by_contra hcube
      have hlow := halfShiftAxes_outside_modeCube_three axes n hcube
      have hbound : ((cornerShellPair r m).1 : ℝ) < 49 := by
        exact_mod_cast (cornerShellPair_levels_lt_49 r m).1
      rw [halfShiftAxes_modeWeight] at hlow
      exact (not_lt_of_ge (hlow.trans h)) (mul_lt_mul_of_pos_left hbound hpi)
    · exact_mod_cast le_of_mul_le_mul_left h hpi

theorem halfShiftAxesCornerRetained_exterior_floor (axes : Finset (Fin 3)) (r : Fin 3) (m : Fin 4)
    (hm : axes.card = m.val) (n : Index) (hn : n ∉ halfShiftAxesCornerRetained axes r m) :
    Real.pi^2 * ((cornerShellPair r m).2 : ℝ) ≤ modeWeight (halfShiftAxesPhase axes) n := by
  have hlt := lt_of_not_ge (fun h => hn ((halfShiftAxesCornerRetained_mem_iff axes r m n).mpr h))
  exact halfShiftAxes_cornerShellPair_has_free_gap axes r m hm n hlt

variable (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
  {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic A a)
  (hupper : ∀ x (z : Phase), (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i ^ 2)

include hA hsym ha hb hell hupper

/-- The physical open comparison gap for an arbitrary set of shifted
axes. -/
theorem omitted_between_halfShiftAxes_cornerShellPair (axes : Finset (Fin 3)) (r : Fin 3)
    (m : Fin 4) (hm : axes.card = m.val) {E : ℝ}
    (hl : b * (Real.pi^2 * ((cornerShellPair r m).1 : ℝ)) < E)
    (hr : E < a * (Real.pi^2 * ((cornerShellPair r m).2 : ℝ))) :
    ¬ Present A (halfShiftAxesPhase axes) E :=
  omitted_between_free_shells A hA hsym ha.le hb.le hell hupper
    (halfShiftAxesPhase axes) (halfShiftAxesCornerRetained axes r m) _ _
    (fun n hn => (halfShiftAxesCornerRetained_mem_iff axes r m n).mp hn)
    (halfShiftAxesCornerRetained_exterior_floor axes r m hm) hl hr

/-- At the upper comparison of the retained modes, presence yields a
free shell wave saturating the upper material bound. -/
theorem halfShiftAxes_cornerShellPair_upper_material (axes : Finset (Fin 3)) (r : Fin 3)
    (m : Fin 4) (hm : axes.card = m.val)
    (hgap : b * (Real.pi^2 * ((cornerShellPair r m).1 : ℝ)) <
      a * (Real.pi^2 * ((cornerShellPair r m).2 : ℝ)))
    (hp : Present A (halfShiftAxesPhase axes) (b * (Real.pi^2 * ((cornerShellPair r m).1 : ℝ)))) :
    ∃ u : FormVector (halfShiftAxesPhase axes), u.val ≠ 0 ∧
      (∀ n ∉ exactHalfShiftShell axes (cornerShellPair r m).1, mFourierCoeff u.val n = 0) ∧
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ j, (A x i j : ℂ) * u.grad j x) = (b : ℂ) * u.grad i x := by
  have h := saturation_between_free_shells_material_eigenvector A hA hsym ha hb hell hupper
    (halfShiftAxesPhase axes) (halfShiftAxesCornerRetained axes r m) _ _
    (fun n hn => (halfShiftAxesCornerRetained_mem_iff axes r m n).mp hn)
    (halfShiftAxesCornerRetained_exterior_floor axes r m hm) le_rfl hgap.le hp
  obtain ⟨_,u,hu,hs,hgrad⟩ := h.1 hgap
  refine ⟨u,hu,fun n hn => ?_,hgrad⟩
  by_contra hn₀
  exact hn ((mem_exactHalfShiftShell_iff axes _ (cornerShellPair_levels_lt_49 r m).1 n).mpr
    ((halfShiftAxes_modeWeight_eq_iff_freeLevel axes n _).mp (hs n hn₀).2))

/-- At the lower comparison of the exterior modes, presence yields a
free shell wave saturating the lower material bound. -/
theorem halfShiftAxes_cornerShellPair_lower_material (axes : Finset (Fin 3)) (r : Fin 3)
    (m : Fin 4) (hm : axes.card = m.val)
    (hgap : b * (Real.pi^2 * ((cornerShellPair r m).1 : ℝ)) <
      a * (Real.pi^2 * ((cornerShellPair r m).2 : ℝ)))
    (hp : Present A (halfShiftAxesPhase axes) (a * (Real.pi^2 * ((cornerShellPair r m).2 : ℝ)))) :
    ∃ u : FormVector (halfShiftAxesPhase axes), u.val ≠ 0 ∧
      (∀ n ∉ exactHalfShiftShell axes (cornerShellPair r m).2, mFourierCoeff u.val n = 0) ∧
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ j, (A x i j : ℂ) * u.grad j x) = (a : ℂ) * u.grad i x := by
  have h := saturation_between_free_shells_material_eigenvector A hA hsym ha hb hell hupper
    (halfShiftAxesPhase axes) (halfShiftAxesCornerRetained axes r m) _ _
    (fun n hn => (halfShiftAxesCornerRetained_mem_iff axes r m n).mp hn)
    (halfShiftAxesCornerRetained_exterior_floor axes r m hm) hgap.le le_rfl hp
  obtain ⟨_,u,hu,hs,hgrad⟩ := h.2 hgap
  refine ⟨u,hu,fun n hn => ?_,hgrad⟩
  by_contra hn₀
  exact hn ((mem_exactHalfShiftShell_iff axes _ (cornerShellPair_levels_lt_49 r m).2 n).mpr
    ((halfShiftAxes_modeWeight_eq_iff_freeLevel axes n _).mp (hs n hn₀).2))

/-- To exclude a touching energy it suffices that nonzero waves on the
two exact shells cannot have pointwise orthogonal shifted gradients. -/
theorem not_flat_halfShift_cornerShellPair_join_of_gradient_product
    (oldAxes newAxes : Finset (Fin 3)) (rOld rNew : Fin 3) (mOld mNew : Fin 4)
    (hmOld : oldAxes.card = mOld.val) (hmNew : newAxes.card = mNew.val) (hab : a ≠ b)
    {E : ℝ}
    (hOldStrict : b * (Real.pi^2 * ((cornerShellPair rOld mOld).1 : ℝ)) < E)
    (hOld : E = a * (Real.pi^2 * ((cornerShellPair rOld mOld).2 : ℝ)))
    (hNew : E = b * (Real.pi^2 * ((cornerShellPair rNew mNew).1 : ℝ)))
    (hNewStrict : E < a * (Real.pi^2 * ((cornerShellPair rNew mNew).2 : ℝ)))
    (hprod : ∀ (u : FormVector (halfShiftAxesPhase oldAxes)) (v : FormVector (halfShiftAxesPhase newAxes)),
      u.val ≠ 0 → v.val ≠ 0 →
      (∀ n ∉ exactHalfShiftShell oldAxes (cornerShellPair rOld mOld).2, mFourierCoeff u.val n = 0) →
      (∀ n ∉ exactHalfShiftShell newAxes (cornerShellPair rNew mNew).1, mFourierCoeff v.val n = 0) →
      ¬ (∀ᵐ x ∂(volume : Measure Cell), ∑ j, u.grad j x * v.grad j x = 0)) :
    ¬ Flat A E := by
  intro hflat
  obtain ⟨u,hu,hsu,hgu⟩ := halfShiftAxes_cornerShellPair_lower_material A hA hsym ha hb hell hupper
    oldAxes rOld mOld hmOld (hOld ▸ hOldStrict)
    (hOld ▸ hflat (halfShiftAxesPhase oldAxes))
  obtain ⟨v,hv,hsv,hgv⟩ := halfShiftAxes_cornerShellPair_upper_material A hA hsym ha hb hell hupper
    newAxes rNew mNew hmNew (hNew ▸ hNewStrict)
    (hNew ▸ hflat (halfShiftAxesPhase newAxes))
  exact hprod u v hu hv hsu hsv (ae_material_gradients_bilinear_orthogonal hsym hab u v hgu hgv)

end PeriodicAcoustic
