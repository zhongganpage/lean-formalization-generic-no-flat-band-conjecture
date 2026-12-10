import PeriodicAcoustic.Class201ConcreteNegativeResolvent

/-! The exact weak equation identifies the physical negative resolvent
on every active label, including its action on all L² sources. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private class201ActiveIndex class201_activeSubspace_mem class201_activeProjection_orthogonal
  class201_activeBasis_mem cellL2_ext_coeff class201ActiveMatrix_symm
  from PeriodicAcoustic.Class201ActiveModeProjection
open private class201_passive_character from PeriodicAcoustic.Class201LiteralPassiveProfile

private def activeProjection (j : Class201ActiveLabel) : CellL2 →L[ℂ] CellL2 :=
  panelLabelL2 (passiveExcept 2) (class201ActiveIndex j)

private theorem class201_formGraphValue_denseRange (k : Phase) : DenseRange (formGraphValue k) := by
  change Dense (Set.range (formGraphValue k))
  let V := (formGraphValue k).toLinearMap.range
  have hsub : Submodule.span ℂ (Set.range (mFourierBasis : Index → CellL2)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact ⟨(formGraphEquiv k).symm (modeVector k n),rfl⟩
  have hc := Submodule.topologicalClosure_mono hsub
  rw [mFourierBasis.dense_span] at hc
  rw [dense_iff_closure_eq]
  change closure (V : Set CellL2) = univ
  rw [← Submodule.topologicalClosure_coe,eq_top_iff.mpr hc]
  rfl

private theorem class201_block_coefficient_weak (c a b β : ℝ)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (u : formGraph (class201ActivePhase a b)) (n : Index) :
    let k := class201ActivePhase a b
    let y := R.physical (formGraphValue k u)
    (passivePanelFree a b (n 0) (n 1) : ℂ)*mFourierCoeff y n +
      mFourierCoeff (class201LiteralPassivePotentialOperator c y) n +
      (β : ℂ)*mFourierCoeff y n = mFourierCoeff (formGraphValue k u) n := by
  let k := class201ActivePhase a b
  let w := (formGraphEquiv k).symm (modeVector k n)
  let z := formGraphEquiv k (R.graph u)
  have h := R.weak_equation w u
  change weakForm (constantTensor class201ActiveMatrix class201ActiveMatrix_symm).field (formGraphEquiv k w) z +
    inner ℂ (formGraphValue k w) (class201LiteralPassivePotentialOperator c (formGraphValue k (R.graph u))) +
    (β : ℂ)*inner ℂ (formGraphValue k w) (formGraphValue k (R.graph u)) =
      inner ℂ (formGraphValue k w) (formGraphValue k u) at h
  have hw : formGraphEquiv k w = modeVector k n := (formGraphEquiv k).apply_symm_apply _
  have hw' : formGraphValue k w = mFourierBasis n := rfl
  rw [hw,constantTensor_mode_test,class201ActiveTensor_modeEnergy,hw'] at h
  change (passivePanelFree a b (n 0) (n 1) : ℂ) * inner ℂ (mFourierBasis n) (formGraphValue k (R.graph u)) +
      inner ℂ (mFourierBasis n)
        (class201LiteralPassivePotentialOperator c (formGraphValue k (R.graph u))) +
      (β : ℂ)*inner ℂ (mFourierBasis n) (formGraphValue k (R.graph u)) =
    inner ℂ (mFourierBasis n) (formGraphValue k u) at h
  rw [R.value_graph u] at h
  simp_rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr] at h
  exact h

private theorem activeProjection_commute_passive (c : ℝ) (j : Class201ActiveLabel) (u : CellL2) :
    activeProjection j (class201LiteralPassivePotentialOperator c u) =
      class201LiteralPassivePotentialOperator c (activeProjection j u) :=
  class201_passivePotential_commutes_with_activeProjection c _ u

/-- Sectorwise negative resolvent equation on every physical L² source. -/
theorem class201_projected_resolvent_equation (c a b β : ℝ)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (j : Class201ActiveLabel) (f : CellL2) :
    let Q := activeProjection j
    let E := passivePanelFree a b j.1 j.2
    ((E+β : ℝ) : ℂ) • Q (R.physical f) +
      class201LiteralPassivePotentialOperator c (Q (R.physical f)) = Q f := by
  let k := class201ActivePhase a b
  let Q := activeProjection j
  let V := class201LiteralPassivePotentialOperator c
  let E := passivePanelFree a b j.1 j.2
  let L : CellL2 →L[ℂ] CellL2 := (((E+β : ℝ) : ℂ) • Q + V.comp Q).comp R.physical
  have hL (u : formGraph k) : L (formGraphValue k u) = Q (formGraphValue k u) := by
    let x := formGraphValue k u
    let y := R.physical x
    change ((E+β : ℝ) : ℂ) • Q y + V (Q y) = Q x
    rw [← activeProjection_commute_passive]
    apply cellL2_ext_coeff
    intro n
    rw [← coefficientCLM_apply, map_add, map_smul]
    simp only [coefficientCLM_apply,smul_eq_mul,Q,activeProjection,panelLabelL2_coeff]
    by_cases hn : PanelLabelMode (passiveExcept 2) (class201ActiveIndex j) n
    · simp only [hn,ite_true]
      have h₀ : n 0 = j.1 := hn 0 (mem_passiveExcept.mpr (by decide))
      have h₁ : n 1 = j.2 := hn 1 (mem_passiveExcept.mpr (by decide))
      have h := class201_block_coefficient_weak c a b β R u n
      rw [h₀,h₁] at h
      change (E : ℂ)*mFourierCoeff y n + mFourierCoeff (V y) n +
        (β : ℂ)*mFourierCoeff y n = mFourierCoeff x n at h
      rw [Complex.ofReal_add]
      linear_combination h
    · simp only [hn,ite_false,mul_zero,add_zero]
  have h := (class201_formGraphValue_denseRange k).equalizer L.continuous Q.continuous (funext hL)
  exact congr_fun h f

/-- The coefficient functions below depend only on the passive variable,
so every one of their multipliers preserves each active component. -/
theorem class201_passive_scalar_commutes {V : Cell → ℝ} (hV : BoundedPotential V)
    (hpass : ∃ p : UnitAddCircle → ℝ, ∀ x, V x = p (x 2))
    (j : Class201ActiveLabel) (f : CellL2) :
    activeProjection j (potentialOperator V hV f) = potentialOperator V hV (activeProjection j f) := by
  obtain ⟨p,hp⟩ := hpass
  have he : V = fun x => p (x 2) := funext hp
  have hi : PassiveInvariantScalar (passiveExcept 2) V := by
    rw [he]
    exact passiveInvariantScalar_of_singleCoordinate _ p
  exact panelLabelL2_potentialOperator_commute _ _ _ _ hi f

private theorem passivePotential_nonneg (c : ℝ) (hc : 0 < c) (x : Cell) :
    0 ≤ class201PassivePotential c x :=
  (class201PassivePotential_range hc ▸ mem_range_self x : class201PassivePotential c x ∈ Icc 0 c).1

private theorem passiveLevel_nonneg (a b : ℝ) (j : Class201ActiveLabel) :
    0 ≤ passivePanelFree a b j.1 j.2 := by unfold passivePanelFree; positivity

private theorem passivePotential_depends (c : ℝ) :
    ∃ p : UnitAddCircle → ℝ, ∀ x, class201PassivePotential c x = p (x 2) := by
  refine ⟨fun y => (c/2)*(1+(fourier 1 y).re),fun x => ?_⟩
  rw [class201PassivePotential,class201_passive_character]

/-- Negative scalar resolvent symbol of an actual active block. -/
def class201BlockInverse (c a b β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (j : Class201ActiveLabel) : C(Cell,ℝ) :=
  ⟨fun x => (passivePanelFree a b j.1 j.2+β+class201PassivePotential c x)⁻¹,
    (continuous_const.add (class201PassivePotential_continuous c)).inv₀
      (fun x => (add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (passiveLevel_nonneg a b j) hβ)
        (passivePotential_nonneg c hc x)).ne')⟩

private theorem potentialBlockInv_of_equation (c a b β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (j : Class201ActiveLabel) {u f : CellL2}
    (he : ((passivePanelFree a b j.1 j.2+β : ℝ) : ℂ) • u +
      class201LiteralPassivePotentialOperator c u = f) :
    potentialOperator (class201BlockInverse c a b β hc hβ j)
      (continuous_boundedPotential (class201BlockInverse c a b β hc hβ j).continuous) f = u := by
  let p := class201BlockInverse c a b β hc hβ j
  let V := class201LiteralPassivePotentialOperator c
  let E := passivePanelFree a b j.1 j.2
  have hf : ∀ᵐ x : Cell ∂volume, f x = (↑(E+β+class201PassivePotential c x) : ℂ)*u x := by
    rw [← he]
    filter_upwards [Lp.coeFn_add (((E+β : ℝ) : ℂ) • u) (V u),Lp.coeFn_smul (((E+β : ℝ) : ℂ)) u,
      potentialOperator_ae (class201PassivePotential c)
        (continuous_boundedPotential (class201PassivePotential_continuous c)) u] with x hAdd hScale hV
    change (V u) x = _ at hV
    change ((((E+β : ℝ) : ℂ) • u) + V u) x = _
    rw [hAdd,Pi.add_apply,hScale,Pi.smul_apply,smul_eq_mul,hV]
    push_cast
    ring
  apply Lp.ext
  filter_upwards [potentialOperator_ae p _ f,hf] with x hp hf
  rw [hp,hf,← mul_assoc,← Complex.ofReal_mul]
  have hd : E+β+class201PassivePotential c x ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (passiveLevel_nonneg a b j) hβ)
      (passivePotential_nonneg c hc x)).ne'
  change (↑((E+β+class201PassivePotential c x)⁻¹*(E+β+class201PassivePotential c x)) : ℂ)*u x = u x
  rw [inv_mul_cancel₀ hd,Complex.ofReal_one,one_mul]

/-- The full physical negative resolvent compressed to a sector is precisely
the reciprocal of the actual passive multiplier on that sector. -/
theorem class201_projected_resolvent_inverse (c a b β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (j : Class201ActiveLabel) (f : CellL2) :
    activeProjection j (R.physical f) = potentialOperator (class201BlockInverse c a b β hc hβ j)
      (continuous_boundedPotential (class201BlockInverse c a b β hc hβ j).continuous)
      (activeProjection j f) :=
  (potentialBlockInv_of_equation c a b β hc hβ j (class201_projected_resolvent_equation c a b β R j f)).symm

end PeriodicAcoustic
