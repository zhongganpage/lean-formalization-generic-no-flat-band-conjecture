import PeriodicAcoustic.PassiveMeanPotential
import PeriodicAcoustic.Class201LiteralPassiveSpectrum
import PeriodicAcoustic.ConstantTensor

/-! Physical active-mode projections for the two active directions of
the Class 201 example. The projections preserve the full weak graph
and commute with the passive multiplier. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped Topology InnerProductSpace BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private potential_passive_entry_zero from PeriodicAcoustic.PassiveMeanPotential
open private class201_passive_character from PeriodicAcoustic.Class201LiteralPassiveProfile

/-- The Fourier labels with a prescribed value in the marked coordinates. -/
def PanelLabelMode (P : Finset (Fin 3)) (g n : Index) : Prop :=
  ∀ i ∈ P, n i = g i

noncomputable instance (P : Finset (Fin 3)) (g n : Index) : Decidable (PanelLabelMode P g n) :=
  Classical.propDecidable _

/-- A marked Fourier component in physical L². -/
def panelLabelL2 (P : Finset (Fin 3)) (g : Index) : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection (fun n => if PanelLabelMode P g n then 0 else 1) 0

theorem panelLabelL2_coeff (P : Finset (Fin 3)) (g : Index) (u : CellL2) (n : Index) :
    mFourierCoeff (panelLabelL2 P g u) n =
      if PanelLabelMode P g n then mFourierCoeff u n else 0 := by
  rw [panelLabelL2,labelL2Projection_coeff]
  by_cases hn : PanelLabelMode P g n <;> simp [hn]

private theorem cellL2_ext_coeff {u v : CellL2}
    (h : ∀ n, mFourierCoeff u n = mFourierCoeff v n) : u = v := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem panelLabelL2_idempotent (P : Finset (Fin 3)) (g : Index) (u : CellL2) :
    panelLabelL2 P g (panelLabelL2 P g u) = panelLabelL2 P g u := by
  apply cellL2_ext_coeff
  intro n
  by_cases hn : PanelLabelMode P g n <;> simp [panelLabelL2_coeff,hn]

theorem panelLabelL2_inner (P : Finset (Fin 3)) (g : Index) (u v : CellL2) :
    inner ℂ (panelLabelL2 P g u) v = inner ℂ u (panelLabelL2 P g v) := by
  simp only [MeasureTheory.L2.inner_def,RCLike.inner_apply']
  rw [← (hasSum_prod_mFourierCoeff (panelLabelL2 P g u) v).tsum_eq,
    ← (hasSum_prod_mFourierCoeff u (panelLabelL2 P g v)).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hn : PanelLabelMode P g n <;> simp [panelLabelL2_coeff,hn]

theorem panelLabelL2_eq_self_iff (P : Finset (Fin 3)) (g : Index) (u : CellL2) :
    panelLabelL2 P g u = u ↔ ∀ n, ¬ PanelLabelMode P g n → mFourierCoeff u n = 0 := by
  constructor
  · intro h n hn
    simpa only [h,ite_eq_right hn] using panelLabelL2_coeff P g u n
  · intro h
    apply cellL2_ext_coeff
    intro n
    by_cases hn : PanelLabelMode P g n <;> simp [panelLabelL2_coeff,hn,h]

theorem panelLabelL2_eq_zero_iff (P : Finset (Fin 3)) (g : Index) (u : CellL2) :
    panelLabelL2 P g u = 0 ↔ ∀ n, PanelLabelMode P g n → mFourierCoeff u n = 0 := by
  have hzero (n : Index) : mFourierCoeff (0 : CellL2) n = 0 := by
    rw [← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]
  constructor
  · intro h n hn
    simpa only [h,hzero,ite_eq_left hn] using (panelLabelL2_coeff P g u n).symm
  · intro h
    apply cellL2_ext_coeff
    intro n
    rw [panelLabelL2_coeff,hzero]
    split_ifs with hn
    · exact h n hn
    · rfl

private def panelLabelAmbient (P : Finset (Fin 3)) (g : Index) (k : Phase) :
    formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (panelLabelL2 P g).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem panelLabelAmbient_apply (P : Finset (Fin 3)) (g : Index) (k : Phase) (u : formGraph k)
    (t : Option (Fin 3)) : panelLabelAmbient P g k u t = panelLabelL2 P g (u.1 t) := rfl

/-- The same projection acts continuously on the full fibre graph. -/
def panelLabelGraph (P : Finset (Fin 3)) (g : Index) (k : Phase) :
    formGraph k →L[ℂ] formGraph k :=
  (panelLabelAmbient P g k).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro i n
    simp only [panelLabelAmbient_apply,panelLabelL2_coeff]
    by_cases hn : PanelLabelMode P g n <;> simp [hn,(mem_formGraph k _).mp u.property i n]))

private theorem panelLabelGraph_coord (P : Finset (Fin 3)) (g : Index) (k : Phase) (u : formGraph k)
    (t : Option (Fin 3)) : (panelLabelGraph P g k u).1 t = panelLabelL2 P g (u.1 t) :=
  panelLabelAmbient_apply P g k u t

theorem panelLabelGraph_value (P : Finset (Fin 3)) (g : Index) (k : Phase) (u : formGraph k) :
    formGraphValue k (panelLabelGraph P g k u) = panelLabelL2 P g (formGraphValue k u) :=
  panelLabelGraph_coord P g k u none

theorem panelLabelGraph_grad (P : Finset (Fin 3)) (g : Index) (k : Phase) (u : formGraph k) (i : Fin 3) :
    formGraphGrad k i (panelLabelGraph P g k u) = panelLabelL2 P g (formGraphGrad k i u) :=
  panelLabelGraph_coord P g k u (some i)

theorem panelLabelGraph_idempotent (P : Finset (Fin 3)) (g : Index) (k : Phase) (u : formGraph k) :
    panelLabelGraph P g k (panelLabelGraph P g k u) = panelLabelGraph P g k u := by
  apply Subtype.ext
  ext1 t
  simp only [panelLabelGraph_coord,panelLabelL2_idempotent]

theorem panelLabelGraph_inner (P : Finset (Fin 3)) (g : Index) (k : Phase) (u v : formGraph k) :
    inner ℂ (panelLabelGraph P g k u) v = inner ℂ u (panelLabelGraph P g k v) := by
  change inner ℂ (panelLabelGraph P g k u).1 v.1 = inner ℂ u.1 (panelLabelGraph P g k v).1
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [panelLabelGraph_coord,panelLabelGraph_coord,panelLabelL2_inner]

/-- Invariance under the marked coordinates makes scalar multiplication
preserve each individual marked Fourier component. -/
theorem panelLabelL2_potentialOperator_commute (P : Finset (Fin 3)) (g : Index) (V : Cell → ℝ)
    (hV : BoundedPotential V) (hinv : PassiveInvariantScalar P V) (f : CellL2) :
    panelLabelL2 P g (potentialOperator V hV f) = potentialOperator V hV (panelLabelL2 P g f) := by
  let T := potentialOperator V hV
  let Q := panelLabelL2 P g
  have hmode (m : Index) : Q (T (mFourierBasis m)) = T (Q (mFourierBasis m)) := by
    have hdelta (n : Index) : mFourierCoeff (mFourierBasis m : CellL2) n = if n=m then 1 else 0 := by
      rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
      by_cases hn : n=m <;> simp [hn,Pi.single_eq_of_ne]
    by_cases hm : PanelLabelMode P g m
    · have hQ : Q (mFourierBasis m) = mFourierBasis m := by
        apply (panelLabelL2_eq_self_iff P g _).mpr
        intro n hn
        have hne : n ≠ m := by
          rintro rfl
          exact hn hm
        rw [hdelta,ite_eq_right hne]
      rw [hQ]
      apply (panelLabelL2_eq_self_iff P g _).mpr
      intro n hn
      apply potential_passive_entry_zero hV hinv
      intro h
      apply hn
      intro i hi
      exact (sub_eq_zero.mp (h i hi)).symm.trans (hm i hi)
    · have hQ : Q (mFourierBasis m) = 0 := by
        apply (panelLabelL2_eq_zero_iff P g _).mpr
        intro n hn
        have hne : n ≠ m := by
          rintro rfl
          exact hm hn
        rw [hdelta,ite_eq_right hne]
      rw [hQ,map_zero]
      apply (panelLabelL2_eq_zero_iff P g _).mpr
      intro n hn
      apply potential_passive_entry_zero hV hinv
      intro h
      apply hm
      intro i hi
      exact (sub_eq_zero.mp (h i hi)).trans (hn i hi)
  have hL := ((Q.comp T).hasSum (mFourierBasis.hasSum_repr f))
  have hR := ((T.comp Q).hasSum (mFourierBasis.hasSum_repr f))
  apply hL.unique
  apply hR.congr_fun
  intro m
  simpa only [ContinuousLinearMap.comp_apply,map_smul] using
    congrArg (fun x : CellL2 => (mFourierBasis.repr f m) • x) (hmode m)


/-- The zero-order coefficient in the source indeed preserves every
active Fourier label. -/
theorem class201_passivePotential_commutes_with_activeProjection (c : ℝ) (g : Index) (f : CellL2) :
    let V := class201PassivePotential c
    let hV := continuous_boundedPotential (class201PassivePotential_continuous c)
    panelLabelL2 (passiveExcept 2) g (potentialOperator V hV f) =
      potentialOperator V hV (panelLabelL2 (passiveExcept 2) g f) := by
  have he (x : Cell) : class201PassivePotential c x = (c/2)*(1+(fourier 1 (x 2)).re) := by
    rw [class201PassivePotential, class201_passive_character]
  have hi : PassiveInvariantScalar (passiveExcept 2) (class201PassivePotential c) := by
    rw [funext he]
    exact passiveInvariantScalar_of_singleCoordinate (2 : Fin 3)
      (fun y => (c/2)*(1+(fourier 1 y).re))
  exact panelLabelL2_potentialOperator_commute _ g _ _ hi f

/-- Principal part in the source's units of (4pi^2). -/
def class201ActiveMatrix : Fin 3 → Fin 3 → ℝ :=
  Matrix.diagonal ![1/(4*Real.pi^2),2/(4*Real.pi^2),0]

private theorem class201ActiveMatrix_symm (i j : Fin 3) :
    class201ActiveMatrix i j = class201ActiveMatrix j i := by
  by_cases h : i = j
  · rw [h]
  · rw [class201ActiveMatrix, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- The actual constant principal tensor of the passive-panel example. -/
def class201ActiveTensor : TrigTensor := constantTensor class201ActiveMatrix class201ActiveMatrix_symm

/-- Convert the dimensionless active phases to physical Bloch phases. -/
def class201ActivePhase (a b : ℝ) : Phase := ![2*Real.pi*a,2*Real.pi*b,0]

/-- The physical dispersion reduces to the two active labels exactly. -/
theorem class201ActiveTensor_modeEnergy (a b : ℝ) (n : Index) :
    constantModeEnergy class201ActiveMatrix (class201ActivePhase a b) n =
      passivePanelFree a b (n 0) (n 1) := by
  simp [class201ActiveMatrix, class201ActivePhase, constantModeEnergy, momentum,
    Fin.sum_univ_three, Matrix.diagonal_apply, passivePanelFree]
  field_simp [Real.pi_ne_zero]
  ring

/-- On each actual form-graph component the weak increment is exactly
the mode's free energy plus multiplication by the passive profile. -/
theorem class201_weakIncrement_on_activeMode (c a b : ℝ) (g : Index)
    (v : FormVector (class201ActivePhase a b)) (u : formGraph (class201ActivePhase a b)) :
    let w := formGraphEquiv (class201ActivePhase a b) (panelLabelGraph (passiveExcept 2) g _ u)
    weakForm class201ActiveTensor.field v w + inner ℂ v.val
      (potentialOperator (class201PassivePotential c)
        (continuous_boundedPotential (class201PassivePotential_continuous c)) w.val) =
      inner ℂ v.val (class201PassiveModeOperator c a b (g 0) (g 1) w.val) := by
  let k := class201ActivePhase a b
  let w := formGraphEquiv k (panelLabelGraph (passiveExcept 2) g k u)
  let E := passivePanelFree a b (g 0) (g 1)
  have hform : weakForm class201ActiveTensor.field v w = (E : ℂ) * inner ℂ v.val w.val := by
    apply weak_equation_of_mode_tests class201ActiveTensor.boundedField E w
    intro n
    change weakForm (constantTensor class201ActiveMatrix class201ActiveMatrix_symm).field
      (modeVector k n) w = _
    rw [constantTensor_mode_test]
    by_cases hn : PanelLabelMode (passiveExcept 2) g n
    · have h₀ : n 0 = g 0 := hn 0 (mem_passiveExcept.mpr (by decide))
      have h₁ : n 1 = g 1 := hn 1 (mem_passiveExcept.mpr (by decide))
      change (constantModeEnergy class201ActiveMatrix (class201ActivePhase a b) n : ℂ) * _ = _
      rw [class201ActiveTensor_modeEnergy, h₀, h₁]
    · have hz : inner ℂ (modeVector k n).val w.val = 0 := by
        change inner ℂ (mFourierBasis n) (formGraphValue k (panelLabelGraph (passiveExcept 2) g k u)) = 0
        rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr, panelLabelGraph_value,
          panelLabelL2_coeff, ite_eq_right hn]
      rw [hz, mul_zero, mul_zero]
  change weakForm class201ActiveTensor.field v w + _ = _
  rw [hform, class201PassiveModeOperator_eq, add_apply, inner_add_right,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  change _ = inner ℂ v.val (E • w.val) + _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  rfl

/-- The two integer labels that index the orthogonal active components. -/
abbrev Class201ActiveLabel := ℤ × ℤ

private def class201ActiveIndex (j : Class201ActiveLabel) : Index :=
  ![j.1,j.2,0]

/-- The closed mass-space component of the indicated two active labels. -/
def class201ActiveSubspace (j : Class201ActiveLabel) : Submodule ℂ CellL2 :=
  (panelLabelL2 (passiveExcept 2) (class201ActiveIndex j) - 1).ker

private theorem class201_activeSubspace_mem (j : Class201ActiveLabel) (u : CellL2) :
    u ∈ class201ActiveSubspace j ↔ panelLabelL2 (passiveExcept 2) (class201ActiveIndex j) u = u := by
  rw [class201ActiveSubspace, LinearMap.mem_ker]
  change (panelLabelL2 (passiveExcept 2) (class201ActiveIndex j) - (1 : CellL2 →L[ℂ] CellL2)) u = 0 ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero]

private instance class201ActiveSubspace_complete (j : Class201ActiveLabel) :
    CompleteSpace (class201ActiveSubspace j) :=
  (panelLabelL2 (passiveExcept 2) (class201ActiveIndex j) - 1).isClosed_ker.completeSpace_coe

private theorem class201_eq_label_of_modes {i j : Class201ActiveLabel} {n : Index}
    (hi : PanelLabelMode (passiveExcept 2) (class201ActiveIndex i) n)
    (hj : PanelLabelMode (passiveExcept 2) (class201ActiveIndex j) n) : i = j := by
  apply Prod.ext
  · exact (hi 0 (mem_passiveExcept.mpr (by decide))).symm.trans
      (hj 0 (mem_passiveExcept.mpr (by decide)))
  · exact (hi 1 (mem_passiveExcept.mpr (by decide))).symm.trans
      (hj 1 (mem_passiveExcept.mpr (by decide)))

private theorem class201_activeProjection_orthogonal
    {i j : Class201ActiveLabel} (hij : i ≠ j) (v : class201ActiveSubspace j) :
    panelLabelL2 (passiveExcept 2) (class201ActiveIndex i) v.val = 0 := by
  apply (panelLabelL2_eq_zero_iff _ _ _).mpr
  intro n hn
  apply (panelLabelL2_eq_self_iff _ _ _).mp ((class201_activeSubspace_mem _ _).mp v.property)
  exact fun hn' => hij (class201_eq_label_of_modes hn hn')

private theorem class201_activeBasis_mem (n : Index) :
    mFourierBasis n ∈ class201ActiveSubspace (n 0, n 1) := by
  apply (class201_activeSubspace_mem _ _).mpr
  apply (panelLabelL2_eq_self_iff _ _ _).mpr
  intro m hm
  have hmn : m ≠ n := by
    rintro rfl
    apply hm
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · exact ((mem_passiveExcept.mp hi) rfl).elim
  rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
  simp [hmn,Pi.single_eq_of_ne]

/-- The physical mass space is exactly the Hilbert sum of all the active
components. The completeness uses the entire torus Fourier basis. -/
theorem class201_activeHilbertSum :
    IsHilbertSum ℂ (fun j => class201ActiveSubspace j) (fun j => (class201ActiveSubspace j).subtypeₗᵢ) := by
  apply IsHilbertSum.mkInternal
  · intro i j hij u v
    change inner ℂ u.val v.val = 0
    rw [← (class201_activeSubspace_mem _ _).mp u.property, panelLabelL2_inner,
      class201_activeProjection_orthogonal hij v, inner_zero_right]
  · have hsp : Submodule.span ℂ (Set.range (mFourierBasis : Index → CellL2)) ≤
        ⨆ j, class201ActiveSubspace j := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      exact (le_iSup class201ActiveSubspace (n 0,n 1)) (class201_activeBasis_mem n)
    have hspan : (Submodule.span ℂ (Set.range (mFourierBasis : Index → CellL2))).topologicalClosure = ⊤ :=
      (mFourierBasis (d := Fin 3)).dense_span
    simpa only [hspan] using Submodule.topologicalClosure_mono hsp

end PeriodicAcoustic
