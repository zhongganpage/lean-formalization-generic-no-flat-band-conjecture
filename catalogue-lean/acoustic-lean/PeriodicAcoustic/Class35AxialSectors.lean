import PeriodicAcoustic.Class43AxialSector
import PeriodicAcoustic.DirectionProjection
import PeriodicAcoustic.SelfAdjointFibre

/-! At zero axial phase a first-harmonic axial profile reduces the
stationary physical fibre into negative, zero and positive axial sectors. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class35

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- The sign of the first Fourier coordinate. -/
def axialSectorLabel (n : Index) : ℤ :=
  if 0 < n 0 then 1 else if n 0 < 0 then -1 else 0

@[simp] theorem axialSectorLabel_eq_pos_iff (n : Index) : axialSectorLabel n = 1 ↔ 0 < n 0 := by
  unfold axialSectorLabel
  split <;> (try split) <;> omega

@[simp] theorem axialSectorLabel_eq_neg_iff (n : Index) : axialSectorLabel n = -1 ↔ n 0 < 0 := by
  unfold axialSectorLabel
  split <;> (try split) <;> omega

@[simp] theorem axialSectorLabel_eq_zero_iff (n : Index) : axialSectorLabel n = 0 ↔ n 0 = 0 := by
  unfold axialSectorLabel
  split <;> (try split) <;> omega

/-- Orthogonal projection in physical L² onto one of the three axial signs. -/
abbrev axialSectorL2Projection (r : ℤ) : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection axialSectorLabel r

theorem axialSectorL2Projection_coeff (r : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (axialSectorL2Projection r f) n =
      if axialSectorLabel n = r then mFourierCoeff f n else 0 :=
  labelL2Projection_coeff _ _ _ _

theorem axialSectorL2Projection_inner (r : ℤ) (f g : CellL2) :
    inner ℂ (axialSectorL2Projection r f) g = inner ℂ f (axialSectorL2Projection r g) := by
  have hp (x y : CellL2) : HasSum (fun n => conj (mFourierCoeff x n)*mFourierCoeff y n)
      (inner ℂ x y) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff x y
  apply (hp _ _).unique
  apply (hp _ _).congr_fun
  intro n
  by_cases h : axialSectorLabel n = r <;> simp only [axialSectorL2Projection_coeff,h,
    ite_true,ite_false,map_zero,zero_mul,mul_zero]

private def sectorAmbient (k : Phase) (r : ℤ) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (axialSectorL2Projection r).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem sectorAmbient_apply (k : Phase) (r : ℤ) (u : formGraph k) (t : Option (Fin 3)) :
    sectorAmbient k r u t = axialSectorL2Projection r (u.1 t) := rfl

/-- The same masking of values and all derivatives preserves the shifted gradient graph. -/
def axialSectorGraphProjection (k : Phase) (r : ℤ) : formGraph k →L[ℂ] formGraph k :=
  (sectorAmbient k r).codRestrict (formGraph k) fun u => (mem_formGraph k _).mpr (by
    intro j n
    simp only [sectorAmbient_apply,axialSectorL2Projection_coeff]
    by_cases h : axialSectorLabel n = r <;> simp [h,(mem_formGraph k _).mp u.property j n])

theorem axialSectorGraphProjection_value (k : Phase) (r : ℤ) (u : formGraph k) :
    formGraphValue k (axialSectorGraphProjection k r u) = axialSectorL2Projection r (formGraphValue k u) :=
  sectorAmbient_apply k r u none

theorem axialSectorGraphProjection_value_coeff (k : Phase) (r : ℤ) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (axialSectorGraphProjection k r u)) n =
      if axialSectorLabel n = r then mFourierCoeff (formGraphValue k u) n else 0 := by
  rw [axialSectorGraphProjection_value,axialSectorL2Projection_coeff]

theorem axialSectorGraphProjection_support (k : Phase) (r : ℤ) (u : formGraph k) (n : Index)
    (hn : axialSectorLabel n ≠ r) :
    mFourierCoeff (formGraphValue k (axialSectorGraphProjection k r u)) n = 0 := by
  rw [axialSectorGraphProjection_value_coeff,ite_eq_right hn]

theorem axialSectorGraphProjection_inner (k : Phase) (r : ℤ) (u v : formGraph k) :
    inner ℂ (axialSectorGraphProjection k r u) v = inner ℂ u (axialSectorGraphProjection k r v) := by
  change inner ℂ (sectorAmbient k r u) v.1 = inner ℂ u.1 (sectorAmbient k r v)
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun t _ => by
    rw [sectorAmbient_apply,sectorAmbient_apply,axialSectorL2Projection_inner]

private theorem l2_eq_of_coeff_eq {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g :=
  mFourierBasis.repr.injective (lp.ext (funext fun n => by simpa only [mFourierBasis_repr] using h n))

private theorem axialSector_graph_eq_of_coeff_eq {k : Phase} {u v : formGraph k}
    (h : ∀ n, mFourierCoeff (formGraphValue k u) n = mFourierCoeff (formGraphValue k v) n) :
    u = v := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero k
  rw [map_sub,l2_eq_of_coeff_eq h,sub_self]

/-- The zero-sign block is the existing axial-mean block. -/
theorem axialSectorGraphProjection_zero (k : Phase) (u : formGraph k) :
    axialSectorGraphProjection k 0 u = passiveMeanGraph {0} k u := by
  apply axialSector_graph_eq_of_coeff_eq
  intro n
  simp only [axialSectorGraphProjection_value_coeff,passiveMeanGraph_value,passiveMeanL2_coeff,
    axialSectorLabel_eq_zero_iff,passiveMeanMode_axial_iff]

theorem axialSectorGraphProjection_idempotent (k : Phase) (r : ℤ) (u : formGraph k) :
    axialSectorGraphProjection k r (axialSectorGraphProjection k r u) = axialSectorGraphProjection k r u := by
  apply axialSector_graph_eq_of_coeff_eq
  intro n
  simp only [axialSectorGraphProjection_value_coeff]
  split <;> rfl

/-- Every weak graph vector is the sum of its three axial sign projections. -/
theorem axialSectorGraphProjection_sum (k : Phase) (u : formGraph k) :
    axialSectorGraphProjection k (-1) u + axialSectorGraphProjection k 0 u +
      axialSectorGraphProjection k 1 u = u := by
  apply axialSector_graph_eq_of_coeff_eq
  intro n
  simp_rw [← coefficientCLM_apply n]
  simp only [map_add,coefficientCLM_apply,axialSectorGraphProjection_value_coeff,
    axialSectorLabel_eq_neg_iff,
    axialSectorLabel_eq_zero_iff,axialSectorLabel_eq_pos_iff]
  rcases lt_trichotomy (n 0) 0 with h | h | h
  · simp [h,ne_of_lt h,not_lt_of_gt h]
  · simp [h]
  · simp [h,ne_of_gt h,not_lt_of_gt h]

private theorem axialInvariant_coeff_zero (F : Cell → ℂ)
    (hF : ∀ x (t : UnitAddCircle), F (x+Pi.single 0 t) = F x)
    (g : Index) (hg : g 0 ≠ 0) : mFourierCoeff F g = 0 := by
  let t : UnitAddCircle := ((1/2/(g 0 : ℝ) : ℝ) : UnitAddCircle)
  have ht : fourier (-(g 0)) t = -1 := by
    have hp : fourier (g 0) t = -1 := by
      simpa only [zero_add,fourier_eval_zero,t] using
        fourier_add_half_inv_index hg (by norm_num : (0:ℝ)<1) 0
    rw [fourier_neg,hp]
    simp
  let H (x : Cell) := mFourier (-g) x * F x
  have hs : (∫ x : Cell, H (x+Pi.single 0 t)) = ∫ x : Cell, -H x := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change mFourier (-g) (AxialResistance.orbit x t) * F (x+Pi.single 0 t) = _
    rw [hF,AxialResistance.mode_orbit]
    change mFourier (-g) x * fourier (-(g 0)) t * F x = _
    rw [ht]
    simp [H]
  rw [integral_add_right_eq_self,integral_neg] at hs
  change (∫ x, H x) = 0
  linear_combination hs / 2

private theorem transversePoint_axial_translate (x : Cell) (t : UnitAddCircle) :
    transversePoint (x+Pi.single 0 t) = transversePoint x := by
  funext i
  simp [transversePoint]

/-- The Fourier support restriction is only in the axial coordinate. -/
def AxialFirstHarmonicSupport (α : Cell → ℝ) : Prop :=
  ∀ g : Index, g 0 ≠ -1 → g 0 ≠ 0 → g 0 ≠ 1 → axialProfileCoeff α g = 0

private theorem coeff_mul_axial_character (F : Cell → ℂ) (g p : Index) :
    mFourierCoeff (fun x => F x * mFourier p x) g = mFourierCoeff F (g-p) := by
  unfold mFourierCoeff
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change mFourier (-g) x • (F x * mFourier p x) = mFourier (-(g-p)) x • F x
  rw [show -(g-p) = -g+p by abel,mFourier_add]
  simp only [smul_eq_mul]
  ring

private theorem coeff_add_continuous (F H : Cell → ℂ) (hF : Continuous F) (hH : Continuous H) (g : Index) :
    mFourierCoeff (fun x => F x + H x) g = mFourierCoeff F g + mFourierCoeff H g := by
  simp only [mFourierCoeff,smul_eq_mul,mul_add]
  exact integral_add
    (((mFourier (-g)).continuous.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((mFourier (-g)).continuous.mul hH).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- A literal real first harmonic has no other axial Fourier shifts,
even when both transverse coefficients have infinite Fourier support. -/
theorem axialFirstHarmonicSupport_of_literal
    (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) (ha : Continuous a) (hβ : Continuous β) :
    AxialFirstHarmonicSupport (fun x => a (transversePoint x) +
      2 * (β (transversePoint x) * fourier 1 (x 0)).re) := by
  let e : Index := Pi.single 0 1
  let F₀ (x : Cell) : ℂ := a (transversePoint x)
  let Fplus (x : Cell) : ℂ := β (transversePoint x)
  let Fminus (x : Cell) : ℂ := conj (β (transversePoint x))
  let Hplus (x : Cell) : ℂ := Fplus x * mFourier e x
  let Hminus (x : Cell) : ℂ := Fminus x * mFourier (-e) x
  have ht : Continuous transversePoint := continuous_pi fun i => continuous_apply i.succ
  have hF₀ : Continuous F₀ := Complex.continuous_ofReal.comp (ha.comp ht)
  have hFplus : Continuous Fplus := hβ.comp ht
  have hFminus : Continuous Fminus := Complex.continuous_conj.comp (hβ.comp ht)
  have hHplus : Continuous Hplus := hFplus.mul (mFourier e).continuous
  have hHminus : Continuous Hminus := hFminus.mul (mFourier (-e)).continuous
  have hformula : (fun x : Cell => ((a (transversePoint x) +
      2 * (β (transversePoint x) * fourier 1 (x 0)).re : ℝ) : ℂ)) =
      fun x => (F₀ x + Hplus x) + Hminus x := by
    funext x
    have hplus : mFourier e x = fourier 1 (x 0) := by
      rw [show e = Pi.single 0 1 from rfl,mFourier_single]
    have hminus : mFourier (-e) x = conj (fourier 1 (x 0)) := by
      rw [mFourier_neg,hplus]
    change _ = ((a (transversePoint x) : ℂ) + β (transversePoint x) * mFourier e x) +
      conj (β (transversePoint x)) * mFourier (-e) x
    rw [hplus,hminus,← map_mul,add_assoc,Complex.add_conj,Complex.ofReal_add]
  intro g hm h0 hp
  unfold axialProfileCoeff
  have hsum : mFourierCoeff (fun x => (F₀ x + Hplus x) + Hminus x) g =
      mFourierCoeff (fun x => F₀ x + Hplus x) g + mFourierCoeff Hminus g :=
    coeff_add_continuous (fun x => F₀ x + Hplus x) Hminus (hF₀.add hHplus) hHminus g
  rw [hformula,hsum,coeff_add_continuous F₀ Hplus hF₀ hHplus]
  change (mFourierCoeff F₀ g +
    mFourierCoeff (fun x => Fplus x * mFourier e x) g) +
      mFourierCoeff (fun x => Fminus x * mFourier (-e) x) g = 0
  rw [coeff_mul_axial_character,coeff_mul_axial_character,
    axialInvariant_coeff_zero F₀ (fun x t => by simp [F₀,transversePoint_axial_translate]) g h0,
    axialInvariant_coeff_zero Fplus (fun x t => by simp [Fplus,transversePoint_axial_translate]) (g-e)
      (by simpa [e,sub_ne_zero] using hp),
    axialInvariant_coeff_zero Fminus (fun x t => by simp [Fminus,transversePoint_axial_translate]) (g-(-e))
      (by simp only [Pi.sub_apply,Pi.neg_apply,e,Pi.single_eq_same]; omega)]
  simp

private theorem stationaryField_zeroAxialProfile_modes (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (k : Phase) (m n : Index) (hne : m 0 ≠ n 0) :
    weakForm (stationaryField (fun _ => 0) G c) (modeVector k m) (modeVector k n) = 0 := by
  let A := stationaryField (fun _ => 0) G c
  have hA : BoundedField A :=
    continuous_boundedField (stationaryField_continuous _ G c continuous_const hG)
  rw [weakForm_matrix_element_bounded A hA]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hz : fieldFourierCoeff A (m-n) i j = 0 :=
    axialInvariant_coeff_zero _ (fun x t => by simp [A,stationaryField,transversePoint_axial_translate])
      (m-n) (by simpa only [Pi.sub_apply,sub_ne_zero] using hne)
  rw [hz,mul_zero,zero_mul]

/-- Matrix entries between distinct axial signs vanish at zero axial phase. -/
theorem stationaryField_weakForm_modes_axialSector_zero (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hsupp : AxialFirstHarmonicSupport α) (m n : Index) (h : axialSectorLabel m ≠ axialSectorLabel n) :
    weakForm (stationaryField α G c) (modeVector (linkedPhase b c 0) m)
      (modeVector (linkedPhase b c 0) n) = 0 := by
  have hne : m 0 ≠ n 0 := fun he => h (by simp [axialSectorLabel,he])
  have hp : (axialMomentum m : ℂ)*axialProfileCoeff α (m-n)*(axialMomentum n : ℂ) = 0 := by
    by_cases hm : m 0 = 0
    · simp [axialMomentum,hm]
    by_cases hn : n 0 = 0
    · simp [axialMomentum,hn]
    have hop : m 0 < 0 ∧ 0 < n 0 ∨ 0 < m 0 ∧ n 0 < 0 := by
      by_cases hmpos : 0 < m 0
      · have hnpos : ¬ 0 < n 0 := fun hnpos => h
          (((axialSectorLabel_eq_pos_iff m).mpr hmpos).trans
            ((axialSectorLabel_eq_pos_iff n).mpr hnpos).symm)
        omega
      · have hmneg : m 0 < 0 := by omega
        have hnneg : ¬ n 0 < 0 := fun hnneg => h
          (((axialSectorLabel_eq_neg_iff m).mpr hmneg).trans
            ((axialSectorLabel_eq_neg_iff n).mpr hnneg).symm)
        omega
    have hz : axialProfileCoeff α (m-n) = 0 := hsupp _ (by simp only [Pi.sub_apply]; omega)
      (by simp only [Pi.sub_apply]; omega) (by simp only [Pi.sub_apply]; omega)
    simp [hz]
  have hzero := stationaryField_zeroAxialProfile_modes G c hG (linkedPhase b c 0) m n hne
  have hcoef : axialProfileCoeff (fun _ => 0) (m-n) = 0 := by
    simp [axialProfileCoeff,mFourierCoeff]
  rw [stationaryField_weakForm_linked_modes (fun _ => 0) G b c continuous_const hG] at hzero
  rw [stationaryField_weakForm_linked_modes α G b c hα hG]
  simp only [hcoef,mul_zero,zero_mul,zero_add] at hzero
  simpa only [add_zero,hp,zero_add] using hzero

private theorem stationaryField_mode_test_axialSector (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hs : ∀ y i j, G y i j = G y j i) (hsupp : AxialFirstHarmonicSupport α)
    (r : ℤ) (m : Index) (u : formGraph 0) :
    weakForm (stationaryField α G c) (modeVector (linkedPhase b c 0) m)
      (fibreChart (linkedPhase b c 0) (axialSectorGraphProjection 0 r u)) =
      if axialSectorLabel m = r then
        weakForm (stationaryField α G c) (modeVector (linkedPhase b c 0) m)
          (fibreChart (linkedPhase b c 0) u) else 0 := by
  let A := stationaryField α G c
  let k := linkedPhase b c 0
  have hA : BoundedField A := continuous_boundedField (stationaryField_continuous α G c hα hG)
  have hsym := stationaryField_symmetric α G c hs
  have hp (z : formGraph 0) := (weakForm_mode_hasSum hA (fibreChart k z) (modeVector k m)).tsum_eq
  rw [← Inertia.weakForm_conjugate hsym (modeVector k m), ← hp]
  simp only [chart_value,axialSectorGraphProjection_value_coeff]
  by_cases hm : axialSectorLabel m = r
  · rw [ite_eq_left hm, ← Inertia.weakForm_conjugate hsym (modeVector k m), ← hp]
    congr 1
    apply tsum_congr
    intro n
    by_cases hn : axialSectorLabel n = r
    · rw [ite_eq_left hn,chart_value]
    · have hne : axialSectorLabel n ≠ axialSectorLabel m := fun h => hn (h.trans hm)
      rw [ite_eq_right hn,stationaryField_weakForm_modes_axialSector_zero α G b c hα hG hsupp n m hne,
        mul_zero,mul_zero]
  · rw [ite_eq_right hm]
    have hz (n : Index) : conj (if axialSectorLabel n = r then mFourierCoeff (formGraphValue 0 u) n else 0) *
        weakForm A (modeVector k n) (modeVector k m) = 0 := by
      by_cases hn : axialSectorLabel n = r
      · have hne : axialSectorLabel n ≠ axialSectorLabel m := fun h => hm (h.symm.trans hn)
        rw [stationaryField_weakForm_modes_axialSector_zero α G b c hα hG hsupp n m hne,mul_zero]
      · rw [ite_eq_right hn,map_zero,zero_mul]
    simp only [hz,tsum_zero,map_zero]

/-- The exact signed sectors reduce the weak form on all graph vectors. -/
theorem stationaryField_weakForm_axialSector_reduce (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hs : ∀ y i j, G y i j = G y j i) (hsupp : AxialFirstHarmonicSupport α)
    (r : ℤ) (v u : formGraph 0) :
    let A := stationaryField α G c
    let k := linkedPhase b c 0
    weakForm A (fibreChart k (axialSectorGraphProjection 0 r v)) (fibreChart k u) =
      weakForm A (fibreChart k v) (fibreChart k (axialSectorGraphProjection 0 r u)) := by
  let A := stationaryField α G c
  let k := linkedPhase b c 0
  have hA : BoundedField A := continuous_boundedField (stationaryField_continuous α G c hα hG)
  dsimp only
  rw [← (weakForm_mode_hasSum hA (fibreChart k (axialSectorGraphProjection 0 r v)) (fibreChart k u)).tsum_eq,
    ← (weakForm_mode_hasSum hA (fibreChart k v) (fibreChart k (axialSectorGraphProjection 0 r u))).tsum_eq]
  apply tsum_congr
  intro n
  rw [stationaryField_mode_test_axialSector α G b c hα hG hs hsupp r n u,
    chart_value,chart_value,axialSectorGraphProjection_value_coeff]
  by_cases hn : axialSectorLabel n = r
  · rw [ite_eq_left hn,ite_eq_left hn]
  · rw [ite_eq_right hn,ite_eq_right hn,map_zero,mul_zero,zero_mul]

/-- Each axial sign projection commutes with the actual real weak pencil. -/
theorem stationaryField_formPencil_axialSector_reduce (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hs : ∀ y i j, G y i j = G y j i) (hsupp : AxialFirstHarmonicSupport α)
    (hA : BoundedField (stationaryField α G c)) (E : ℝ) (r : ℤ) (u : formGraph 0) :
    let P := axialSectorGraphProjection 0 r
    let T := formPencil (stationaryField α G c) hA E (linkedPhase b c 0)
    T (P u) = P (T u) := by
  dsimp only
  apply ext_inner_left ℂ
  intro v
  rw [← axialSectorGraphProjection_inner,inner_formPencil_physical,inner_formPencil_physical]
  simp only [← chart_apply,axialSectorGraphProjection_value,axialSectorL2Projection_inner,
    stationaryField_weakForm_axialSector_reduce α G b c hα hG hs hsupp]

/-- The corresponding L² projection preserves the physical operator domain
and commutes with its action, in graph form. -/
theorem stationaryField_realGraph_axialSector_reduce (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hs : ∀ y i j, G y i j = G y j i) (hsupp : AxialFirstHarmonicSupport α)
    (hA : BoundedField (stationaryField α G c)) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (r : ℤ) {x y : CellL2}
    (hxy : (x,y) ∈ (realFibreOperator (stationaryField α G c) hA a ha hell (linkedPhase b c 0)).graph) :
    (axialSectorL2Projection r x,axialSectorL2Projection r y) ∈
      (realFibreOperator (stationaryField α G c) hA a ha hell (linkedPhase b c 0)).graph := by
  let A := stationaryField α G c
  let k := linkedPhase b c 0
  have hg x y := realFibreOperator_mem_graph_iff_weak A hA a ha hell k x y
  obtain ⟨u,hu,heq⟩ := (hg x y).mp hxy
  obtain ⟨u₀,rfl⟩ := (fibreChart k).surjective u
  apply (hg _ _).mpr
  refine ⟨fibreChart k (axialSectorGraphProjection 0 r u₀),?_,?_⟩
  · rw [chart_value,axialSectorGraphProjection_value,← chart_value,hu]
  · intro v
    obtain ⟨v₀,rfl⟩ := (fibreChart k).surjective v
    rw [← stationaryField_weakForm_axialSector_reduce α G b c hα hG hs hsupp r v₀ u₀,
      heq,chart_value,axialSectorGraphProjection_value,axialSectorL2Projection_inner,chart_value]

end PeriodicAcoustic.Class35
