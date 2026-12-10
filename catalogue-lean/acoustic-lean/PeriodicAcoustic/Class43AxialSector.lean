import PeriodicAcoustic.Class43CrossingRank
import PeriodicAcoustic.SmoothPassiveSolenoidalReduction
import PeriodicAcoustic.AxialProductInvariance

/-! The axial-zero block and the linked phase derivative in the
constant-slope stationary coordinates of Class 43. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

abbrev TransverseCell := UnitAddTorus (Fin 2)

/-- Drop the axial torus coordinate. -/
def transversePoint (x : Cell) : TransverseCell := fun j => x j.succ

/-- The horizontal symbol acts on the angular momentum plus the constant
slope times the axial momentum. -/
def horizontalLift (c : Fin 2 → ℝ) (l : Fin 2) : Fin 3 → ℝ :=
  Fin.cases (c l) (fun j => if j = l then 1 else 0)

/-- The tensor after the periodic shear has left a constant slope. -/
def stationaryField (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) : Field := fun x i j =>
  (if i = 0 ∧ j = 0 then α x else 0) +
    ∑ l, ∑ m, horizontalLift c l i * G (transversePoint x) l m * horizontalLift c m j

theorem stationaryField_symmetric (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) :
    ∀ x i j, stationaryField α G c x i j = stationaryField α G c x j i := by
  intro x i j
  unfold stationaryField
  have hd : (if i=0 ∧ j=0 then α x else 0) = (if j=0 ∧ i=0 then α x else 0) := by
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj]
  rw [hd]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  rw [hG _ l m]
  ring

theorem stationaryField_continuous (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (i j : Fin 3) : Continuous (fun x => stationaryField α G c x i j) := by
  have ht : Continuous transversePoint := continuous_pi fun i => continuous_apply i.succ
  apply Continuous.add
  · split_ifs
    · exact hα
    · exact continuous_const
  · exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun m _ =>
      (continuous_const.mul ((hG l m).comp ht)).mul continuous_const

/-- Vary the axial momentum while holding the horizontal momentum fixed. -/
def linkedPhase (b c : Fin 2 → ℝ) (s : ℝ) : Phase :=
  Fin.cases s (fun j => b j - c j*s)

/-- Direction of the linked line in real phase space. -/
def linkedDirection (c : Fin 2 → ℝ) : Phase := Fin.cases 1 (fun j => -c j)

theorem linkedPhase_eq_add_direction (b c : Fin 2 → ℝ) (s : ℝ) :
    linkedPhase b c s = linkedPhase b c 0 + s • linkedDirection c := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [linkedPhase,linkedDirection]
  · simp only [linkedPhase,linkedDirection,Pi.add_apply,Pi.smul_apply,Fin.cases_succ,smul_eq_mul]
    ring

@[simp] theorem linkedPhase_zero_coordinate (b c : Fin 2 → ℝ) (s : ℝ) :
    linkedPhase b c s 0 = s := rfl

@[simp] theorem passiveMeanMode_axial_iff (n : Index) :
    PassiveMeanMode {0} n ↔ n 0 = 0 := by
  simp [PassiveMeanMode]

private theorem transversePoint_add_axial (x : Cell) (t : UnitAddCircle) :
    transversePoint (x + Pi.single 0 t) = transversePoint x := by
  funext i
  simp [transversePoint]

private theorem stationaryField_entry_axialInvariant (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (i j : Fin 3)
    (h : ¬ (i=0 ∧ j=0)) (x : Cell) (t : UnitAddCircle) :
    stationaryField α G c (x + Pi.single 0 t) i j = stationaryField α G c x i j := by
  simp [stationaryField,h,transversePoint_add_axial]

private theorem fieldFourierCoeff_eq_zero_of_axialInvariant_entry (A : Field) (g : Index)
    (i j : Fin 3) (hg : g 0 ≠ 0)
    (hi : ∀ x (t : UnitAddCircle), A (x + Pi.single 0 t) i j = A x i j) :
    fieldFourierCoeff A g i j = 0 := by
  let t : UnitAddCircle := ((1/2/(g 0 : ℝ) : ℝ) : UnitAddCircle)
  have ht : fourier (-(g 0)) t = -1 := by
    have hp : fourier (g 0) t = -1 := by
      simpa only [zero_add,fourier_eval_zero,t] using
        fourier_add_half_inv_index hg (by norm_num : (0:ℝ)<1) 0
    rw [fourier_neg, hp]
    simp
  let F (x : Cell) := mFourier (-g) x * (A x i j : ℂ)
  have hs : (∫ x : Cell, F (x+Pi.single 0 t)) = ∫ x : Cell, -F x := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change mFourier (-g) (AxialResistance.orbit x t) * (A (x+Pi.single 0 t) i j : ℂ) = _
    rw [hi,AxialResistance.mode_orbit]
    change mFourier (-g) x * fourier (-(g 0)) t * (A x i j : ℂ) = _
    rw [ht]
    simp [F]
  rw [integral_add_right_eq_self,integral_neg] at hs
  change (∫ x, F x) = 0
  linear_combination hs / 2

theorem stationaryField_passiveFourierSolenoidal (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) :
    PassiveFourierSolenoidalData (stationaryField α G c) {0} := by
  constructor
  · intro g hg i j hi hj
    exact fieldFourierCoeff_eq_zero_of_axialInvariant_entry _ g i j
      (fun h => hg ((passiveMeanMode_axial_iff g).mpr h))
      (stationaryField_entry_axialInvariant α G c i j (fun h => hi (by simp [h.1])))
  · intro g j hj
    rw [Finset.sum_singleton]
    by_cases hg : g 0 = 0
    · simp [hg]
    · rw [fieldFourierCoeff_eq_zero_of_axialInvariant_entry _ g 0 j hg
        (stationaryField_entry_axialInvariant α G c 0 j (fun h => hj (by simp [h.2]))),mul_zero]

/-- Projection onto axial label zero commutes with the full physical weak
pencil at zero axial phase, with no Fourier restriction on the axial profile. -/
theorem stationaryField_formPencil_axialMean_reduce (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c))
    (E : ℝ) (u : formGraph 0) :
    formPencil (stationaryField α G c) hA E (linkedPhase b c 0) (passiveMeanGraph {0} 0 u) =
      passiveMeanGraph {0} 0 (formPencil (stationaryField α G c) hA E (linkedPhase b c 0) u) :=
  (stationaryField_passiveFourierSolenoidal α G c).formPencil_passiveMean_reduce hA
    (stationaryField_symmetric α G c hG) (fun i hi => by
      have h : i = 0 := Finset.mem_singleton.mp hi
      subst i
      rfl)
    E u

/-- The axial-mean projection restricted to the kernel at zero axial
phase. Its range is the zero-label kernel and its kernel the mean-zero
sector. -/
def stationaryKernelProjection (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c)) (E : ℝ) :
    Module.End ℂ (formPencil (stationaryField α G c) hA E (linkedPhase b c 0)).ker :=
  let T := formPencil (stationaryField α G c) hA E (linkedPhase b c 0)
  ((passiveMeanGraph {0} 0).toLinearMap.comp T.ker.subtype).codRestrict T.ker (by
    intro u
    change T (passiveMeanGraph {0} 0 u) = 0
    rw [stationaryField_formPencil_axialMean_reduce α G b c hG hA E,
      show T u = 0 from u.property,map_zero])

theorem stationaryKernelProjection_isIdempotent (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c)) (E : ℝ) :
    IsIdempotentElem (stationaryKernelProjection α G b c hG hA E) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact passiveMeanGraph_idempotent {0} 0 u

/-- The axial-zero and axial-mean-zero sectors are orthogonal in the
central graph norm. -/
theorem stationaryKernelProjection_orthogonal (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c)) (E : ℝ)
    (u : (stationaryKernelProjection α G b c hG hA E).range)
    (v : (stationaryKernelProjection α G b c hG hA E).ker) :
    inner ℂ u.1 v.1 = 0 := by
  obtain ⟨w,hw⟩ := u.property
  rw [← hw]
  change inner ℂ (passiveMeanGraph {0} 0 (w : formGraph 0)) (v.1 : formGraph 0) = 0
  rw [passiveMeanGraph_inner]
  have hz : passiveMeanGraph {0} 0 (v.1 : formGraph 0) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp v.property)
  rw [hz,inner_zero_right]

/-- Addition gives the direct sum of the two physical weak kernels. -/
def stationaryKernelSectorEquiv (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c)) (E : ℝ) :
    ((stationaryKernelProjection α G b c hG hA E).range ×
      (stationaryKernelProjection α G b c hG hA E).ker) ≃ₗ[ℂ]
      (formPencil (stationaryField α G c) hA E (linkedPhase b c 0)).ker :=
  Submodule.prodEquivOfIsCompl _ _
    ((LinearMap.isProj_range_iff_isIdempotentElem _).2
      (stationaryKernelProjection_isIdempotent α G b c hG hA E)).isCompl

/-- On the axial-zero sector, every term involving an axial derivative
vanishes and the weak form uses the transverse matrix alone. -/
theorem stationaryField_weakForm_axialZero_eq_transverse (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    {v u : formGraph 0} (hv : passiveMeanGraph {0} 0 v = v)
    (hu : passiveMeanGraph {0} 0 u = u) :
    weakForm (stationaryField α G c) (fibreChart (linkedPhase b c 0) v)
      (fibreChart (linkedPhase b c 0) u) =
    weakForm (stationaryField (fun _ => 0) G 0) (fibreChart (linkedPhase b c 0) v)
      (fibreChart (linkedPhase b c 0) u) := by
  have hk : ∀ i ∈ ({0} : Finset (Fin 3)), linkedPhase b c 0 i = 0 := by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  rw [weakForm_passiveMean_eq_activeBlock (stationaryField α G c) hk hv hu]
  congr 1
  funext x i j
  refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j <;>
    simp [stationaryField,horizontalLift,ite_mul,mul_ite]

/-- The axial momentum before a phase is added. -/
def axialMomentum (n : Index) : ℝ := 2*Real.pi*(n 0 : ℝ)

/-- The transverse momentum that is fixed along the linked phase line. -/
def horizontalMomentum (b c : Fin 2 → ℝ) (n : Index) (l : Fin 2) : ℝ :=
  2*Real.pi*(n l.succ : ℝ) + b l + c l * axialMomentum n

private theorem momentum_linked_axial (b c : Fin 2 → ℝ) (s : ℝ) (n : Index) :
    momentum (linkedPhase b c s) n 0 = axialMomentum n+s := rfl

private theorem horizontalMomentum_linked (b c : Fin 2 → ℝ) (s : ℝ) (n : Index) (l : Fin 2) :
    ∑ i, horizontalLift c l i * momentum (linkedPhase b c s) n i = horizontalMomentum b c n l := by
  rw [Fin.sum_univ_succ]
  simp only [horizontalLift,Fin.cases_zero,Fin.cases_succ,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,momentum_linked_axial]
  simp only [momentum,linkedPhase,Fin.cases_succ,horizontalMomentum,axialMomentum]
  ring

private theorem stationaryField_linked_symbol (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (s : ℝ) (x : Cell) (m n : Index) :
    (∑ i, ∑ j, momentum (linkedPhase b c s) m i * stationaryField α G c x i j *
      momentum (linkedPhase b c s) n j) =
      (axialMomentum m+s)*α x*(axialMomentum n+s) +
        ∑ l, ∑ q, horizontalMomentum b c m l * G (transversePoint x) l q *
          horizontalMomentum b c n q := by
  simp only [← horizontalMomentum_linked b c s,stationaryField,mul_add,add_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp only [and_self,ite_true,momentum_linked_axial]
        ring
      · intro j _ hj
        simp [hj]
      · simp
    · intro i _ hi
      simp [hi]
    · simp
  · simp only [Fin.sum_univ_three,Fin.sum_univ_two]
    ring

private theorem weakForm_mode_eq_integral_symbol (A : Field) (hA : BoundedField A)
    (hAc : ∀ i j, Continuous fun x => A x i j) (k : Phase) (m n : Index) :
    weakForm A (modeVector k m) (modeVector k n) =
      ∫ x : Cell, mFourier (-(m-n)) x *
        ((∑ i, ∑ j, momentum k m i * A x i j * momentum k n j : ℝ) : ℂ) := by
  rw [weakForm_matrix_element_bounded A hA]
  let T (i j : Fin 3) (x : Cell) :=
    mFourier (-(m-n)) x * ((momentum k m i * A x i j * momentum k n j : ℝ) : ℂ)
  have hT (i j : Fin 3) : Integrable (T i j) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (mFourier (-(m-n))).continuous.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul (hAc i j)).mul continuous_const))
  have he (x : Cell) : mFourier (-(m-n)) x *
      ((∑ i, ∑ j, momentum k m i * A x i j * momentum k n j : ℝ) : ℂ) =
        ∑ i, ∑ j, T i j x := by
    simp [T,Complex.ofReal_sum,Finset.mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hT i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hT i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold fieldFourierCoeff mFourierCoeff
  rw [← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [T,Complex.ofReal_mul,smul_eq_mul]; ring

/-- The full Fourier coefficient of the axial profile. For a plane-wave
input, the index is the tested row minus the input column. -/
def axialProfileCoeff (α : Cell → ℝ) (g : Index) : ℂ :=
  mFourierCoeff (fun x => (α x : ℂ)) g

private def angularModePairing (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c : Fin 2 → ℝ) (m n : Index) : ℂ :=
  ∫ x : Cell, mFourier (-(m-n)) x *
    ((∑ l, ∑ q, horizontalMomentum b c m l * G (transversePoint x) l q *
      horizontalMomentum b c n q : ℝ) : ℂ)

/-- The linked phase only changes the axial part of the Fourier entry.
The angular contribution is independent of the phase-line parameter. -/
theorem stationaryField_weakForm_linked_modes (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (s : ℝ) (m n : Index) :
    weakForm (stationaryField α G c) (modeVector (linkedPhase b c s) m)
      (modeVector (linkedPhase b c s) n) =
      ((axialMomentum m+s : ℝ) : ℂ) * axialProfileCoeff α (m-n) *
        ((axialMomentum n+s : ℝ) : ℂ) + angularModePairing G b c m n := by
  have hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  rw [weakForm_mode_eq_integral_symbol _ hA (stationaryField_continuous α G c hα hG)]
  simp_rw [stationaryField_linked_symbol α G b c s,Complex.ofReal_add]
  conv_lhs => enter [2,x]; rw [mul_add]
  have ht : Continuous transversePoint := continuous_pi fun i => continuous_apply i.succ
  have hax : Integrable (fun x : Cell => mFourier (-(m-n)) x *
      (((axialMomentum m+s)*α x*(axialMomentum n+s) : ℝ) : ℂ)) :=
    ((mFourier (-(m-n))).continuous.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul hα).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htr : Integrable (fun x : Cell => mFourier (-(m-n)) x *
      ((∑ l, ∑ q, horizontalMomentum b c m l * G (transversePoint x) l q *
        horizontalMomentum b c n q : ℝ) : ℂ)) :=
    ((mFourier (-(m-n))).continuous.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun q _ =>
        (continuous_const.mul ((hG l q).comp ht)).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hax htr]
  unfold angularModePairing
  congr 1
  unfold axialProfileCoeff mFourierCoeff
  rw [← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [Complex.ofReal_mul,Complex.ofReal_add,smul_eq_mul]
    ring

/-- Exact first derivative of a Fourier matrix entry along the Class 43
linked phase. -/
theorem stationaryField_hasDerivAt_weakForm_linked_modes (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (m n : Index) :
    HasDerivAt (fun s : ℝ => weakForm (stationaryField α G c)
      (modeVector (linkedPhase b c s) m) (modeVector (linkedPhase b c s) n))
      (((axialMomentum m+axialMomentum n : ℝ) : ℂ)*axialProfileCoeff α (m-n)) 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => ((t+s : ℝ) : ℂ)) 1 0 := by
    have h := (Complex.ofRealCLM.hasFDerivAt (x := t+(0:ℝ))).comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).const_add t)
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one] using h
  have hp := (((hd (axialMomentum m)).mul_const (axialProfileCoeff α (m-n))).mul
    (hd (axialMomentum n))).add_const (angularModePairing G b c m n)
  simp_rw [stationaryField_weakForm_linked_modes α G b c hα hG]
  convert hp using 1 <;> first
    | rfl
    | simp only [add_zero,Complex.ofReal_add,one_mul,mul_one]
      ring

/-- The outgoing derivative from a zero axial input label is the tested
axial momentum times the corresponding Fourier coefficient of `α`. -/
theorem stationaryField_hasDerivAt_weakForm_from_axialZero (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (m n : Index) (hn : n 0 = 0) :
    HasDerivAt (fun s : ℝ => weakForm (stationaryField α G c)
      (modeVector (linkedPhase b c s) m) (modeVector (linkedPhase b c s) n))
      (((2*Real.pi*(m 0 : ℝ) : ℝ) : ℂ)*axialProfileCoeff α (m-n)) 0 := by
  simpa only [axialMomentum,hn,Int.cast_zero,mul_zero,add_zero] using
    stationaryField_hasDerivAt_weakForm_linked_modes α G b c hα hG m n

/-- Multiplication by the axial profile as a bounded operator on physical
L². -/
def axialProfileMultiplier (α : Cell → ℝ) (hα : Continuous α) : CellL2 →L[ℂ] CellL2 :=
  fieldEntryCLM (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0

theorem inner_axialProfileMultiplier_modes (α : Cell → ℝ) (hα : Continuous α)
    (m n : Index) :
    inner ℂ (mFourierBasis m) (axialProfileMultiplier α hα (mFourierBasis n)) =
      axialProfileCoeff α (m-n) := by
  rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
  unfold axialProfileCoeff mFourierCoeff
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα))
      0 0 (mFourierBasis n),coeFn_mFourierLp (d := Fin 3) 2 n] with x hαx hnx
  change mFourier (-m) x * axialProfileMultiplier α hα (mFourierBasis n) x =
    mFourier (-(m-n)) x * (α x : ℂ)
  rw [show axialProfileMultiplier α hα (mFourierBasis n) x =
      (α x : ℂ) * mFourierBasis n x from hαx,coe_mFourierBasis,hnx,
    show -(m-n) = -m+n by abel,mFourier_add]
  ring

/-- The weak version of the operator `D_t α + α D_t` on the fixed graph. -/
def axialProfileDerivative (α : Cell → ℝ) (hα : Continuous α) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  (formGraphGrad 0 0).adjoint.comp ((axialProfileMultiplier α hα).comp (formGraphValue 0)) +
    (formGraphValue 0).adjoint.comp ((axialProfileMultiplier α hα).comp (formGraphGrad 0 0))

private theorem inner_axialProfileDerivative_modes (α : Cell → ℝ) (hα : Continuous α)
    (m n : Index) :
    inner ℂ (fourierGraphMode m) (axialProfileDerivative α hα (fourierGraphMode n)) =
      (((axialMomentum m+axialMomentum n : ℝ) : ℂ)*axialProfileCoeff α (m-n)) := by
  have hg (r : Index) : formGraphGrad 0 0 (fourierGraphMode r) =
      (axialMomentum r : ℂ) • mFourierBasis r := by
    change (modeVector 0 r).grad 0 = _
    simp [modeVector,momentum,axialMomentum]
  simp only [axialProfileDerivative,add_apply,inner_add_right,ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  simp only [fourierGraphMode_value,hg,inner_smul_left,map_smul,inner_smul_right,Complex.conj_ofReal,
    inner_axialProfileMultiplier_modes,Complex.ofReal_add]
  ring

set_option maxHeartbeats 1200000 in
/-- The derivative of the full linked form pencil is exactly the axial
first-order form, including on vectors of infinite Fourier support. -/
theorem stationaryField_deriv_formPencil_linked (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hA : BoundedField (stationaryField α G c)) (E : ℝ) :
    deriv (fun s : ℝ => formPencil (stationaryField α G c) hA E (linkedPhase b c s)) 0 =
      axialProfileDerivative α hα := by
  let A := stationaryField α G c
  let H := formGraph 0
  let P (s : ℝ) := formPencil A hA E (linkedPhase b c s)
  have hphase : AnalyticAt ℝ (linkedPhase b c) 0 := by
    have h : AnalyticAt ℝ (fun s : ℝ => linkedPhase b c 0 + s • linkedDirection c) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    simpa only [← linkedPhase_eq_add_direction] using h
  have hP : AnalyticAt ℝ P 0 :=
    (analyticAt_formPencil A hA E (linkedPhase b c 0)).comp (f := linkedPhase b c) hphase
  let T := deriv P 0 - axialProfileDerivative α hα
  have hmodes (n : Index) : T (fourierGraphMode n) = 0 := by
    apply eq_zero_of_fourierGraphMode_tests
    intro m
    let v := fourierGraphMode m
    let u := fourierGraphMode n
    let F : (H →L[ℂ] H) →L[ℝ] ℂ :=
      ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H u)).restrictScalars ℝ
    let c₀ := (E : ℂ)*inner ℂ (formGraphValue 0 v) (formGraphValue 0 u)
    have hd := (F.hasFDerivAt.comp_hasDerivAt (0:ℝ) hP.differentiableAt.hasDerivAt).add_const c₀
    have hfun : (fun s : ℝ => (F ∘ P) s + c₀) = fun s : ℝ =>
        weakForm A (modeVector (linkedPhase b c s) m) (modeVector (linkedPhase b c s) n) := by
      funext s
      change inner ℂ v (P s u) + c₀ = _
      rw [show P s = formPencil A hA E (linkedPhase b c s) from rfl,inner_formPencil_physical,
        show v = fourierGraphMode m from rfl,show u = fourierGraphMode n from rfl,
        fourierGraphMode_shift,fourierGraphMode_shift]
      exact sub_add_cancel _ _
    rw [hfun] at hd
    have hb := stationaryField_hasDerivAt_weakForm_linked_modes α G b c hα hG m n
    have he : inner ℂ v (deriv P 0 u) =
        inner ℂ v (axialProfileDerivative α hα u) :=
      (hd.unique hb).trans (inner_axialProfileDerivative_modes α hα m n).symm
    change inner ℂ v (deriv P 0 u - axialProfileDerivative α hα u) = 0
    rw [inner_sub_right,he,sub_self]
  have hT : T = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    have hz : T.adjoint v = 0 := by
      apply eq_zero_of_fourierGraphMode_tests
      intro n
      rw [T.adjoint_inner_right,hmodes,inner_zero_left]
    rw [← T.adjoint_inner_left,hz,inner_zero_left]
    simp
  exact sub_eq_zero.mp hT

private theorem axialProfileMultiplier_isSymmetric (α : Cell → ℝ) (hα : Continuous α) :
    (axialProfileMultiplier α hα).toLinearMap.IsSymmetric := by
  intro v u
  simp only [L2.inner_def,RCLike.inner_apply']
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα))
      0 0 v,fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα))
      0 0 u] with x hv hu
  change (starRingEnd ℂ (axialProfileMultiplier α hα v x))*u x =
    (starRingEnd ℂ (v x))*axialProfileMultiplier α hα u x
  rw [show axialProfileMultiplier α hα v x = _ from hv,
    show axialProfileMultiplier α hα u x = _ from hu,map_mul,Complex.conj_ofReal]
  ring

private theorem axialProfileDerivative_isSymmetric (α : Cell → ℝ) (hα : Continuous α) :
    (axialProfileDerivative α hα).toLinearMap.IsSymmetric := by
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (axialProfileMultiplier_isSymmetric α hα)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at h ⊢
  simp only [axialProfileDerivative, map_add,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,h,ContinuousLinearMap.comp_assoc]
  exact add_comm _ _

private theorem axialGrad_eq_zero_on_axialMean {u : formGraph 0}
    (hu : passiveMeanGraph {0} 0 u = u) : formGraphGrad 0 0 u = 0 := by
  have hz := fibreChart_grad_eq_zero_on_passiveMean (k := 0) (fun _ _ => rfl) hu
    (Finset.mem_singleton.mpr rfl : (0:Fin 3) ∈ ({0} : Finset (Fin 3)))
  change formGraphGrad 0 0 (formGraphShift 0 0 u) = 0 at hz
  simpa only [formGraphGrad_shift,sub_self,Complex.ofReal_zero,zero_smul,add_zero] using hz

set_option maxHeartbeats 1200000 in
/-- The outgoing derivative row for an arbitrary axial-zero input.
The coefficient is that of the product of `α` with the whole input
and the momentum factor belongs to the tested axial label. -/
theorem stationaryField_derivative_fourierRow_from_axialZero
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hA : BoundedField (stationaryField α G c)) (E : ℝ) (m : Index)
    (u : formGraph 0) (hu : passiveMeanGraph {0} 0 u = u) :
    inner ℂ (fourierGraphMode m)
      (deriv (fun s : ℝ => formPencil (stationaryField α G c) hA E (linkedPhase b c s)) 0 u) =
        (axialMomentum m : ℂ) * mFourierCoeff (axialProfileMultiplier α hα (formGraphValue 0 u)) m := by
  rw [stationaryField_deriv_formPencil_linked α G b c hα hG hA E]
  have hg : formGraphGrad 0 0 (fourierGraphMode m) =
      (axialMomentum m : ℂ) • mFourierBasis m := by
    change (modeVector 0 m).grad 0 = _
    simp [modeVector,momentum,axialMomentum]
  simp only [axialProfileDerivative,add_apply,ContinuousLinearMap.comp_apply,
    axialGrad_eq_zero_on_axialMean hu,map_zero,add_zero]
  rw [ContinuousLinearMap.adjoint_inner_right,hg,inner_smul_left,Complex.conj_ofReal,
    ← HilbertBasis.repr_apply_apply,mFourierBasis_repr]

private def idempotentComplement {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : Module.End ℂ V) (hQ : IsIdempotentElem Q) : V →ₗ[ℂ] Q.ker :=
  (LinearMap.id - Q).codRestrict Q.ker (by
    intro u
    change Q (u-Q u) = 0
    rw [map_sub,show Q (Q u) = Q u from DFunLike.congr_fun hQ.eq u,sub_self])

private theorem couplingRank_le_of_symmetric_sectors {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (Q T : Module.End ℂ V) (hq : IsIdempotentElem Q) (hsQ : Q.IsSymmetric)
    (hsT : T.IsSymmetric)
    (hzero : ∀ x y : Q.range, inner ℂ (x : V) (T (y : V)) = 0) :
    2 * Module.finrank ℂ ((idempotentComplement Q hq).comp (T.comp Q.range.subtype)).range ≤
      Module.finrank ℂ T.range := by
  let L : V →ₗ[ℂ] Q.range := Q.codRestrict Q.range Q.mem_range_self
  let R := idempotentComplement Q hq
  let B := R.comp (T.comp Q.range.subtype)
  let C := L.comp (T.comp Q.ker.subtype)
  let D := R.comp (T.comp Q.ker.subtype)
  let J := Submodule.prodEquivOfIsCompl Q.range Q.ker
    ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hq).isCompl
  have hfix (x : Q.range) : Q (x : V) = x :=
    ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hq).mem_iff_map_id.mp x.property
  have hLD (x : Q.range) : L (T (x : V)) = 0 := by
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right]
    change inner ℂ (y : V) (Q (T (x : V))) = 0
    rw [← hsQ,hfix]
    exact hzero y x
  have hC : C = B.adjoint := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [LinearMap.adjoint_inner_right]
    change inner ℂ (x : V) (Q (T (y : V))) =
      inner ℂ (T (x : V)-Q (T (x : V))) (y : V)
    rw [← hsQ,hfix,inner_sub_left,hsQ,show Q (y : V) = 0 from y.property,
      inner_zero_right,sub_zero]
    exact (hsT _ _).symm
  have hJ (p : Q.range × Q.ker) : J (crossingBlock B B.adjoint D p) = T (J p) := by
    rw [← hC,crossingBlock_apply]
    have hB₀ : (B p.1 : V) = T (p.1 : V)-Q (T (p.1 : V)) := rfl
    have hD₀ : (D p.2 : V) = T (p.2 : V)-Q (T (p.2 : V)) := rfl
    have hC₀ : (C p.2 : V) = Q (T (p.2 : V)) := rfl
    have hL₀ : Q (T (p.1 : V)) = 0 := congrArg Subtype.val (hLD p.1)
    change (C p.2 : V) + ((B p.1 + D p.2 : Q.ker) : V) = T ((p.1 : V)+(p.2 : V))
    rw [map_add,Submodule.coe_add,hC₀,hB₀,hD₀,hL₀]
    abel
  let P := crossingBlock B B.adjoint D
  have hmap : P.range.map J.toLinearMap = T.range := by
    ext z
    constructor
    · rintro ⟨y,⟨x,rfl⟩,rfl⟩
      exact ⟨J x,(hJ x).symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := J.surjective v
      exact ⟨P x,⟨x,rfl⟩,hJ x⟩
  have hdim := J.finrank_map_eq P.range
  rw [hmap] at hdim
  exact (hermitian_crossingBlock_finrank_range_ge B D).trans_eq hdim.symm

section KernelCoupling

variable (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hGsym : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c)) (E : ℝ)

local notation "K" => LinearMap.ker (ContinuousLinearMap.toLinearMap (formPencil (stationaryField α G c) hA E (linkedPhase b c 0)))
local notation "Q" => stationaryKernelProjection α G b c hGsym hA E
local notation "T" =>
  formPencilCrossingDerivative (stationaryField α G c) hA E (linkedPhase b c 0) (linkedDirection c)

private theorem stationaryKernelProjection_symmetric :
    ∀ u v : K, inner ℂ (Q u) v = inner ℂ u (Q v) :=
  fun u v => passiveMeanGraph_inner {0} 0 (u : formGraph 0) (v : formGraph 0)

private def stationaryKernelMeanZeroPart : K →ₗ[ℂ] (Q).ker :=
  idempotentComplement Q (stationaryKernelProjection_isIdempotent α G b c hGsym hA E)

/-- The derivative coupling from the axial-zero weak kernel to the
axial-mean-zero weak kernel. -/
def stationaryCrossingCoupling : (Q).range →ₗ[ℂ] (Q).ker :=
  (stationaryKernelMeanZeroPart α G b c hGsym hA E).comp ((T).toLinearMap.comp (Q).range.subtype)

private theorem stationaryCrossingDerivative_eq
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j) :
    T = kernelCompression (formPencil (stationaryField α G c) hA E (linkedPhase b c 0))
      (axialProfileDerivative α hα) := by
  unfold formPencilCrossingDerivative
  simp_rw [← linkedPhase_eq_add_direction b c]
  rw [stationaryField_deriv_formPencil_linked α G b c hα hG hA E]

private theorem axialGrad_eq_zero_on_stationaryZeroSector (u : (Q).range) :
    formGraphGrad 0 0 (u.1 : formGraph 0) = 0 := by
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem _).2
    (stationaryKernelProjection_isIdempotent α G b c hGsym hA E)
  have hfix := hproj.mem_iff_map_id.mp u.property
  have hu : passiveMeanGraph {0} 0 (u.1 : formGraph 0) = (u.1 : formGraph 0) :=
    congrArg Subtype.val hfix
  exact axialGrad_eq_zero_on_axialMean hu

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Class 43 rank obstruction with the literal stationary axial
coupling. The splitting and block representation are consequences of
the material geometry. -/
theorem stationaryCrossing_rank_bound
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (stationaryField α G c) a) :
    2 * Module.finrank ℂ (stationaryCrossingCoupling α G b c hGsym hA E).range +
      minimumFibreMultiplicity (stationaryField α G c) hA E ≤ Module.finrank ℂ K := by
  let nh : NormedAddCommGroup K := Submodule.normedAddCommGroup K
  let ip : InnerProductSpace ℂ K := Submodule.innerProductSpace K
  have hfin : FiniteDimensional ℂ K :=
    (formPencil_finite_ker_closed_range (stationaryField α G c) hA a ha hell E (linkedPhase b c 0)).1
  have hQ := stationaryKernelProjection_symmetric α G b c hGsym hA E
  have hT : ∀ u v : K, inner ℂ (T u) v = inner ℂ u (T v) := by
    intro u v
    rw [stationaryCrossingDerivative_eq α G b c hA E hα hG]
    rw [← inner_conj_symm,inner_kernelCompression,inner_kernelCompression,inner_conj_symm]
    exact axialProfileDerivative_isSymmetric α hα _ _
  have hzero (y x : (Q).range) : inner ℂ (y : K) (T (x : K)) = 0 := by
    rw [stationaryCrossingDerivative_eq α G b c hA E hα hG,inner_kernelCompression]
    simp only [axialProfileDerivative,add_apply,inner_add_right,ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
      axialGrad_eq_zero_on_stationaryZeroSector α G b c hGsym hA E y,
      axialGrad_eq_zero_on_stationaryZeroSector α G b c hGsym hA E x,
      map_zero,inner_zero_left,inner_zero_right,add_zero]
  have hlow : 2 * Module.finrank ℂ (stationaryCrossingCoupling α G b c hGsym hA E).range ≤
      Module.finrank ℂ (T).range :=
    @couplingRank_le_of_symmetric_sectors K nh ip hfin Q (T).toLinearMap
      (stationaryKernelProjection_isIdempotent α G b c hGsym hA E) hQ hT hzero
  have hupper := crossing_rank_bound_at_minimumMultiplicity
    (stationaryField α G c) hA (stationaryField_symmetric α G c hGsym) a ha hell E
    (linkedPhase b c 0) (linkedDirection c)
  omega

end KernelCoupling

end PeriodicAcoustic.Class43
