import PeriodicAcoustic.Class37TransverseCoordinateThinBand
import PeriodicAcoustic.AxialOpticalChart

/-! Independent optical coordinates for two positive diagonal
transverse conductivities, with their literal normalized reference. -/

noncomputable section

open MeasureTheory Topology UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

private theorem periodic_displacement (F : ℝ → ℝ) (hF : ∀ t, F (t+1) = F t+1) :
    Function.Periodic (fun t => F t-t) 1 := by
  intro t
  change F (t+1)-(t+1) = F t-t
  rw [hF]
  ring

private def independentDisplacement (F : Fin 2 → ℝ → ℝ) (hF : ∀ j t, F j (t+1) = F j t+1)
    (j : Fin 2) (y : TransverseCell) : ℝ := (periodic_displacement (F j) (hF j)).lift (y j)

private theorem independentDisplacement_lift (F : Fin 2 → ℝ → ℝ) (hF : ∀ j t, F j (t+1) = F j t+1)
    (y : TransversePhase) (j : Fin 2) :
    transverseDisplacementLift (independentDisplacement F hF) y j = F j (y j) := by
  simp only [transverseDisplacementLift,independentDisplacement,transverseTorusProjection,Function.Periodic.lift_coe]
  ring

private theorem independentDisplacement_smooth (F : Fin 2 → ℝ → ℝ) (hF : ∀ j t, F j (t+1) = F j t+1)
    (hs : ∀ j, ContDiff ℝ ∞ (F j)) (j : Fin 2) :
    ContDiff ℝ ∞ (independentDisplacement F hF j ∘ transverseTorusProjection) := by
  change ContDiff ℝ ∞ (fun y : TransversePhase => (periodic_displacement (F j) (hF j)).lift ((y j : ℝ) : UnitAddCircle))
  simp only [Function.Periodic.lift_coe]
  exact ((hs j).comp (contDiff_apply ℝ ℝ j)).sub (contDiff_apply ℝ ℝ j)

private theorem independentDisplacement_matrix (F J : Fin 2 → ℝ → ℝ)
    (hF : ∀ j t, F j (t+1) = F j t+1) (hd : ∀ j t, HasDerivAt (F j) (J j t) t) (y : TransversePhase) :
    transverseDisplacementMatrix (independentDisplacement F hF) (transverseTorusProjection y) =
      Matrix.diagonal (fun j => J j (y j)) := by
  ext i j
  by_cases h : i = j
  · subst j
    have he : (fun t : ℝ => independentDisplacement F hF i (transverseTorusProjection y+Pi.single i (t : UnitAddCircle))) =
        fun t => F i (y i+t)-(y i+t) := by
      funext t
      simp only [independentDisplacement,Pi.add_apply,transverseTorusProjection,Pi.single_eq_same,
        ← AddCircle.coe_add,Function.Periodic.lift_coe]
    have hder := (HasDerivAt.comp_const_add (y i) 0 (by simpa only [add_zero] using hd i (y i))).sub
      ((hasDerivAt_id (0 : ℝ)).const_add (y i))
    change HasDerivAt (fun t => F i (y i+t)-(y i+t)) (J i (y i)-1) 0 at hder
    rw [transverseDisplacementMatrix,Matrix.diagonal_apply,ite_eq_left rfl,ite_eq_left rfl,he,hder.deriv]
    ring
  · have he : (fun t : ℝ => independentDisplacement F hF i (transverseTorusProjection y+Pi.single j (t : UnitAddCircle))) =
        fun _ => independentDisplacement F hF i (transverseTorusProjection y) := by
      funext t
      simp only [independentDisplacement,Pi.add_apply,Pi.single_eq_of_ne h,add_zero]
    simp only [transverseDisplacementMatrix,Matrix.diagonal_apply,ite_eq_right h,he,deriv_const,add_zero]

/-- The material matrix of two independent circle profiles. -/
def independentTransverseConductivity (a : Fin 2 → UnitAddCircle → ℝ) (y : TransverseCell) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun j => a j (y j))

/-- Independent positive profiles admit a product chart with constant
transverse principal matrix and an explicit positive quadratic floor. -/
theorem exists_independent_transverseOpticalCharts (a : Fin 2 → UnitAddCircle → ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => a j (t : UnitAddCircle))) (hpos : ∀ j t, 0 < a j t) :
    let G := independentTransverseConductivity a
    ∃ (η ζ : Fin 2 → TransverseCell → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ),
      (∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) ∧
      (∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) ∧
      Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) ∧
      Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) ∧
      (∀ i j, Continuous fun y => G y i j) ∧ (∀ y i j, G y i j = G y j i) ∧
      (∀ y (v : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(v i*v j)) ∧
      (∀ i j, M i j = M j i) ∧ 0 < γ ∧
      (∀ v : TransversePhase, γ*(v 0^2+v 1^2) ≤ transverseQuadratic M v) ∧
      (∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
        transverseDisplacementMatrix η y j r) = M i j) := by
  dsimp only
  let A (j : Fin 2) (t : ℝ) := a j (t : UnitAddCircle)
  have hAc (j : Fin 2) : Continuous (a j) := by
    have hq : IsQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
    exact hq.continuous_iff.mpr (ha j).continuous
  have hAper (j : Fin 2) : Function.Periodic (A j) 1 := by
    intro t
    change a j (((t+1 : ℝ) : UnitAddCircle)) = _
    have hOne : ((1 : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1,by norm_num⟩
    rw [AddCircle.coe_add,hOne,add_zero]
  let c : ℝ → ℝ := fun _ => 1
  let J j := opticalJacobian (A j) c
  let L j := opticalLength (A j) c
  let C (j : Fin 2) : AxialOpticalChart (J j) := axialOpticalChart _ _ (ha j) contDiff_const
    (fun _ => hpos j _) (fun _ => zero_lt_one) (hAper j) (fun _ => rfl)
  let F : Fin 2 → ℝ → ℝ := fun j => (C j).map
  let K : Fin 2 → ℝ → ℝ := fun j => (C j).map.symm
  have hF (j : Fin 2) (t : ℝ) : F j (t+1) = F j t+1 := by simpa only [Int.cast_one] using (C j).forward_add_int t 1
  have hK (j : Fin 2) (t : ℝ) : K j (t+1) = K j t+1 := by simpa only [Int.cast_one] using (C j).inverse_add_int t 1
  let η := independentDisplacement F hF
  let ζ := independentDisplacement K hK
  have hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) := by
    intro y
    funext j
    rw [independentDisplacement_lift,independentDisplacement_lift]
    exact (C j).map.symm_apply_apply (y j)
  have hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) := by
    intro y
    funext j
    rw [independentDisplacement_lift,independentDisplacement_lift]
    exact (C j).map.apply_symm_apply (y j)
  let G := independentTransverseConductivity a
  let m (j : Fin 2) := 1/(L j)^2
  let M := Matrix.diagonal m
  have hmp (j : Fin 2) : 0 < m j := by
    have hL : 0 < L j := opticalLength_pos _ _ (ha j).continuous continuous_const (fun _ => hpos j _) (fun _ => zero_lt_one)
    dsimp only [m]
    positivity
  let γ := min (m 0) (m 1)
  have hγ : 0 < γ := lt_min (hmp 0) (hmp 1)
  have hGc (i j : Fin 2) : Continuous fun y => G y i j := by
    by_cases h : i = j
    · subst j
      simpa [G,independentTransverseConductivity,Matrix.diagonal_apply,Function.comp_def] using (hAc i).comp (continuous_apply i)
    · simpa [G,independentTransverseConductivity,Matrix.diagonal_apply,h] using
        (continuous_const : Continuous (fun _ : TransverseCell => (0 : ℝ)))
  have hGsym (y : TransverseCell) (i j : Fin 2) : G y i j = G y j i := by
    by_cases h : i = j <;> simp [G,independentTransverseConductivity,h,eq_comm]
  have hG₀ (y : TransverseCell) (v : TransversePhase) : 0 ≤ ∑ i, ∑ j, G y i j*(v i*v j) := by
    simp only [G,independentTransverseConductivity,Matrix.diagonal_apply,Fin.sum_univ_two,
      ite_true,show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_mul,add_zero,zero_add]
    exact add_nonneg (mul_nonneg (hpos 0 _).le (mul_self_nonneg _)) (mul_nonneg (hpos 1 _).le (mul_self_nonneg _))
  have hMsym (i j : Fin 2) : M i j = M j i := by
    by_cases h : i = j <;> simp [M,h,eq_comm]
  have hell (v : TransversePhase) : γ*(v 0^2+v 1^2) ≤ transverseQuadratic M v := by
    simp only [transverseQuadratic,M,Matrix.diagonal_apply,Fin.sum_univ_two,ite_true,
      show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_mul,add_zero,zero_add,
      ← pow_two,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hD (y : TransversePhase) : transverseDisplacementMatrix η (transverseTorusProjection y) =
      Matrix.diagonal (fun j => J j (y j)) := independentDisplacement_matrix F J hF (fun j => (C j).deriv) y
  have hsurj : Function.Surjective transverseTorusProjection := by
    intro y
    obtain ⟨x,hx⟩ := torusProjection_quotient.surjective (Fin.cases 0 y)
    exact ⟨fun j => x j.succ,funext fun j => congrFun hx j.succ⟩
  have hG (y : TransverseCell) (i j : Fin 2) :
      (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r * transverseDisplacementMatrix η y j r) = M i j := by
    obtain ⟨z,rfl⟩ := hsurj y
    rw [hD z]
    have hBal (k : Fin 2) : J k (z k) * a k ((z k : ℝ) : UnitAddCircle) * J k (z k) = m k := by
      calc
        _ = A k (z k)*(J k (z k))^2 := by dsimp only [A]; ring
        _ = _ := opticalJacobian_balance _ _ _ (hpos k _) zero_lt_one
    fin_cases i <;> fin_cases j <;> simp [G,independentTransverseConductivity,M,Matrix.diagonal_apply,
      transverseTorusProjection,hBal]
  exact ⟨η,ζ,M,γ,independentDisplacement_smooth F hF (fun j => (C j).forward_smooth),
    independentDisplacement_smooth K hK (fun j => (C j).inverse_smooth),hl,hr,hGc,hGsym,hG₀,hMsym,hγ,hell,hG⟩

/-- Independent positive smooth profiles satisfy the all-energy uniform
transverse thin-band condition, by the literal normalized optical charts. -/
theorem uniformTransverseThinBand_of_independent_optical (a : Fin 2 → UnitAddCircle → ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => a j (t : UnitAddCircle))) (hpos : ∀ j t, 0 < a j t) :
    UniformTransverseThinBand (independentTransverseConductivity a) := by
  obtain ⟨η,ζ,M,γ,hη,hζ,hl,hr,hGc,hGsym,hG₀,hMsym,hγ,hell,hG⟩ :=
    exists_independent_transverseOpticalCharts a ha hpos
  exact uniformTransverseThinBand_of_product_chart η ζ hη hζ hl hr _ hGc hGsym hG₀ M hMsym hγ hell hG

end PeriodicAcoustic.Class37
