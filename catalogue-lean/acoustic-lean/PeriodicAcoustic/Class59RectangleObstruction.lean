import PeriodicAcoustic.Class59ResonantComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The literal 17-by-2 rectangle is in one low-energy resonant
component, and the plane-wave path trial has a strictly negative
scalar quotient at the stated angle. -/

namespace PeriodicAcoustic.Class59

def rectangleMode (a b : ℤ) : TransverseMode := ![a,b]

theorem highTransverse_of_e_le_diskWidth (β : TransversePhase) (e : ℝ)
    (he : e ≤ (diskWidth : ℝ)) (m : TransverseMode) :
    highTransverse β e m := by
  unfold highTransverse freeTransverseEnergy transverseRadiusSq
  exact (sub_nonpos.mpr he).trans (by positivity)

private theorem rectangleHorizontal_resonant (β : TransversePhase)
    (hβ : β 0 ∈ Set.Icc (0 : ℝ) 1) (a b : ℤ) (ha : -8 ≤ a ∧ a < 8) :
    resonantEdge β (rectangleMode a b) (rectangleMode (a+1) b) 0 := by
  refine ⟨Or.inl ?_,?_⟩
  · funext j
    fin_cases j <;> simp [rectangleMode,resonantShift]
  · have ha₁ : (-8 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha₂ : (a : ℝ) < 8 := by exact_mod_cast ha.2
    have h : freeTransverseEnergy β (rectangleMode (a+1) b) -
        freeTransverseEnergy β (rectangleMode a b) = 2*((a : ℝ)+β 0)+1 := by
      simp [freeTransverseEnergy,transverseRadiusSq,transverseMomentum,rectangleMode]
      ring
    rw [h]
    change |2*((a : ℝ)+β 0)+1| < ((540 : ℚ) : ℝ)
    norm_num
    exact abs_lt.mpr ⟨by linarith [hβ.1],by linarith [hβ.2]⟩

private theorem rectangleVertical_resonant (β : TransversePhase)
    (hβ : β 1 ∈ Set.Icc (0 : ℝ) 1) (a : ℤ) :
    resonantEdge β (rectangleMode a 0) (rectangleMode a 1) 4 := by
  refine ⟨Or.inl ?_,?_⟩
  · funext j
    fin_cases j <;> simp [rectangleMode,resonantShift]
  · have h : freeTransverseEnergy β (rectangleMode a 1) -
        freeTransverseEnergy β (rectangleMode a 0) = 2*(β 1)+1 := by
      simp [freeTransverseEnergy,transverseRadiusSq,transverseMomentum,rectangleMode]
      ring
    rw [h]
    change |2*(β 1)+1| < ((750 : ℚ) : ℝ)
    norm_num
    exact abs_lt.mpr ⟨by linarith [hβ.1],by linarith [hβ.2]⟩

/-- The original 17-by-2 witness rectangle belongs to one component
for all phases in the normalized fundamental cell and all e ≤ D. -/
theorem rectangle_highResonantComponent (β : TransversePhase) (e : ℝ)
    (he : e ≤ (diskWidth : ℝ)) (hβ : ∀ j, β j ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℤ) (ha : -8 ≤ a ∧ a ≤ 8) (hb : b = 0 ∨ b = 1) :
    highResonantComponent β e (rectangleMode (-8) 0) (rectangleMode a b) := by
  have hHigh := highTransverse_of_e_le_diskWidth β e he
  have hPath (j : ℕ) (hj : j ≤ 16) :
      highResonantComponent β e (rectangleMode (-8) 0) (rectangleMode (-8+(j : ℤ)) 0) := by
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      have h₁ := ih (by omega)
      have h₂ := rectangleHorizontal_resonant β (hβ 0) (-8+(j : ℤ)) 0 (by omega)
      have h := Relation.ReflTransGen.tail h₁
        (show highResonantNeighbor β e (rectangleMode (-8+(j : ℤ)) 0)
          (rectangleMode (-8+(j : ℤ)+1) 0) from ⟨hHigh _,hHigh _,0,h₂⟩)
      simpa only [highResonantComponent,Nat.cast_succ,add_assoc] using h
  let j : ℕ := (a+8).toNat
  have hj : j ≤ 16 := by dsimp only [j]; omega
  have hEq : -8+(j : ℤ) = a := by dsimp only [j]; omega
  have hRoot := hPath j hj
  rw [hEq] at hRoot
  rcases hb with rfl | rfl
  · exact hRoot
  · exact Relation.ReflTransGen.tail hRoot
      (show highResonantNeighbor β e (rectangleMode a 0) (rectangleMode a 1) from
        ⟨hHigh _,hHigh _,4,rectangleVertical_resonant β (hβ 1) a⟩)

private theorem freeEnergy_sub_lattice (β : TransversePhase) (m k : TransverseMode) :
    freeTransverseEnergy β (m-k) =
      freeTransverseEnergy (fun i => β i-(k i : ℝ)) m := by
  unfold freeTransverseEnergy
  congr 1
  funext i
  simp only [transverseMomentum,Pi.sub_apply,Int.cast_sub]
  ring

theorem highResonantComponent_sub_lattice (β : TransversePhase) (e : ℝ)
    (k : TransverseMode) {m n : TransverseMode}
    (h : highResonantComponent (fun i => β i-(k i : ℝ)) e m n) :
    highResonantComponent β e (m-k) (n-k) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hEdge hInv =>
    obtain ⟨hx,hy,i,hShift,hDet⟩ := hEdge
    apply Relation.ReflTransGen.tail hInv
    refine ⟨?_,?_,i,?_,?_⟩
    · unfold highTransverse at hx ⊢
      rwa [freeEnergy_sub_lattice]
    · unfold highTransverse at hy ⊢
      rwa [freeEnergy_sub_lattice]
    · rcases hShift with hAdd | hSub
      · left
        rw [hAdd]
        abel
      · right
        rw [hSub]
        abel
    · rwa [freeEnergy_sub_lattice,freeEnergy_sub_lattice]

/-- For arbitrary normalized transverse phase, subtract its coordinatewise
integer part from the source labels. The translated 17-by-2 rectangle
then belongs to one resonant component. -/
theorem rectangleTranslated_highResonantComponent (β : TransversePhase) (e : ℝ)
    (he : e ≤ (diskWidth : ℝ)) (a b : ℤ) (ha : -8 ≤ a ∧ a ≤ 8) (hb : b = 0 ∨ b = 1) :
    let k : TransverseMode := fun i => ⌊β i⌋
    highResonantComponent β e (rectangleMode (-8) 0-k) (rectangleMode a b-k) := by
  let k : TransverseMode := fun i => ⌊β i⌋
  apply highResonantComponent_sub_lattice β e k
  apply rectangle_highResonantComponent _ e he _ a b ha hb
  intro i
  exact ⟨sub_nonneg.mpr (Int.floor_le (β i)),by dsimp only [k]; linarith [Int.lt_floor_add_one (β i)]⟩

/-- The literal path quotient is negative, via the exact triple-angle
identity at π/18 and the exact square of cos(π/6). -/
theorem rectangleTrialQuotient_neg :
    -(7/100 : ℝ)+(18/5)*(1-Real.cos (Real.pi/18)) < 0 := by
  let x := Real.cos (Real.pi/18)
  have hx : (1/2 : ℝ) ≤ x := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hTrip : Real.cos (Real.pi/6) = 4*x^3-3*x := by
    rw [show Real.pi/6 = 3*(Real.pi/18) by ring,Real.cos_three_mul]
  have hCos : (6/7 : ℝ) < Real.cos (Real.pi/6) := by
    by_contra! h
    have hC : 0 ≤ Real.cos (Real.pi/6) := by rw [Real.cos_pi_div_six]; positivity
    have hs := (sq_le_sq₀ hC (by norm_num : (0:ℝ) ≤ 6/7)).mpr h
    nlinarith only [hs,Real.sq_cos_pi_div_six]
  have hLower : (353/360 : ℝ) < x := by
    by_contra! h
    let c : ℝ := 353/360
    have hs := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith only [hx] : 0 ≤ x)).mpr hx
    have hFactor : 0 ≤ 4*(c^2+c*x+x^2)-3 := by
      dsimp only [c]
      nlinarith only [hx,hs]
    have hprod := mul_nonneg (sub_nonneg.mpr (show x ≤ c from h)) hFactor
    dsimp only [c] at hprod
    nlinarith only [hprod,hCos,hTrip]
  change -(7/100 : ℝ)+(18/5)*(1-x) < 0
  linarith only [hLower]

end PeriodicAcoustic.Class59
