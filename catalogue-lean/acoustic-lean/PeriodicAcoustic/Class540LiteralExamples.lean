import PeriodicAcoustic.AntiperiodicProfile
import PeriodicAcoustic.Class540PeriodicLower

/-! Literal material examples for the Class 540 half-period comparison.
The upper comparison depends only on the prescribed axial entry. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus

namespace PeriodicAcoustic.Class540

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The block extension that makes a two-dimensional field transverse. -/
def transverseBlock (G : Cell → Fin 2 → Fin 2 → ℝ) : Field :=
  fun x i j => Fin.cases 0 (fun l => Fin.cases 0 (G x l) j) i

@[simp] theorem transverseBlock_zero_left (G : Cell → Fin 2 → Fin 2 → ℝ)
    (x : Cell) (j : Fin 3) : transverseBlock G x 0 j = 0 := rfl

@[simp] theorem transverseBlock_zero_right (G : Cell → Fin 2 → Fin 2 → ℝ)
    (x : Cell) (i : Fin 3) : transverseBlock G x i 0 = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem transverseBlock_succ (G : Cell → Fin 2 → Fin 2 → ℝ)
    (x : Cell) (i j : Fin 2) : transverseBlock G x i.succ j.succ = G x i j := rfl

private def transverseFloor (ε : ℝ) : Field :=
  fun _ i j => if i=j then if i=0 then 0 else ε else 0

private def outerField (u : Cell → Fin 3 → ℝ) : Field :=
  fun x i j => u x i*u x j

/-- The class lower field, a transverse ellipticity floor, and two
independently nonnegative updates. -/
def mixedComparisonField (ε δ : ℝ) (u : Cell → Fin 3 → ℝ)
    (G : Cell → Fin 2 → Fin 2 → ℝ) : Field :=
  fun x i j => lowerComparisonField ε δ x i j+transverseFloor ε x i j+
    outerField u x i j+transverseBlock G x i j

private theorem diagonal_quadratic (d : Fin 3 → ℝ) (z : Fin 3 → ℝ) :
    (∑ i, ∑ j, (if i=j then d i else 0)*(z i*z j)) = ∑ i, d i*z i^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem outer_quadratic (u : Cell → Fin 3 → ℝ) (x : Cell) (z : Fin 3 → ℝ) :
    (∑ i, ∑ j, outerField u x i j*(z i*z j)) = (∑ i, u x i*z i)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold outerField; ring

private theorem transverse_quadratic (G : Cell → Fin 2 → Fin 2 → ℝ) (x : Cell) (z : Fin 3 → ℝ) :
    (∑ i, ∑ j, transverseBlock G x i j*(z i*z j)) =
      ∑ i : Fin 2, ∑ j : Fin 2, G x i j*(z i.succ*z j.succ) := by
  rw [Fin.sum_univ_succ]
  simp only [transverseBlock_zero_left,zero_mul,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp

theorem mixedComparisonField_symmetric (ε δ : ℝ) (u : Cell → Fin 3 → ℝ)
    (G : Cell → Fin 2 → Fin 2 → ℝ) (hG : ∀ x i j, G x i j = G x j i) :
    ∀ x i j, mixedComparisonField ε δ u G x i j = mixedComparisonField ε δ u G x j i := by
  intro x i j
  have hs : transverseBlock G x i j = transverseBlock G x j i := by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp
    · refine Fin.cases ?_ (fun m => ?_) j
      · simp
      · simp only [transverseBlock_succ,hG]
  unfold mixedComparisonField outerField
  by_cases h : i=j
  · subst j
    rfl
  · simp only [lowerComparisonField,transverseFloor,h,Ne.symm h,↓reduceIte,hs,
      mul_comm (u x i) (u x j)]

/-- The lower comparison is a sum of a nonnegative diagonal, a square,
and the nonnegative transverse quadratic form. -/
theorem mixedComparisonField_lower {ε δ : ℝ} (hε : 0 ≤ ε)
    (u : Cell → Fin 3 → ℝ) (G : Cell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ x (v : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G x i j*(v i*v j)) :
    RealElliptic (affineField (mixedComparisonField ε δ u G) (lowerComparisonField ε δ) (-1)) 0 := by
  intro x z
  have he (i j : Fin 3) :
      affineField (mixedComparisonField ε δ u G) (lowerComparisonField ε δ) (-1) x i j =
        transverseFloor ε x i j+outerField u x i j+transverseBlock G x i j := by
    unfold affineField mixedComparisonField
    ring
  simp_rw [he,add_mul,Finset.sum_add_distrib,outer_quadratic,transverse_quadratic,zero_mul]
  have hd : 0 ≤ ∑ i, ∑ j, transverseFloor ε x i j*(z i*z j) := by
    unfold transverseFloor
    rw [diagonal_quadratic]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by split <;> positivity) (sq_nonneg _)
  exact add_nonneg (add_nonneg hd (sq_nonneg _)) (hG x (fun i => z i.succ))

/-- Adding the transverse floor makes the literal example uniformly elliptic
with floor at least `ε`. -/
theorem mixedComparisonField_elliptic {ε δ : ℝ}
    (hδ : 0 ≤ δ) (u : Cell → Fin 3 → ℝ) (G : Cell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ x (v : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G x i j*(v i*v j)) :
    RealElliptic (mixedComparisonField ε δ u G) ε := by
  intro x z
  have he (i j : Fin 3) :
      lowerComparisonField ε δ x i j+transverseFloor ε x i j =
        if i=j then lowerComparisonWeight ε δ x i+(if i=0 then 0 else ε) else 0 := by
    by_cases h : i=j <;> simp [lowerComparisonField,transverseFloor,h]
  simp_rw [mixedComparisonField,he,add_mul,Finset.sum_add_distrib,diagonal_quadratic,
    outer_quadratic,transverse_quadratic]
  rw [Finset.mul_sum]
  have hfloor (i : Fin 3) : ε ≤ lowerComparisonWeight ε δ x i+(if i=0 then 0 else ε) := by
    by_cases h : i=0
    · subst i
      simp only [lowerComparisonWeight,↓reduceIte,add_zero,lowerAxialConductivity]
      exact le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg hδ (sq_nonneg _))))
    · simp only [lowerComparisonWeight,h,↓reduceIte]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hbase := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    mul_le_mul_of_nonneg_right (hfloor i) (sq_nonneg (z i))
  exact (hbase.trans (le_add_of_nonneg_right (sq_nonneg _))).trans
    (le_add_of_nonneg_right (hG x (fun i => z i.succ)))

private theorem boundedField_add (A B : Field) (hA : BoundedField A) (hB : BoundedField B) :
    BoundedField (fun x i j => A x i j+B x i j) := by
  have he : affineField A B 1 = fun x i j => A x i j+B x i j := by
    funext x i j
    simp [affineField]
  rw [← he]
  exact affineField_bounded A B hA hB 1

private theorem transverseFloor_bounded (ε : ℝ) : BoundedField (transverseFloor ε) := by
  constructor
  · intro i j
    exact aestronglyMeasurable_const
  · refine ⟨|ε|,fun i j => Eventually.of_forall fun x => ?_⟩
    by_cases hij : i=j
    · subst j
      by_cases hi : i=0 <;> simp [transverseFloor,hi]
    · simp [transverseFloor,hij]

private theorem outerField_bounded {u : Cell → Fin 3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, AEStronglyMeasurable (fun x => u x i) (volume : Measure Cell))
    (hb : ∀ i, ∀ᵐ x ∂(volume : Measure Cell), |u x i| ≤ M) : BoundedField (outerField u) := by
  constructor
  · intro i j
    exact (hm i).mul (hm j)
  · refine ⟨M*M,fun i j => ?_⟩
    filter_upwards [hb i,hb j] with x hi hj
    change |u x i*u x j| ≤ M*M
    rw [abs_mul]
    exact mul_le_mul hi hj (abs_nonneg _) hM

private theorem transverseBlock_bounded {G : Cell → Fin 2 → Fin 2 → ℝ} {N : ℝ}
    (hN : 0 ≤ N)
    (hm : ∀ i j, AEStronglyMeasurable (fun x => G x i j) (volume : Measure Cell))
    (hb : ∀ i j, ∀ᵐ x ∂(volume : Measure Cell), |G x i j| ≤ N) :
    BoundedField (transverseBlock G) := by
  constructor
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · exact aestronglyMeasurable_const
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact aestronglyMeasurable_const
      · exact hm i j
  · refine ⟨N,fun i j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Eventually.of_forall (fun _ => by simp [hN])
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact Eventually.of_forall (fun _ => by simp [hN])
      · exact hb i j

theorem mixedComparisonField_bounded {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    {u : Cell → Fin 3 → ℝ} {G : Cell → Fin 2 → Fin 2 → ℝ} {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hum : ∀ i, AEStronglyMeasurable (fun x => u x i) (volume : Measure Cell))
    (hub : ∀ i, ∀ᵐ x ∂(volume : Measure Cell), |u x i| ≤ M)
    (hGm : ∀ i j, AEStronglyMeasurable (fun x => G x i j) (volume : Measure Cell))
    (hGb : ∀ i j, ∀ᵐ x ∂(volume : Measure Cell), |G x i j| ≤ N) :
    BoundedField (mixedComparisonField ε δ u G) :=
  boundedField_add _ _
    (boundedField_add _ _
      (boundedField_add _ _ (lowerComparisonField_bounded hε hδ) (transverseFloor_bounded ε))
      (outerField_bounded hM hum hub))
    (transverseBlock_bounded hN hGm hGb)

/-- The first sine character on the circle, normalized to frequency one. -/
def axialSine (z : UnitAddCircle) : ℝ := (fourier (1 : ℤ) z).im

theorem axialSine_coe (t : ℝ) :
    axialSine (t : UnitAddCircle) = Real.sin (2*Real.pi*t) := by
  rw [axialSine,fourier_coe_apply]
  norm_num [Complex.exp_im,Complex.mul_re,Complex.mul_im]

theorem axialSine_continuous : Continuous axialSine :=
  Complex.continuous_im.comp (fourier (1 : ℤ)).continuous

theorem abs_axialSine_le_one (z : UnitAddCircle) : |axialSine z| ≤ 1 :=
  (Complex.abs_im_le_norm (fourier (1 : ℤ) z)).trans_eq (by
    rw [fourier_apply,Circle.norm_coe])

private def literalMixedVector (v : Cell → Fin 2 → ℝ) (x : Cell) : Fin 3 → ℝ :=
  Fin.cons (Real.sqrt (2/3)*axialSine (x 0)) (v x)

/-- The literal mixed example of Class 540, with arbitrary transverse
components of the outer product and an arbitrary transverse block. -/
def literalMixedField (ε δ : ℝ) (v : Cell → Fin 2 → ℝ)
    (G : Cell → Fin 2 → Fin 2 → ℝ) : Field :=
  mixedComparisonField ε δ (literalMixedVector v) G

theorem literalMixedField_symmetric (ε δ : ℝ) (v : Cell → Fin 2 → ℝ)
    (G : Cell → Fin 2 → Fin 2 → ℝ) (hG : ∀ x i j, G x i j=G x j i) :
    ∀ x i j, literalMixedField ε δ v G x i j=literalMixedField ε δ v G x j i :=
  mixedComparisonField_symmetric ε δ (literalMixedVector v) G hG

theorem literalMixedField_lower {ε δ : ℝ} (hε : 0 ≤ ε)
    (v : Cell → Fin 2 → ℝ) (G : Cell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ x (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G x i j*(z i*z j)) :
    RealElliptic (affineField (literalMixedField ε δ v G) (lowerComparisonField ε δ) (-1)) 0 :=
  mixedComparisonField_lower hε (literalMixedVector v) G hG

theorem literalMixedField_elliptic {ε δ : ℝ} (hδ : 0 ≤ δ)
    (v : Cell → Fin 2 → ℝ) (G : Cell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ x (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G x i j*(z i*z j)) :
    RealElliptic (literalMixedField ε δ v G) ε :=
  mixedComparisonField_elliptic hδ (literalMixedVector v) G hG

theorem literalMixedField_bounded {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    {v : Cell → Fin 2 → ℝ} {G : Cell → Fin 2 → Fin 2 → ℝ} {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hvm : ∀ i, AEStronglyMeasurable (fun x => v x i) (volume : Measure Cell))
    (hvb : ∀ i, ∀ᵐ x ∂(volume : Measure Cell), |v x i| ≤ M)
    (hGm : ∀ i j, AEStronglyMeasurable (fun x => G x i j) (volume : Measure Cell))
    (hGb : ∀ i j, ∀ᵐ x ∂(volume : Measure Cell), |G x i j| ≤ N) :
    BoundedField (literalMixedField ε δ v G) := by
  apply mixedComparisonField_bounded hε hδ (M := M+1) (by positivity) hN _ _ hGm hGb
  · intro i
    refine Fin.cases ?_ (fun j => hvm j) i
    exact (continuous_const.mul (axialSine_continuous.comp
      (continuous_apply (0 : Fin 3)))).aestronglyMeasurable
  · intro i
    refine Fin.cases ?_ (fun j => (hvb j).mono fun x hx => hx.trans (by linarith)) i
    exact Eventually.of_forall fun x => by
      change |Real.sqrt (2/3)*axialSine (x 0)| ≤ M+1
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have h : Real.sqrt (2/3 : ℝ) ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (2/3 : ℝ) ≤ 1)
      exact (mul_le_mul h (abs_axialSine_le_one (x 0)) (abs_nonneg _) zero_le_one).trans
        (by linarith)

private theorem cubeRepresentative_zero_eq (x : Cell) :
    cubeRepresentative x 0 = ((AddCircle.equivIoc (1 : ℝ) 0 (x 0)).val) := rfl

private theorem lowerAxialConductivity_cube_eq (ε δ t : ℝ) (x : Cell)
    (hx : x 0 = (t : UnitAddCircle)) :
    lowerAxialConductivity ε δ (cubeRepresentative x 0) = lowerAxialConductivity ε δ t := by
  rw [cubeRepresentative_zero_eq,hx]
  have h := congrArg (lowerAxialConductivity_periodic ε δ).lift
    (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0) (y := (t : UnitAddCircle)))
  simpa only [Function.Periodic.lift_coe] using h

private theorem literalMixedField_axial (ε δ t : ℝ) (v : Cell → Fin 2 → ℝ)
    (G : Cell → Fin 2 → Fin 2 → ℝ) (x : Cell) (hx : x 0=(t : UnitAddCircle)) :
    literalMixedField ε δ v G x 0 0 =
      lowerAxialConductivity ε δ t+(2/3)*Real.sin (2*Real.pi*t)^2 := by
  simp only [literalMixedField,mixedComparisonField,lowerComparisonField,lowerComparisonWeight,
    ↓reduceIte,transverseFloor,add_zero,outerField,literalMixedVector,Fin.cons_zero,
    transverseBlock_zero_left,hx,axialSine_coe]
  rw [lowerAxialConductivity_cube_eq ε δ t x hx]
  have hs : Real.sqrt (2/3 : ℝ)^2 = 2/3 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sin (2*Real.pi*t))^2 * hs

/-- The transverse block and arbitrarily large mixed entries do not change
the exact averaged axial cost. -/
theorem literalMixedField_axialAverage (ε δ t : ℝ) (v : Cell → Fin 2 → ℝ)
    (G : Cell → Fin 2 → Fin 2 → ℝ) :
    AntiperiodicProfile.transverseAxialAverage (literalMixedField ε δ v G) (t : UnitAddCircle) =
      lowerAxialConductivity ε δ t+(2/3)*Real.sin (2*Real.pi*t)^2 := by
  unfold AntiperiodicProfile.transverseAxialAverage
  have h (y : Fin 2 → UnitAddCircle) :
      literalMixedField ε δ v G (AntiperiodicProfile.axialCellSplit.symm
        ((t : UnitAddCircle),y)) 0 0 =
        lowerAxialConductivity ε δ t+(2/3)*Real.sin (2*Real.pi*t)^2 :=
    literalMixedField_axial ε δ t v G _ (AntiperiodicProfile.axialCellSplit_symm_zero _)
  simp_rw [h]
  simp only [integral_const,probReal_univ,one_smul]

private theorem axialAverage_le_trialConductivity {ε δ c : ℝ}
    (hδ : 0 ≤ δ) (hc : c ≤ 2/3) (t : ℝ) :
    lowerAxialConductivity ε δ t+c*Real.sin (2*Real.pi*t)^2 ≤ trialConductivity ε δ (2*t) := by
  have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.sin (2*Real.pi*t)))
  have h₄ : Real.sin (Real.pi*t)^4 ≤ 1 := by
    have h := pow_le_pow_left₀ (sq_nonneg _) (Real.sin_sq_le_one (Real.pi*t)) 2
    simpa only [← pow_mul,one_pow] using h
  have hd := mul_le_mul_of_nonneg_left h₄ hδ
  unfold lowerAxialConductivity trialConductivity alpha upperCoefficient
  rw [show Real.pi*(2*t) = 2*Real.pi*t by ring] 
  rw [show 2*Real.pi*t = 2*(Real.pi*t) by ring, Real.sin_two_mul] at h₁ ⊢
  nlinarith only [h₁,hd]

theorem literalMixedField_axialAverage_le {ε δ : ℝ} (hδ : 0 ≤ δ)
    (v : Cell → Fin 2 → ℝ) (G : Cell → Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    AntiperiodicProfile.transverseAxialAverage (literalMixedField ε δ v G) (t : UnitAddCircle) ≤
      trialConductivity ε δ (2*t) := by
  rw [literalMixedField_axialAverage]
  exact axialAverage_le_trialConductivity hδ le_rfl t

theorem literalMixedField_mixed_entry (ε δ : ℝ) (v : Cell → Fin 2 → ℝ)
    (G : Cell → Fin 2 → Fin 2 → ℝ) (x : Cell) (j : Fin 2) :
    literalMixedField ε δ v G x 0 j.succ =
      Real.sqrt (2/3)*axialSine (x 0)*v x j := by
  simp [literalMixedField,mixedComparisonField,lowerComparisonField,transverseFloor,
    outerField,literalMixedVector,Ne.symm (Fin.succ_ne_zero j)]

/-- Constant transverse inputs alone can prescribe the two mixed entries
at the quarter-period section, at any finite size. -/
theorem literalMixedField_arbitrary_mixed_values (ε δ : ℝ) (G : Cell → Fin 2 → Fin 2 → ℝ)
    (w : Fin 2 → ℝ) :
    let x := torusProjection (fun _ => 1/4)
    let v (_ : Cell) (j : Fin 2) := w j/Real.sqrt (2/3)
    ∀ j, literalMixedField ε δ v G x 0 j.succ = w j := by
  intro x v j
  rw [literalMixedField_mixed_entry]
  have h : axialSine (x 0) = 1 := by
    change axialSine ((1/4:ℝ) : UnitAddCircle) = 1
    rw [axialSine_coe,show 2*Real.pi*(1/4) = Real.pi/2 by ring,Real.sin_pi_div_two]
  rw [h,mul_one]
  dsimp [v]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2/3)).ne']

/-- The frequency of the scalar modulation in the mixed family
following Class 539. -/
def originalMixedFrequency : Index := ![1,2,3]

/-- The original rank-one modulation `(2+sin(2π(x₁+2x₂+3x₃)))/3`. -/
def originalMixedDensity (x : Cell) : ℝ :=
  (2+(mFourier originalMixedFrequency x).im)/3

theorem originalMixedDensity_bounds (x : Cell) :
    1/3 ≤ originalMixedDensity x ∧ originalMixedDensity x ≤ 1 := by
  have h := ((Complex.abs_im_le_norm (mFourier originalMixedFrequency x)).trans
    ((mFourier originalMixedFrequency).norm_coe_le_norm x)).trans_eq mFourier_norm
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold originalMixedDensity
  constructor <;> linarith

private theorem originalMixedDensity_continuous : Continuous originalMixedDensity := by
  unfold originalMixedDensity
  fun_prop

private def originalMixedVector (γ : ℝ) (x : Cell) (i : Fin 3) : ℝ :=
  Real.sqrt (γ*originalMixedDensity x)*axialSine (x i)

/-- The Class 539 rank-one mixed tensor with `δ` left as a parameter. -/
def originalRankOneMixedField (ε δ γ : ℝ) : Field :=
  mixedComparisonField ε δ (originalMixedVector γ) (fun _ _ _ => 0)

theorem originalRankOneMixedField_entries {ε δ γ : ℝ} (hγ : 0 ≤ γ)
    (x : Cell) (i j : Fin 3) :
    originalRankOneMixedField ε δ γ x i j =
      lowerComparisonField ε δ x i j +
      (if i=j then if i=0 then 0 else ε else 0) +
      γ*originalMixedDensity x*axialSine (x i)*axialSine (x j) := by
  have hzero : transverseBlock (fun _ _ _ => 0) x i j = 0 := by
    refine Fin.cases ?_ (fun l => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun m => ?_) j <;> rfl
  simp only [originalRankOneMixedField,mixedComparisonField,transverseFloor,
    outerField,originalMixedVector,hzero,add_zero]
  have hs : Real.sqrt (γ*originalMixedDensity x)^2 = γ*originalMixedDensity x :=
    Real.sq_sqrt (mul_nonneg hγ (by linarith only [(originalMixedDensity_bounds x).1]))
  linear_combination (axialSine (x i)*axialSine (x j))*hs

private theorem axialCellSplit_symm_succ (z : UnitAddCircle) (y : Fin 2 → UnitAddCircle)
    (i : Fin 2) : AntiperiodicProfile.axialCellSplit.symm (z,y) i.succ = y i := by
  change Fin.insertNth (α := fun _ : Fin 3 => UnitAddCircle) 0 z y i.succ = y i
  rw [← Fin.zero_succAbove,Fin.insertNth_apply_succAbove]

private theorem originalFrequency_character_split (z : UnitAddCircle)
    (y : Fin 2 → UnitAddCircle) :
    mFourier originalMixedFrequency (AntiperiodicProfile.axialCellSplit.symm (z,y)) =
      fourier (1 : ℤ) z * ∏ j : Fin 2, fourier (originalMixedFrequency j.succ) (y j) := by
  change (∏ j : Fin 3, fourier (originalMixedFrequency j)
    (AntiperiodicProfile.axialCellSplit.symm (z,y) j)) = _
  rw [Fin.prod_univ_succ]
  simp only [AntiperiodicProfile.axialCellSplit_symm_zero,axialCellSplit_symm_succ]
  rfl

private theorem fourier_integral_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ z : UnitAddCircle, (fourier n z : ℂ)) = 0 := by
  change (∫ z, (fourier (T := 1) n z : ℂ) ∂AddCircle.haarAddCircle) = 0
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,
    one_smul,Pi.single_eq_of_ne (Ne.symm hn)] using h

private theorem originalDensity_axial_integrable (z : UnitAddCircle) :
    Integrable (fun y : Fin 2 → UnitAddCircle =>
      originalMixedDensity (AntiperiodicProfile.axialCellSplit.symm (z,y))) := by
  have hc : Continuous (fun y : Fin 2 → UnitAddCircle =>
      originalMixedDensity (AntiperiodicProfile.axialCellSplit.symm (z,y))) := by
    simp only [originalMixedDensity,originalFrequency_character_split]
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The sine modulation has zero transverse average, leaving exactly `2/3`. -/
theorem originalMixedDensity_transverseAverage (z : UnitAddCircle) :
    (∫ y : Fin 2 → UnitAddCircle,
      originalMixedDensity (AntiperiodicProfile.axialCellSplit.symm (z,y))) = 2/3 := by
  let f (y : Fin 2 → UnitAddCircle) :=
    mFourier originalMixedFrequency (AntiperiodicProfile.axialCellSplit.symm (z,y))
  have hf : Continuous f := by
    simp only [f,originalFrequency_character_split]
    fun_prop
  have hfi : Integrable f (volume : Measure (Fin 2 → UnitAddCircle)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : (∫ y, f y) = 0 := by
    simp only [f,originalFrequency_character_split,integral_const_mul,
      integral_fintype_prod_volume_eq_prod]
    have ho : (∫ y : UnitAddCircle,
        (fourier (originalMixedFrequency (0 : Fin 2).succ) y : ℂ)) = 0 := by
      apply fourier_integral_zero
      decide
    rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ho,mul_zero]
  have hi : (∫ y, (f y).im) = 0 := by
    change (∫ y, RCLike.im (f y)) = _
    rw [integral_im hfi,hz]
    rfl
  have him : Integrable (fun y => (f y).im) (volume : Measure (Fin 2 → UnitAddCircle)) := hfi.im
  change (∫ y, (2+(f y).im)/3) = _
  simp only [div_eq_mul_inv,integral_mul_const]
  rw [integral_add (integrable_const 2) him,hi,integral_const,probReal_univ,one_smul,
    add_zero]

theorem originalRankOneMixedField_axialAverage {ε δ γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    AntiperiodicProfile.transverseAxialAverage (originalRankOneMixedField ε δ γ)
      (t : UnitAddCircle) =
      lowerAxialConductivity ε δ t+(2*γ/3)*Real.sin (2*Real.pi*t)^2 := by
  let z : UnitAddCircle := t
  let d (y : Fin 2 → UnitAddCircle) :=
    originalMixedDensity (AntiperiodicProfile.axialCellSplit.symm (z,y))
  let r := Real.sin (2*Real.pi*t)
  have he (y : Fin 2 → UnitAddCircle) :
      originalRankOneMixedField ε δ γ (AntiperiodicProfile.axialCellSplit.symm (z,y)) 0 0 =
        lowerAxialConductivity ε δ t+(γ*r^2)*d y := by
    rw [originalRankOneMixedField_entries hγ]
    simp only [lowerComparisonField,lowerComparisonWeight,↓reduceIte,add_zero,
      AntiperiodicProfile.axialCellSplit_symm_zero]
    rw [lowerAxialConductivity_cube_eq ε δ t _
      (AntiperiodicProfile.axialCellSplit_symm_zero _)]
    change _ + γ*d y*axialSine (t : UnitAddCircle)*axialSine (t : UnitAddCircle) = _
    rw [axialSine_coe]
    dsimp [r]
    ring
  unfold AntiperiodicProfile.transverseAxialAverage
  change (∫ y, originalRankOneMixedField ε δ γ (AntiperiodicProfile.axialCellSplit.symm (z,y)) 0 0) = _
  simp_rw [he]
  have hid : Integrable d := originalDensity_axial_integrable z
  rw [integral_add (integrable_const _) (hid.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,show (∫ y, d y)=2/3 from
      originalMixedDensity_transverseAverage z]
  dsimp [r]
  ring

theorem originalRankOneMixedField_axialAverage_le {ε δ γ : ℝ}
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (t : ℝ) :
    AntiperiodicProfile.transverseAxialAverage (originalRankOneMixedField ε δ γ)
      (t : UnitAddCircle) ≤ trialConductivity ε δ (2*t) := by
  rw [originalRankOneMixedField_axialAverage hγ]
  exact axialAverage_le_trialConductivity hδ (by linarith) t

theorem originalRankOneMixedField_lower {ε δ γ : ℝ} (hε : 0 ≤ ε) :
    RealElliptic (affineField (originalRankOneMixedField ε δ γ)
      (lowerComparisonField ε δ) (-1)) 0 :=
  mixedComparisonField_lower hε _ _ (by simp)

theorem originalRankOneMixedField_symmetric (ε δ γ : ℝ) :
    ∀ x i j, originalRankOneMixedField ε δ γ x i j=originalRankOneMixedField ε δ γ x j i :=
  mixedComparisonField_symmetric ε δ _ _ (by simp)

theorem originalRankOneMixedField_elliptic {ε δ γ : ℝ} (hδ : 0 ≤ δ) :
    RealElliptic (originalRankOneMixedField ε δ γ) ε :=
  mixedComparisonField_elliptic hδ _ _ (by simp)

theorem originalRankOneMixedField_bounded {ε δ γ : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) : BoundedField (originalRankOneMixedField ε δ γ) := by
  apply mixedComparisonField_bounded hε hδ (M := Real.sqrt γ) (N := 0)
    (Real.sqrt_nonneg _) le_rfl _ _ _ _
  · intro i
    exact (((Real.continuous_sqrt.comp (continuous_const.mul originalMixedDensity_continuous)).mul
      (axialSine_continuous.comp (continuous_apply i))).aestronglyMeasurable)
  · intro i
    exact Eventually.of_forall fun x => by
      unfold originalMixedVector
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have h := Real.sqrt_le_sqrt (show γ*originalMixedDensity x ≤ γ from
        (mul_le_mul_of_nonneg_left (originalMixedDensity_bounds x).2 hγ).trans_eq (mul_one _))
      exact (mul_le_mul h (abs_axialSine_le_one (x i)) (abs_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  · intro i j
    exact aestronglyMeasurable_const
  · simp

/-- In physical coordinates the modulation is precisely the original three
coordinate sine with frequency vector `(1,2,3)`. -/
theorem originalMixedDensity_physical (x : Phase) :
    originalMixedDensity (torusProjection x) =
      (2+Real.sin (2*Real.pi*(x 0+2*x 1+3*x 2)))/3 := by
  have hchar : mFourier originalMixedFrequency (torusProjection x) =
      Complex.exp (((2*Real.pi*(x 0+2*x 1+3*x 2) : ℝ) : ℂ)*Complex.I) := by
    simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_three,torusProjection,
      fourier_coe_apply,Complex.ofReal_one,div_one,← Complex.exp_add]
    congr 1
    have h0 : originalMixedFrequency 0 = 1 := rfl
    have h1 : originalMixedFrequency 1 = 2 := rfl
    have h2 : originalMixedFrequency 2 = 3 := rfl
    rw [h0,h1,h2]
    push_cast
    ring
  simp [originalMixedDensity,hchar,Complex.exp_im,Complex.mul_re,Complex.mul_im]

end PeriodicAcoustic.Class540
