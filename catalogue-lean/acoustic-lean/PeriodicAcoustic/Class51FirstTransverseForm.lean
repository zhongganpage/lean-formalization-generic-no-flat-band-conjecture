import PeriodicAcoustic.Class51PhysicalAllocation

/-! Positive row weights for the Class 51 first-transverse form. The
second bound subtracts the exact central edge on the antisymmetric
ground pair before estimating the remaining edges. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class51

open Class49

attribute [local instance] circleHaarMeasureSpace

private def transverseStep : Index := g 0 1 0

/-- Orthogonality to the symmetric free ground pair in each independent
axial and second-transverse Fourier channel. -/
def FirstTransverseGroundOrthogonal (f : CellL2) : Prop :=
  ∀ n : Index, n 1 = 0 → mFourierCoeff f n + mFourierCoeff f (n-transverseStep) = 0

/-- The squared sum on the symmetric first-transverse ground pair,
counted once in each complementary Fourier channel. -/
def firstTransverseGroundPairTerm (f : CellL2) (n : Index) : ℝ :=
  if n 1 = 0 then ‖mFourierCoeff f n + mFourierCoeff f (n-g 0 1 0)‖^2 else 0

def firstTransverseGroundPairMass (f : CellL2) : ℝ :=
  ∑' n, firstTransverseGroundPairTerm f n

theorem firstTransverseGroundPairTerm_summable (f : CellL2) :
    Summable (firstTransverseGroundPairTerm f) := by
  let c := mFourierCoeff f
  have h := (Transverse.sq_sum f).summable
  have hShift : Summable (fun n => ‖c (n-g 0 1 0)‖^2) := by
    simp only [sub_eq_add_neg]
    exact (Equiv.addRight (-(g 0 1 0))).summable_iff.mpr h
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((h.mul_left (2:ℝ)).add (hShift.mul_left (2:ℝ)))
  · unfold firstTransverseGroundPairTerm
    split <;> positivity
  · unfold firstTransverseGroundPairTerm
    split
    · have hAdd := norm_add_le (c n) (c (n-g 0 1 0))
      have hSq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hAdd
      nlinarith only [hSq,sq_nonneg (‖c n‖-‖c (n-g 0 1 0)‖)]
    · positivity

theorem firstTransverseGroundPairMass_eq_zero (f : CellL2) (hf : FirstTransverseGroundOrthogonal f) :
    firstTransverseGroundPairMass f = 0 := by
  unfold firstTransverseGroundPairMass
  have he (n : Index) : firstTransverseGroundPairTerm f n = 0 := by
    by_cases hn : n 1 = 0
    · simp [firstTransverseGroundPairTerm,hn,show g 0 1 0 = transverseStep from rfl,hf n hn]
    · simp [firstTransverseGroundPairTerm,hn]
  simp_rw [he,tsum_zero]

/-- The first transverse step leaves the tilted label unchanged, so a
state supported in the zero label has no pair penalty on any other label. -/
theorem firstTransverseGroundPairTerm_eq_zero_of_tiltedSupport
    (f : CellL2) (hf : ∀ n : Index, Class50.tiltedLabel n ≠ 0 → mFourierCoeff f n = 0)
    (n : Index) (hn : Class50.tiltedLabel n ≠ 0) :
    firstTransverseGroundPairTerm f n = 0 := by
  have hShift : Class50.tiltedLabel (n-g 0 1 0) = Class50.tiltedLabel n := by
    change 2*(n 2-0)-(n 0-0)+1 = 2*n 2-n 0+1
    simp
  simp only [firstTransverseGroundPairTerm,hf n hn,hf _ (hShift ▸ hn),zero_add,norm_zero]
  split <;> simp

private def comparisonWeight (restrict : Bool) (m : ℤ) : ℝ :=
  if m = -1 ∨ m = 0 then 1 else
  if restrict then 1/6 else if m = -2 ∨ m = 1 then 4/45 else 1/225

private def chargeDown (restrict : Bool) (m : ℤ) : ℝ :=
  if restrict = true ∧ m = 0 then -1 else comparisonWeight restrict (m-1)/comparisonWeight restrict m

private def chargeUp (restrict : Bool) (m : ℤ) : ℝ :=
  if restrict = true ∧ m = -1 then -1 else comparisonWeight restrict (m+1)/comparisonWeight restrict m

private def comparisonLevel (restrict : Bool) : ℝ := if restrict then 31/10 else 1711/1000

private theorem weight_bounds (restrict : Bool) (m : ℤ) :
    1/225 ≤ comparisonWeight restrict m ∧ comparisonWeight restrict m ≤ 1 := by
  unfold comparisonWeight
  split_ifs <;> norm_num

private theorem weight_pos (restrict : Bool) (m : ℤ) : 0 < comparisonWeight restrict m :=
  (by norm_num : 0 < (1/225:ℝ)).trans_le (weight_bounds restrict m).1

private theorem ratio_nonneg (restrict : Bool) (m n : ℤ) :
    0 ≤ comparisonWeight restrict m / comparisonWeight restrict n :=
  div_nonneg (weight_pos _ _).le (weight_pos _ _).le

private theorem ratio_le (restrict : Bool) (m n : ℤ) :
    comparisonWeight restrict m / comparisonWeight restrict n ≤ 225 := by
  apply (div_le_iff₀ (weight_pos _ _)).mpr
  linarith only [(weight_bounds restrict m).2,(weight_bounds restrict n).1]

private theorem chargeDown_bound (restrict : Bool) (m : ℤ) :
    |chargeDown restrict m| ≤ 225 := by
  unfold chargeDown
  split
  · norm_num
  · rw [abs_of_nonneg (ratio_nonneg _ _ _)]
    exact ratio_le _ _ _

private theorem chargeUp_bound (restrict : Bool) (m : ℤ) :
    |chargeUp restrict m| ≤ 225 := by
  unfold chargeUp
  split
  · norm_num
  · rw [abs_of_nonneg (ratio_nonneg _ _ _)]
    exact ratio_le _ _ _

private theorem firstMomentum_sq_ge_far (m : ℤ) (hm : m ≤ -4 ∨ 3 ≤ m) :
    (49:ℝ) ≤ (2*(m:ℝ)+1)^2 := by
  rcases hm with hm | hm
  · have h : (m:ℝ) ≤ -4 := by exact_mod_cast hm
    nlinarith only [mul_nonneg (show 0 ≤ -(2*(m:ℝ)+1)-7 by linarith)
      (show 0 ≤ -(2*(m:ℝ)+1)+7 by linarith)]
  · have h : (3:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [mul_nonneg (show 0 ≤ (2*(m:ℝ)+1)-7 by linarith)
      (show 0 ≤ (2*(m:ℝ)+1)+7 by linarith)]

private theorem row_lower (restrict : Bool) (m : ℤ) :
    comparisonLevel restrict ≤
      (2*(m:ℝ)+1)^2+47/30-(47/60)*(chargeDown restrict m+chargeUp restrict m) := by
  by_cases h : -3 ≤ m ∧ m ≤ 2
  · have hc : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> cases restrict <;>
      norm_num [comparisonLevel,chargeDown,chargeUp,comparisonWeight]
  · have hfar : m ≤ -4 ∨ 3 ≤ m := by omega
    have hsq := firstMomentum_sq_ge_far m hfar
    have h₀ : ¬ (m = -1 ∨ m = 0) := by omega
    have h₁ : ¬ (m-1 = -1 ∨ m-1 = 0) := by omega
    have h₂ : ¬ (m+1 = -1 ∨ m+1 = 0) := by omega
    have h₃ : ¬ (m = -2 ∨ m = 1) := by omega
    have h₄ : ¬ (m-1 = -2 ∨ m-1 = 1) := by omega
    have h₅ : ¬ (m+1 = -2 ∨ m+1 = 1) := by omega
    cases restrict <;> norm_num [comparisonLevel,chargeDown,chargeUp,comparisonWeight,
      h₀,h₁,h₂,h₃,h₄,h₅,show m ≠ 0 by omega,show m ≠ -1 by omega,
      show m-1 ≠ 0 by omega,show m+1 ≠ -2 by omega] <;> linarith only [hsq]

private def costDown (restrict : Bool) (f : CellL2) (n : Index) : ℝ :=
  chargeDown restrict (n 1)*‖mFourierCoeff f n‖^2

private def costUp (restrict : Bool) (f : CellL2) (n : Index) : ℝ :=
  chargeUp restrict (n 1)*‖mFourierCoeff f n‖^2

private def centralPenalty (restrict : Bool) (f : CellL2) (n : Index) : ℝ :=
  if restrict then firstTransverseGroundPairTerm f n else 0

private theorem chargedMass_summable (f : CellL2) {w : ℤ → ℝ} (hw : ∀ n, |w n| ≤ 225) :
    Summable (fun n : Index => w (n 1)*‖mFourierCoeff f n‖^2) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Transverse.sq_sum f).summable.mul_left 225)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖mFourierCoeff f n‖)]
  exact mul_le_mul_of_nonneg_right (hw (n 1)) (sq_nonneg _)

private theorem pair_mass_bound (a b : ℂ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    2*(conj a*b).re ≤ (q/p)*‖a‖^2+(p/q)*‖b‖^2 := by
  have h := Complex.re_le_norm (conj a*b)
  simp only [norm_mul,Complex.norm_conj] at h
  field_simp [hp.ne',hq.ne']
  nlinarith only [sq_nonneg (q*‖a‖-p*‖b‖),mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq.le)]

private theorem edge_bound (restrict : Bool) (f : CellL2) (n : Index) :
    2*(conj (mFourierCoeff f n)*mFourierCoeff f (n-transverseStep)).re ≤
      costDown restrict f n + costUp restrict f (n-transverseStep) + centralPenalty restrict f n := by
  have hprev : (n-transverseStep) 1 = n 1-1 := rfl
  by_cases h : restrict = true ∧ n 1 = 0
  · have hleft : restrict = true ∧ (n-transverseStep) 1 = -1 := by
      refine ⟨h.1,?_⟩
      rw [hprev,h.2]
      rfl
    have hDown : chargeDown restrict (n 1) = -1 := ite_eq_left h
    have hUp : chargeUp restrict ((n-transverseStep) 1) = -1 := ite_eq_left hleft
    have hPen : centralPenalty restrict f n =
        ‖mFourierCoeff f n + mFourierCoeff f (n-transverseStep)‖^2 := by
      simp only [centralPenalty,firstTransverseGroundPairTerm,h.1,h.2,ite_true,
        show g 0 1 0 = transverseStep from rfl]
    have hInner : inner ℂ (mFourierCoeff f n) (mFourierCoeff f (n-transverseStep)) =
        conj (mFourierCoeff f n)*mFourierCoeff f (n-transverseStep) := by
      simp [RCLike.inner_apply,mul_comm]
    unfold costDown costUp
    rw [hDown,hUp,hPen,norm_add_sq (𝕜 := ℂ),hInner,RCLike.re_eq_complex_re]
    ring_nf
    exact le_rfl
  · have hn : ¬ (restrict = true ∧ (n-transverseStep) 1 = -1) := by
      intro he
      rw [hprev] at he
      exact h ⟨he.1,by omega⟩
    rw [hprev] at hn
    have hp : centralPenalty restrict f n = 0 := by
      by_cases hr : restrict = true
      · have he : n 1 ≠ 0 := fun hh => h ⟨hr,hh⟩
        simp [centralPenalty,firstTransverseGroundPairTerm,hr,he]
      · simp [centralPenalty,hr]
    simp only [costDown,costUp,chargeDown,chargeUp,ite_eq_right h,ite_eq_right hn,hprev,sub_add_cancel,hp,add_zero]
    exact pair_mass_bound _ _ (weight_pos _ _) (weight_pos _ _)

private theorem le_of_hasSum {v w : Index → ℝ} {V W : ℝ}
    (hv : HasSum v V) (hw : HasSum w W) (h : ∀ n, v n ≤ w n) : V ≤ W := by
  rw [← hv.tsum_eq,← hw.tsum_eq]
  exact hv.summable.tsum_le_tsum h hw.summable

private theorem summed_edge_bound (restrict : Bool) (f : CellL2) :
    2*(inner ℂ f (characterL2Mul transverseStep f)).re ≤
      (∑' n, (chargeDown restrict (n 1)+chargeUp restrict (n 1))*‖mFourierCoeff f n‖^2) +
        (if restrict then firstTransverseGroundPairMass f else 0) := by
  have hd : Summable (costDown restrict f) := chargedMass_summable f (chargeDown_bound restrict)
  have hu : Summable (costUp restrict f) := chargedMass_summable f (chargeUp_bound restrict)
  have hShift : HasSum (fun n => costUp restrict f (n-transverseStep)) (∑' n,costUp restrict f n) := by
    simp only [sub_eq_add_neg]
    exact (Equiv.addRight (-transverseStep)).hasSum_iff.mpr hu.hasSum
  have hCost : (∑' n, (chargeDown restrict (n 1)+chargeUp restrict (n 1))*‖mFourierCoeff f n‖^2) =
      (∑' n,costDown restrict f n)+(∑' n,costUp restrict f n) := by
    simp only [add_mul]
    exact hd.tsum_add hu
  have hPenalty : HasSum (centralPenalty restrict f) (if restrict then firstTransverseGroundPairMass f else 0) := by
    cases restrict
    · change HasSum (fun _ : Index => (0:ℝ)) 0
      exact hasSum_zero
    · exact (firstTransverseGroundPairTerm_summable f).hasSum
  rw [hCost]
  exact le_of_hasSum ((Transverse.cross_sum f transverseStep).mul_left 2)
    ((hd.hasSum.add hShift).add hPenalty) (edge_bound restrict f)

private theorem kinetic_sum (k : Phase) (hk : k 1 = Real.pi) (u : FormVector k) :
    HasSum (fun n => (2*(n 1 : ℝ)+1)^2*‖mFourierCoeff u.val n‖^2)
      ((1/Real.pi^2)*‖u.grad 1‖^2) := by
  apply ((Transverse.sq_sum (u.grad 1)).mul_left (1/Real.pi^2)).congr_fun
  intro n
  simp only [u.grad_coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,momentum,hk]
  field_simp

private theorem retained_integral (f : CellL2) :
    (∫ x, uniformOddPotential x*‖f x‖^2) =
      (47/30)*‖f‖^2-(47/30)*(inner ℂ f (characterL2Mul transverseStep f)).re := by
  have hI := (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  have hC := Transverse.cos_integrable transverseStep f
  have hmass := (mass_fourierCoeff f).symm.trans (mass_eq_norm f)
  calc
    _ = ∫ x, (47/30)*‖f x‖^2-(47/30)*(cosine transverseStep x*‖f x‖^2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by unfold uniformOddPotential transverseStep; ring
    _ = _ := by
      rw [integral_sub (hI.const_mul _) (hC.const_mul _),integral_const_mul,integral_const_mul,
        hmass,Transverse.char_inner]

private theorem firstTransverse_lower_aux (restrict : Bool) (k : Phase) (hk : k 1 = Real.pi)
    (u : FormVector k) :
    comparisonLevel restrict*Real.pi^2*‖u.val‖^2 ≤
      ‖u.grad 1‖^2+Real.pi^2*(∫ x, uniformOddPotential x*‖u.val x‖^2) +
        (47/60)*Real.pi^2*(if restrict then firstTransverseGroundPairMass u.val else 0) := by
  let f := u.val
  let row (n : Index) := (chargeDown restrict (n 1)+chargeUp restrict (n 1))*‖mFourierCoeff f n‖^2
  have hCost : Summable row :=
    ((chargedMass_summable f (chargeDown_bound restrict)).add
      (chargedMass_summable f (chargeUp_bound restrict))).congr (fun n => (add_mul _ _ _).symm)
  have hmass := Transverse.sq_sum f
  have hs := ((kinetic_sum k hk u).add (hmass.mul_left (47/30:ℝ))).sub (hCost.hasSum.mul_left (47/60:ℝ))
  have hrow := le_of_hasSum (hmass.mul_left (comparisonLevel restrict)) hs (fun n => by
    have h := mul_le_mul_of_nonneg_right (row_lower restrict (n 1))
      (sq_nonneg ‖mFourierCoeff f n‖)
    dsimp only [row,f] at *
    nlinarith only [h])
  have hEdge := mul_le_mul_of_nonneg_left (summed_edge_bound restrict f) (by norm_num : (0:ℝ) ≤ 47/60)
  have h : comparisonLevel restrict*‖f‖^2 ≤ (1/Real.pi^2)*‖u.grad 1‖^2+
      (∫ x, uniformOddPotential x*‖f x‖^2) +
        (47/60)*(if restrict then firstTransverseGroundPairMass f else 0) := by
    rw [retained_integral]
    linarith only [hrow,hEdge]
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg Real.pi)
  field_simp [Real.pi_ne_zero] at hm
  nlinarith only [hm]

/-- A strict first-transverse gap at the class's first threshold, allowing
arbitrary dependence on the other physical coordinates. -/
theorem firstTransverse_uniformOdd_strict (k : Phase) (hk : k 1 = Real.pi)
    (u : FormVector k) (hu : u.val ≠ 0) :
    (171/100)*Real.pi^2*‖u.val‖^2 <
      ‖u.grad 1‖^2+Real.pi^2*(∫ x, uniformOddPotential x*‖u.val x‖^2) := by
  have hLower := firstTransverse_lower_aux false k hk u
  simp only [show comparisonLevel false = 1711/1000 by rfl,Bool.false_eq_true,ite_false,mul_zero,add_zero] at hLower
  refine lt_of_lt_of_le ?_ hLower
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (sq_pos_of_pos (norm_pos_iff.mpr hu))

/-- A quantitative first-transverse lower bound with the exact symmetric
ground-pair penalty, with no support restriction on the full cell. -/
theorem firstTransverse_uniformOdd_lower_with_groundPenalty (k : Phase) (hk : k 1 = Real.pi)
    (u : FormVector k) :
    (31/10)*Real.pi^2*‖u.val‖^2 ≤
      ‖u.grad 1‖^2+Real.pi^2*(∫ x, uniformOddPotential x*‖u.val x‖^2) +
        (47/60)*Real.pi^2*firstTransverseGroundPairMass u.val :=
  firstTransverse_lower_aux true k hk u

/-- On the orthogonal complement of the symmetric first-transverse ground
pair, the Class 51 potential gives a strict gap above (3π²). -/
theorem firstTransverse_uniformOdd_strict_of_groundOrthogonal (k : Phase) (hk : k 1 = Real.pi)
    (u : FormVector k) (hu : u.val ≠ 0) (hOrth : FirstTransverseGroundOrthogonal u.val) :
    3*Real.pi^2*‖u.val‖^2 <
      ‖u.grad 1‖^2+Real.pi^2*(∫ x, uniformOddPotential x*‖u.val x‖^2) := by
  have hLower := firstTransverse_uniformOdd_lower_with_groundPenalty k hk u
  rw [firstTransverseGroundPairMass_eq_zero _ hOrth,mul_zero,add_zero] at hLower
  refine lt_of_lt_of_le ?_ hLower
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (sq_pos_of_pos (norm_pos_iff.mpr hu))

end PeriodicAcoustic.Class51
