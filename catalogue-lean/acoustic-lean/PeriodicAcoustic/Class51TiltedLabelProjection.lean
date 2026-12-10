import PeriodicAcoustic.Class51PhysicalAllocation

/-! The conserved zero tilted label and its complement give an orthogonal
split of the weak form graph. Both parts of the separated odd comparison
preserve this split. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class51

open Class49 Class50

attribute [local instance] circleHaarMeasureSpace

private theorem l2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private def maskCoeff (P : Index → Prop) [DecidablePred P] (f : CellL2) (n : Index) : ℂ :=
  if P n then mFourierCoeff f n else 0

private theorem maskCoeff_sq_le (P : Index → Prop) [DecidablePred P] (f : CellL2) (n : Index) :
    ‖maskCoeff P f n‖ ^ 2 ≤ ‖mFourierCoeff f n‖ ^ 2 := by
  by_cases h : P n <;> simp [maskCoeff, h]

private theorem maskCoeff_sq_summable (P : Index → Prop) [DecidablePred P] (f : CellL2) :
    Summable (fun n => ‖maskCoeff P f n‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (maskCoeff_sq_le P f)
    (Transverse.sq_sum f).summable

private def maskLinear (P : Index → Prop) [DecidablePred P] : CellL2 →ₗ[ℂ] CellL2 where
  toFun f := synthesizeL2 (maskCoeff P f) (maskCoeff_sq_summable P f)
  map_add' f g := by
    apply l2_ext
    intro n
    rw [fourierCoeff_synthesizeL2, ← coefficientCLM_apply n (_ + _), map_add]
    simp only [coefficientCLM_apply, fourierCoeff_synthesizeL2]
    by_cases h : P n
    · simpa only [maskCoeff, h, ite_true, coefficientCLM_apply] using (coefficientCLM n).map_add f g
    · simp [maskCoeff, h]
  map_smul' c f := by
    apply l2_ext
    intro n
    rw [fourierCoeff_synthesizeL2, ← coefficientCLM_apply n (_ • _), map_smul]
    simp only [coefficientCLM_apply, fourierCoeff_synthesizeL2]
    by_cases h : P n <;> simp [maskCoeff, h, ← coefficientCLM_apply]

private theorem maskLinear_coeff (P : Index → Prop) [DecidablePred P] (f : CellL2) (n : Index) :
    mFourierCoeff (maskLinear P f) n = maskCoeff P f n :=
  fourierCoeff_synthesizeL2 _ (maskCoeff_sq_summable P f) n

private theorem maskLinear_norm_le (P : Index → Prop) [DecidablePred P] (f : CellL2) :
    ‖maskLinear P f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (Transverse.sq_sum (maskLinear P f)).tsum_eq, ← (Transverse.sq_sum f).tsum_eq]
  simp only [maskLinear_coeff]
  exact (maskCoeff_sq_summable P f).tsum_le_tsum (maskCoeff_sq_le P f)
    (Transverse.sq_sum f).summable

private def maskL2 (P : Index → Prop) [DecidablePred P] : CellL2 →L[ℂ] CellL2 :=
  (maskLinear P).mkContinuous 1 (fun f => by simpa only [one_mul] using maskLinear_norm_le P f)

private theorem maskL2_coeff (P : Index → Prop) [DecidablePred P] (f : CellL2) (n : Index) :
    mFourierCoeff (maskL2 P f) n = if P n then mFourierCoeff f n else 0 :=
  maskLinear_coeff P f n

/-- Retain exactly the Fourier modes with zero conserved tilted label. -/
def tiltedZeroL2 : CellL2 →L[ℂ] CellL2 := maskL2 (fun n => tiltedLabel n = 0)

/-- Retain exactly the Fourier modes with nonzero conserved tilted label. -/
def tiltedNonzeroL2 : CellL2 →L[ℂ] CellL2 := maskL2 (fun n => tiltedLabel n ≠ 0)

theorem tiltedZeroL2_coeff (f : CellL2) (n : Index) :
    mFourierCoeff (tiltedZeroL2 f) n = if tiltedLabel n = 0 then mFourierCoeff f n else 0 :=
  maskL2_coeff _ f n

theorem tiltedNonzeroL2_coeff (f : CellL2) (n : Index) :
    mFourierCoeff (tiltedNonzeroL2 f) n = if tiltedLabel n = 0 then 0 else mFourierCoeff f n := by
  rw [tiltedNonzeroL2, maskL2_coeff]
  by_cases h : tiltedLabel n = 0 <;> simp [h]

theorem tiltedL2_add (f : CellL2) : tiltedZeroL2 f + tiltedNonzeroL2 f = f := by
  apply l2_ext
  intro n
  rw [← coefficientCLM_apply n (_ + _), map_add]
  by_cases h : tiltedLabel n = 0 <;>
    simp [coefficientCLM_apply, tiltedZeroL2_coeff, tiltedNonzeroL2_coeff, h]

theorem tiltedL2_norm_sq (f : CellL2) :
    ‖f‖ ^ 2 = ‖tiltedZeroL2 f‖ ^ 2 + ‖tiltedNonzeroL2 f‖ ^ 2 := by
  have hs := (Transverse.sq_sum (tiltedZeroL2 f)).add (Transverse.sq_sum (tiltedNonzeroL2 f))
  symm
  refine (hs.congr_fun (fun n => ?_)).unique (Transverse.sq_sum f)
  by_cases h : tiltedLabel n = 0 <;> simp [tiltedZeroL2_coeff, tiltedNonzeroL2_coeff, h]

private def maskAmbient (P : Index → Prop) [DecidablePred P] (k : Phase) :
    formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (maskL2 P).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem maskAmbient_apply (P : Index → Prop) [DecidablePred P] (k : Phase)
    (u : formGraph k) (t : Option (Fin 3)) : maskAmbient P k u t = maskL2 P (u.1 t) := rfl

private def maskGraph (P : Index → Prop) [DecidablePred P] (k : Phase) :
    formGraph k →L[ℂ] formGraph k :=
  (maskAmbient P k).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro j n
    simp only [maskAmbient_apply, maskL2_coeff]
    by_cases h : P n <;> simp [h, (mem_formGraph k _).mp u.property j n]))

/-- The bounded zero-label projection on the full shifted form graph. -/
def tiltedZeroGraph (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  maskGraph (fun n => tiltedLabel n = 0) k

/-- The bounded complementary projection on the full shifted form graph. -/
def tiltedNonzeroGraph (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  maskGraph (fun n => tiltedLabel n ≠ 0) k

theorem tiltedZeroGraph_value (k : Phase) (u : formGraph k) :
    formGraphValue k (tiltedZeroGraph k u) = tiltedZeroL2 (formGraphValue k u) := rfl

theorem tiltedNonzeroGraph_value (k : Phase) (u : formGraph k) :
    formGraphValue k (tiltedNonzeroGraph k u) = tiltedNonzeroL2 (formGraphValue k u) := rfl

theorem tiltedZeroGraph_grad (k : Phase) (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j (tiltedZeroGraph k u) = tiltedZeroL2 (formGraphGrad k j u) := rfl

theorem tiltedNonzeroGraph_grad (k : Phase) (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j (tiltedNonzeroGraph k u) = tiltedNonzeroL2 (formGraphGrad k j u) := rfl

theorem tiltedZeroGraph_value_coeff (k : Phase) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (tiltedZeroGraph k u)) n =
      if tiltedLabel n = 0 then mFourierCoeff (formGraphValue k u) n else 0 :=
  tiltedZeroL2_coeff _ n

theorem tiltedNonzeroGraph_value_coeff (k : Phase) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (tiltedNonzeroGraph k u)) n =
      if tiltedLabel n = 0 then 0 else mFourierCoeff (formGraphValue k u) n :=
  tiltedNonzeroL2_coeff _ n

theorem tiltedZeroGraph_grad_coeff (k : Phase) (u : formGraph k) (j : Fin 3) (n : Index) :
    mFourierCoeff (formGraphGrad k j (tiltedZeroGraph k u)) n =
      if tiltedLabel n = 0 then mFourierCoeff (formGraphGrad k j u) n else 0 :=
  tiltedZeroL2_coeff _ n

theorem tiltedNonzeroGraph_grad_coeff (k : Phase) (u : formGraph k) (j : Fin 3) (n : Index) :
    mFourierCoeff (formGraphGrad k j (tiltedNonzeroGraph k u)) n =
      if tiltedLabel n = 0 then 0 else mFourierCoeff (formGraphGrad k j u) n :=
  tiltedNonzeroL2_coeff _ n

theorem tiltedLabelGraph_add (k : Phase) (u : formGraph k) :
    tiltedZeroGraph k u + tiltedNonzeroGraph k u = u := by
  apply Subtype.ext
  ext1 t
  exact tiltedL2_add (u.1 t)

theorem tiltedLabelGraph_value_norm_sq (k : Phase) (u : formGraph k) :
    ‖formGraphValue k u‖ ^ 2 =
      ‖formGraphValue k (tiltedZeroGraph k u)‖ ^ 2 +
      ‖formGraphValue k (tiltedNonzeroGraph k u)‖ ^ 2 :=
  tiltedL2_norm_sq _

theorem tiltedLabelGraph_grad_norm_sq (k : Phase) (u : formGraph k) (j : Fin 3) :
    ‖formGraphGrad k j u‖ ^ 2 =
      ‖formGraphGrad k j (tiltedZeroGraph k u)‖ ^ 2 +
      ‖formGraphGrad k j (tiltedNonzeroGraph k u)‖ ^ 2 :=
  tiltedL2_norm_sq _

private def maskFormVector (P : Index → Prop) [DecidablePred P] {k : Phase}
    (u : FormVector k) : FormVector k where
  val := maskL2 P u.val
  grad := fun j => maskL2 P (u.grad j)
  grad_coeff := by intro j n; simp only [maskL2_coeff, u.grad_coeff]; split <;> simp

def tiltedZeroFormVector {k : Phase} (u : FormVector k) : FormVector k :=
  maskFormVector (fun n => tiltedLabel n = 0) u

def tiltedNonzeroFormVector {k : Phase} (u : FormVector k) : FormVector k :=
  maskFormVector (fun n => tiltedLabel n ≠ 0) u

theorem tiltedZeroFormVector_value_coeff {k : Phase} (u : FormVector k) (n : Index) :
    mFourierCoeff (tiltedZeroFormVector u).val n =
      if tiltedLabel n = 0 then mFourierCoeff u.val n else 0 :=
  tiltedZeroL2_coeff u.val n

theorem tiltedNonzeroFormVector_value_coeff {k : Phase} (u : FormVector k) (n : Index) :
    mFourierCoeff (tiltedNonzeroFormVector u).val n =
      if tiltedLabel n = 0 then 0 else mFourierCoeff u.val n :=
  tiltedNonzeroL2_coeff u.val n

theorem tiltedZeroFormVector_grad_coeff {k : Phase} (u : FormVector k) (j : Fin 3) (n : Index) :
    mFourierCoeff ((tiltedZeroFormVector u).grad j) n =
      if tiltedLabel n = 0 then mFourierCoeff (u.grad j) n else 0 :=
  tiltedZeroL2_coeff (u.grad j) n

theorem tiltedNonzeroFormVector_grad_coeff {k : Phase} (u : FormVector k) (j : Fin 3) (n : Index) :
    mFourierCoeff ((tiltedNonzeroFormVector u).grad j) n =
      if tiltedLabel n = 0 then 0 else mFourierCoeff (u.grad j) n :=
  tiltedNonzeroL2_coeff (u.grad j) n

theorem tiltedZeroFormVector_zeroAxialMean {k : Phase} (u : FormVector k) (hm : ZeroAxialMean u.val) :
    ZeroAxialMean (tiltedZeroFormVector u).val := by
  intro n hn
  simp [tiltedZeroFormVector_value_coeff, hm n hn]

theorem tiltedNonzeroFormVector_zeroAxialMean {k : Phase} (u : FormVector k)
    (hm : ZeroAxialMean u.val) : ZeroAxialMean (tiltedNonzeroFormVector u).val := by
  intro n hn
  simp [tiltedNonzeroFormVector_value_coeff, hm n hn]

theorem tiltedZeroFormVector_odd {k : Phase} (u : FormVector k) (n : Index) (hn : n 0 % 2 ≠ 1) :
    mFourierCoeff (tiltedZeroFormVector u).val n = 0 := by
  rw [tiltedZeroFormVector_value_coeff, ite_eq_right]
  unfold tiltedLabel
  omega

theorem tiltedZeroFormVector_support {k : Phase} (u : FormVector k) (n : Index)
    (hn : n 0 % 2 ≠ 1 ∨ tiltedLabel n ≠ 0) : mFourierCoeff (tiltedZeroFormVector u).val n = 0 := by
  rcases hn with h | h
  · exact tiltedZeroFormVector_odd u n h
  · rw [tiltedZeroFormVector_value_coeff, ite_eq_right h]

theorem tiltedNonzeroFormVector_odd_support {k : Phase} (u : FormVector k)
    (hu : ∀ n : Index, n 0 % 2 ≠ 1 → mFourierCoeff u.val n = 0) (n : Index)
    (hn : n 0 % 2 ≠ 1 ∨ tiltedLabel n = 0) : mFourierCoeff (tiltedNonzeroFormVector u).val n = 0 := by
  rcases hn with h | h
  · simp [tiltedNonzeroFormVector_value_coeff, hu n h]
  · rw [tiltedNonzeroFormVector_value_coeff, ite_eq_left h]

theorem tiltedLabelFormVector_value_norm_sq {k : Phase} (u : FormVector k) :
    ‖u.val‖ ^ 2 = ‖(tiltedZeroFormVector u).val‖ ^ 2 + ‖(tiltedNonzeroFormVector u).val‖ ^ 2 :=
  tiltedL2_norm_sq _

theorem tiltedLabelFormVector_grad_norm_sq {k : Phase} (u : FormVector k) (j : Fin 3) :
    ‖u.grad j‖ ^ 2 = ‖(tiltedZeroFormVector u).grad j‖ ^ 2 + ‖(tiltedNonzeroFormVector u).grad j‖ ^ 2 :=
  tiltedL2_norm_sq _

/-- The tilted form is the sum of its zero-label and complementary
contributions since every strong-harmonic edge stays within one label. -/
theorem tiltedReferenceForm_label_split (u : FormVector sidePhase) (hm : ZeroAxialMean u.val) :
    tiltedReferenceForm (tiltedZeroFormVector u) + tiltedReferenceForm (tiltedNonzeroFormVector u) =
      tiltedReferenceForm u := by
  let row (v : FormVector sidePhase) (n : Index) : ℝ :=
    Real.pi ^ 2 * (tiltedDiagonal 0 (tiltedLabel n) (n 0) * ‖tiltedAmplitude v n‖ ^ 2 +
      2 * (49 / 25) * (conj (tiltedAmplitude v n) * tiltedAmplitude v (n - tiltedShift)).re)
  have hRows (v : FormVector sidePhase) (hv : ZeroAxialMean v.val) :
      HasSum (row v) (tiltedReferenceForm v) := by
    simpa only [row, zero_mul, sub_zero] using tiltedReference_shift_hasSum v hv 0
  have hz := hRows (tiltedZeroFormVector u) (tiltedZeroFormVector_zeroAxialMean u hm)
  have hc := hRows (tiltedNonzeroFormVector u) (tiltedNonzeroFormVector_zeroAxialMean u hm)
  have hPair (n : Index) :
      row (tiltedZeroFormVector u) n + row (tiltedNonzeroFormVector u) n = row u n := by
    simp only [row, tiltedAmplitude, tiltedZeroFormVector_value_coeff,
      tiltedNonzeroFormVector_value_coeff, tiltedLabel_sub_shift]
    by_cases h : tiltedLabel n = 0 <;> simp [h]
  exact ((hz.add hc).congr_fun (fun n => (hPair n).symm)).unique (hRows u hm)

private theorem tiltedLabel_sub_firstTransverse (n : Index) :
    tiltedLabel (n - g 0 1 0) = tiltedLabel n := by
  change 2 * (n 2 - 0) - (n 0 - 0) + 1 = 2 * n 2 - n 0 + 1
  simp

private theorem uniformOddPotential_integral_eq (f : CellL2) :
    (∫ x : Cell, uniformOddPotential x * ‖f x‖ ^ 2) =
      (47 / 30) * (‖f‖ ^ 2 - (inner ℂ f (characterL2Mul (g 0 1 0) f)).re) := by
  rw [Transverse.char_inner]
  have hi := (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  have hn := (mass_fourierCoeff f).symm.trans (mass_eq_norm f)
  calc
    _ = ∫ x : Cell, (47 / 30) * (‖f x‖ ^ 2 - cosine (g 0 1 0) x * ‖f x‖ ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by unfold uniformOddPotential; ring)
    _ = _ := by rw [integral_const_mul, integral_sub hi (Transverse.cos_integrable _ f), hn]

private theorem uniformOddPotential_cross_split (f : CellL2) :
    (inner ℂ f (characterL2Mul (g 0 1 0) f)).re =
      (inner ℂ (tiltedZeroL2 f) (characterL2Mul (g 0 1 0) (tiltedZeroL2 f))).re +
      (inner ℂ (tiltedNonzeroL2 f) (characterL2Mul (g 0 1 0) (tiltedNonzeroL2 f))).re := by
  have hz := Transverse.cross_sum (tiltedZeroL2 f) (g 0 1 0)
  have hc := Transverse.cross_sum (tiltedNonzeroL2 f) (g 0 1 0)
  symm
  refine ((hz.add hc).congr_fun (fun n => ?_)).unique (Transverse.cross_sum f (g 0 1 0))
  simp only [tiltedZeroL2_coeff, tiltedNonzeroL2_coeff, tiltedLabel_sub_firstTransverse]
  by_cases h : tiltedLabel n = 0 <;> simp [h]

/-- The potential retained on the odd comparison block depends only on
the first transverse coordinate and splits across the same tilted labels. -/
theorem uniformOddPotential_label_split {k : Phase} (u : FormVector k) :
    (∫ x : Cell, uniformOddPotential x * ‖u.val x‖ ^ 2) =
      (∫ x : Cell, uniformOddPotential x * ‖(tiltedZeroFormVector u).val x‖ ^ 2) +
      (∫ x : Cell, uniformOddPotential x * ‖(tiltedNonzeroFormVector u).val x‖ ^ 2) := by
  simp only [uniformOddPotential_integral_eq]
  change _ = (47 / 30) * (‖tiltedZeroL2 u.val‖ ^ 2 -
    (inner ℂ (tiltedZeroL2 u.val) (characterL2Mul (g 0 1 0) (tiltedZeroL2 u.val))).re) +
    (47 / 30) * (‖tiltedNonzeroL2 u.val‖ ^ 2 -
      (inner ℂ (tiltedNonzeroL2 u.val) (characterL2Mul (g 0 1 0) (tiltedNonzeroL2 u.val))).re)
  rw [tiltedL2_norm_sq u.val, uniformOddPotential_cross_split]
  ring

end PeriodicAcoustic.Class51
