import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.InertiaR159
import PeriodicAcoustic.Class49

/-! Transport of physical inertia brackets to nearby coefficients, with the
literal R159 benchmark and its twenty-one normalized real phases. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Inertia

attribute [local instance] circleHaarMeasureSpace

def matrixValue (A : Field) (x : Cell) (v : Fin 3 → ℝ) :=
  ∑ i, ∑ j, A x i j * (v i * v j)

/-- Pointwise relative order on real test vectors. -/
def RelativeOrder (A B : Field) (r : ℝ) : Prop :=
  ∀ x v, (1-r) * matrixValue A x v ≤ matrixValue B x v ∧
    matrixValue B x v ≤ (1+r) * matrixValue A x v

private theorem real_pairing (A : Field) (x : Cell) (z : Fin 3 → ℂ) :
    (pairing A x z z).re = matrixValue A x (fun i => (z i).re) +
      matrixValue A x (fun i => (z i).im) := by
  have hinner (c : ℝ) (a b : ℂ) :
      ((c : ℂ) * inner ℂ a b).re = c * (a.re * b.re + a.im * b.im) := by
    simp [RCLike.inner_apply, Complex.mul_re, mul_comm]
  simp only [pairing, matrixValue, Complex.re_sum, hinner, mul_add, Finset.sum_add_distrib]

private theorem integral_pairing (A : Field) (hA : BoundedField A) {k : Phase} (u : FormVector k) :
    Integrable (fun x => pairing A x (fun i => u.grad i x) (fun i => u.grad i x)) := by
  obtain ⟨b, hb⟩ := hA.bound
  apply integrable_finsetSum _; intro i _
  apply integrable_finsetSum _; intro j _
  apply (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)
  · simpa using hb i j

/-- Pointwise order transports to weak forms, also on complex-valued functions. -/
theorem RelativeOrder.weakForms {A B : Field} {r : ℝ} (ho : RelativeOrder A B r)
    (hA : BoundedField A) (hB : BoundedField B) {k : Phase} (u : FormVector k) :
    (1-r) * (weakForm A u u).re ≤ (weakForm B u u).re ∧
      (weakForm B u u).re ≤ (1+r) * (weakForm A u u).re := by
  have hp (x : Cell) (z : Fin 3 → ℂ) :
      (1-r) * (pairing A x z z).re ≤ (pairing B x z z).re ∧
         (pairing B x z z).re ≤ (1+r) * (pairing A x z z).re := by
    rw [real_pairing A, real_pairing B, mul_add, mul_add]
    have hx := ho x (fun i => (z i).re)
    have hy := ho x (fun i => (z i).im)
    exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
  unfold weakForm
  rw [← RCLike.re_eq_complex_re, ← integral_re (integral_pairing A hA u),
    ← integral_re (integral_pairing B hB u),
    ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono ((integral_pairing A hA u).re.const_mul _) (integral_pairing B hB u).re
    (fun x => (hp x _).1), integral_mono (integral_pairing B hB u).re
    ((integral_pairing A hA u).re.const_mul _) (fun x => (hp x _).2)⟩

/-- Under relative form order the same negative trials and positive exterior
complement exclude the contracted interval at the original phase. -/
theorem omitted_of_relative_comparisons {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] {A B : Field} (hA : BoundedField A) (hB : BoundedField B)
    (hs : ∀ x i j, B x i j = B x j i) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (ho : RelativeOrder A B r) (k : Phase) (l h : ℝ)
    (J : F →ₗ[ℂ] formGraph 0) (O : formGraph 0 →ₗ[ℂ] F)
    (hneg : ∀ v : F, v ≠ 0 → (inner ℂ (J v) (formPencil A hA l k (J v))).re < 0)
    (hpos : ∀ u : formGraph 0, u ≠ 0 → O u = 0 → 0 < (inner ℂ u (formPencil A hA h k u)).re)
    (E : ℝ) (hE : E ∈ Set.Icc ((1+r)*l) ((1-r)*h)) : ¬ Present B k E := by
  apply omitted_of_comparisons B hB hs k _ _ J O _ _ E hE
  · intro v hv
    have ht := hneg v hv
    have hc := (ho.weakForms hA hB (formGraphEquiv k (formGraphShift 0 k (J v)))).2
    simp only [inner_formPencil_physical, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ht ⊢
    nlinarith only [hc, mul_lt_mul_of_pos_left ht (show 0 < 1+r by linarith)]
  · intro u hu hO
    have ht := hpos u hu hO
    have hc := (ho.weakForms hA hB (formGraphEquiv k (formGraphShift 0 k u))).1
    simp only [inner_formPencil_physical, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ht ⊢
    nlinarith only [hc, mul_pos (sub_pos.mpr h1) ht]

namespace R159

/-- Exact unmatched family in coordinates (t,x,z), with the original Class 49 axial entry. -/
def etaField (η : ℝ) : Field := fun x i j =>
  if i = j then
    if i = 0 then Class49.alpha x
    else if i = 1 then 1 + η * Class49.cosine (Class49.g 1 0 0) x
    else 1 - η * Class49.cosine (Class49.g 1 0 0) x
  else 0

theorem etaField_symmetric (η : ℝ) (x : Cell) (i j : Fin 3) : etaField η x i j = etaField η x j i := by
  by_cases h : i = j
  · rw [h]
  · simp [etaField, h, Ne.symm h]

theorem etaField_bounded (η : ℝ) : BoundedField (etaField η) := by
  have hc : Continuous (Class49.cosine (Class49.g 1 0 0)) :=
    Complex.continuous_re.comp (mFourier _).continuous
  have ha : Continuous Class49.alpha := by
    have he : Class49.alpha = fun x => Class49.tensor.field x 0 0 := funext (fun x => (Class49.field_axial x).symm)
    rw [he]
    exact Class49.tensor.field_continuous 0 0
  have cont (i j : Fin 3) : Continuous (fun x => etaField η x i j) := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;> by_cases h1 : i = 1 <;>
        simp [etaField, hi, h1] <;> fun_prop
    · simpa [etaField, hij] using (continuous_const : Continuous (fun _ : Cell => (0 : ℝ)))
  let f (i j : Fin 3) : C(Cell, ℝ) := ⟨_, cont i j⟩
  refine ⟨fun i j => (cont i j).aestronglyMeasurable, ?_⟩
  refine ⟨∑ i, ∑ j, ‖f i j‖, fun i j => Filter.Eventually.of_forall fun x => ?_⟩
  have h1 : ‖f i j‖ ≤ ∑ t, ‖f i t‖ := Finset.single_le_sum (fun t _ => norm_nonneg (f i t)) (Finset.mem_univ j)
  exact ((f i j).norm_coe_le_norm x).trans (h1.trans (Finset.single_le_sum
    (fun q _ => Finset.sum_nonneg fun t _ => norm_nonneg (f q t)) (Finset.mem_univ i)))

def base : Field := etaField (1/10)
def phase (i : Fin 21) (j : Fin 3) : ℝ :=
  Real.pi/8 * (![((row i).pt : ℝ), (row i).px, (row i).pz] j)

/-- The two full-operator subspace bounds still to be derived from the
large comparison matrices and their exterior estimates for each row. -/
def BaseBrackets (i : Fin 21) : Prop :=
  ∃ (J : (Fin (row i).commonCount → ℂ) →ₗ[ℂ] formGraph 0)
    (O : formGraph 0 →ₗ[ℂ] (Fin (row i).commonCount → ℂ)),
    (∀ v, v ≠ 0 → (inner ℂ (J v)
      (formPencil base (etaField_bounded (1/10)) (Real.pi^2 * (lower i : ℝ)) (phase i) (J v))).re < 0) ∧
    (∀ u, u ≠ 0 → O u = 0 → 0 < (inner ℂ u
      (formPencil base (etaField_bounded (1/10)) (Real.pi^2 * (upper i : ℝ)) (phase i) u)).re)

/-- The original row's supplied phase omits every energy of its expanded
interval, once the two full-operator comparisons have been proved. -/
theorem omitted_at_row_phase (i : Fin 21) (hi : BaseBrackets i) (x : ℝ)
    (hl : (lower i : ℝ) ≤ x) (hu : x ≤ (upper i : ℝ)) : ¬ Present base (phase i) (Real.pi^2*x) := by
  obtain ⟨J,O,hn,hp⟩ := hi
  exact omitted_of_comparisons base (etaField_bounded (1/10)) (etaField_symmetric (1/10)) (phase i) _
    _ J O hn hp _ ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _), mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩

theorem noFlat_fixed_of_baseBrackets (hb : ∀ i, BaseBrackets i)
    (hprev : ∀ x : ℝ, 0 ≤ x → x ≤ 8280/100 → ∃ k, ¬ Present base k (Real.pi^2*x)) :
    NoFlatOn base (Set.Icc 0 (Real.pi^2 * (endpoint : ℝ))) := by
  intro E hE
  have hpi : 0 < Real.pi^2 := by positivity
  let x := E / Real.pi^2
  have he : E = Real.pi^2*x := by unfold x; field_simp
  rw [he]
  apply noFlat_of_row_omissions base hprev (fun i t hl hr =>
    ⟨phase i, omitted_at_row_phase i (hb i) t hl hr⟩) x
  · exact div_nonneg hE.1 hpi.le
  · exact (div_le_iff₀ hpi).mpr (by linarith [hE.2])

/-- Conditional on the actual 21 base brackets, every symmetric bounded
field in the specified pointwise relative range omits [82.80,88.80]π². -/
theorem noFlat_relative_of_baseBrackets (hb : ∀ i, BaseBrackets i) (B : Field) (hB : BoundedField B)
    (hs : ∀ x i j, B x i j = B x j i) (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ (radius : ℝ))
    (ho : RelativeOrder base B r) :
    NoFlatOn B (Set.Icc (Real.pi^2*(8280/100)) (Real.pi^2*(8880/100))) := by
  intro E hE
  have hpi : 0 < Real.pi^2 := by positivity
  let x := E / Real.pi^2
  have he : E = Real.pi^2 * x := by unfold x; field_simp
  have hlo : 8280/100 ≤ x := (le_div_iff₀ hpi).mpr (by linarith [hE.1])
  have hhi : x ≤ 8880/100 := (div_le_iff₀ hpi).mpr (by linarith [hE.2])
  obtain ⟨i, hl, hh⟩ := covers_shrunk r x hr hlo hhi
  obtain ⟨J, O, hn, hp⟩ := hb i
  have hr1 : r < 1 := hr.trans_lt (by exact_mod_cast (show radius < 1 by decide +kernel))
  refine ⟨phase i, omitted_of_relative_comparisons (etaField_bounded (1/10)) hB hs hr0 hr1 ho
    (phase i) _ _ J O hn hp E ?_⟩
  rw [he]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hl hpi.le],
    by nlinarith only [mul_le_mul_of_nonneg_left hh hpi.le]⟩

end R159
end PeriodicAcoustic.Inertia
