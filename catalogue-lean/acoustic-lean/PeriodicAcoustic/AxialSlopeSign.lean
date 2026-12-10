import PeriodicAcoustic.FormPencil
import PeriodicAcoustic.CoerciveInverse
import Mathlib.Data.Int.Interval

/-! The Fourier sign test in the rescaling of a constant axial stiffness.
The sign is applied to all four coordinates of the weak gradient graph. -/

noncomputable section
open UnitAddTorus MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

private def flipped (s : Index → Bool) (n : Index) {α : Type*} [Neg α] (x : α) : α :=
  if s n then -x else x

private theorem norm_flipped (s : Index → Bool) (n : Index) (x : ℂ) : ‖flipped s n x‖ = ‖x‖ := by
  cases h : s n <;> simp [flipped,h]

private def signL2 (s : Index → Bool) (f : CellL2) : CellL2 :=
  synthesizeL2 (fun n => flipped s n (mFourierCoeff f n)) (by
    simpa only [norm_flipped] using (hasSum_sq_mFourierCoeff f).summable)

private theorem signL2_coeff (s : Index → Bool) (f : CellL2) (n : Index) :
    mFourierCoeff (signL2 s f) n = flipped s n (mFourierCoeff f n) := fourierCoeff_synthesizeL2 ..

private theorem signL2_norm (s : Index → Bool) (f : CellL2) : ‖signL2 s f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← mass_eq_norm,mass,signL2_coeff,norm_flipped]

/-- Multiply each Fourier coefficient of both the value and its shifted
derivatives by the chosen sign. -/
def fourierSignGraph (k : Phase) (s : Index → Bool) (u : formGraph k) : formGraph k :=
  ⟨WithLp.toLp 2 (fun t => signL2 s (u.1 t)), (mem_formGraph k _).mpr (by
    intro j n
    change mFourierCoeff (signL2 s (u.1 (some j))) n = _ * mFourierCoeff (signL2 s (u.1 none)) n
    simp only [signL2_coeff,(mem_formGraph k _).mp u.property j n]
    cases h : s n <;> simp [flipped,h])⟩

theorem fourierSignGraph_value_coeff (k : Phase) (s : Index → Bool) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (fourierSignGraph k s u)) n =
      if s n then -mFourierCoeff (formGraphValue k u) n else mFourierCoeff (formGraphValue k u) n :=
  signL2_coeff s (formGraphValue k u) n

theorem fourierSignGraph_norm (k : Phase) (s : Index → Bool) (u : formGraph k) :
    ‖fourierSignGraph k s u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [formGraph_norm_sq,formGraph_norm_sq]
  change ‖signL2 s _‖^2 + ∑ j, ‖signL2 s _‖^2 = _
  simp only [signL2_norm]
  rfl

private theorem hasSum_sign_inner (s : Index → Bool) (f : CellL2) :
    HasSum (fun n => flipped s n (‖mFourierCoeff f n‖^2)) (inner ℂ (signL2 s f) f).re := by
  have h : HasSum (fun n => conj (mFourierCoeff (signL2 s f) n) * mFourierCoeff f n)
      (inner ℂ (signL2 s f) f) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff (signL2 s f) f
  refine (Complex.hasSum_re h).congr_fun (fun n => ?_)
  rw [signL2_coeff]
  cases hh : s n <;> simp [flipped,hh,Complex.sq_norm,Complex.normSq_apply]

/-- The lower bound is in physical units and requires only the shifted first derivatives of u. -/
theorem axial_gap_sign_test (k : Phase) (j : Fin 3) (μ δ : ℝ)
    (hgap : ∀ n : Index, δ ≤ |momentum k n j ^ 2 - μ|) (u : formGraph k) :
    let s := fun n => decide (momentum k n j ^ 2 < μ)
    let v := fourierSignGraph k s u
    δ * ‖formGraphValue k u‖^2 ≤ (inner ℂ (formGraphGrad k j v) (formGraphGrad k j u)).re -
      μ * (inner ℂ (formGraphValue k v) (formGraphValue k u)).re := by
  let s := fun n => decide (momentum k n j ^ 2 < μ)
  let g := formGraphGrad k j u
  let f := formGraphValue k u
  have hi := (hasSum_sign_inner s g).sub ((hasSum_sign_inner s f).mul_left μ)
  have hl : HasSum (fun n => δ * ‖mFourierCoeff f n‖^2) (δ * ‖f‖^2) := by
    have h : HasSum (fun n => ‖mFourierCoeff f n‖^2) (‖f‖^2) := by
      rw [← mass_eq_norm]
      exact (hasSum_sq_mFourierCoeff f).summable.hasSum
    exact h.mul_left δ
  apply hasSum_le _ hl hi
  intro n
  have hc : mFourierCoeff g n = (momentum k n j : ℂ) * mFourierCoeff f n :=
    (mem_formGraph k _).mp u.property j n
  have h := mul_le_mul_of_nonneg_right (hgap n) (sq_nonneg ‖mFourierCoeff f n‖)
  change _ ≤ flipped s n (‖mFourierCoeff g n‖ ^ 2) - μ * flipped s n (‖mFourierCoeff f n‖ ^ 2)
  rw [hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  by_cases hn : momentum k n j ^ 2 < μ
  · rw [abs_of_neg (sub_neg.mpr hn)] at h
    simp only [flipped,s,decide_eq_true hn,ite_true]
    linarith only [h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hn))] at h
    simpa [flipped,s,hn,sub_mul] using h

/-- Abstract background energy on the actual weak graph. The unbounded axial
operator is tested solely through its quadratic form. -/
theorem axial_gap_le_rescaled_energy (k : Phase) (j : Fin 3) {μ δ r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (H : formGraph k →L[ℂ] formGraph k) (hH : ComplexCoercive H c)
    (hgap : ∀ n : Index, δ ≤ |momentum k n j ^ 2 - μ|)
    (u : formGraph k) (hu : ‖formGraphValue k u‖ = 1)
    (heq : ∀ v : formGraph k, inner ℂ (formGraphGrad k j v) (formGraphGrad k j u) +
      (r : ℂ) * inner ℂ v (H u) = (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u)) :
    δ ≤ r * (‖H‖ / c) * (inner ℂ u (H u)).re := by
  let s := fun n => decide (momentum k n j ^ 2 < μ)
  let v := fourierSignGraph k s u
  have hg := axial_gap_sign_test k j μ δ hgap u
  change δ * ‖formGraphValue k u‖^2 ≤ (inner ℂ (formGraphGrad k j v) _).re -
    μ * (inner ℂ (formGraphValue k v) _).re at hg
  rw [hu,one_pow,mul_one] at hg
  have he := congrArg Complex.re (heq v)
  simp only [Complex.add_re,Complex.re_ofReal_mul] at he
  have hmix : -(inner ℂ v (H u)).re ≤ ‖H‖ * ‖u‖^2 := calc
    _ ≤ ‖inner ℂ v (H u)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖v‖ * ‖H u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖H‖ * ‖u‖) := mul_le_mul_of_nonneg_left (H.le_opNorm u) (norm_nonneg _)
    _ = ‖H‖ * ‖u‖^2 := by rw [fourierSignGraph_norm]; ring
  have hc' : ‖u‖^2 ≤ (inner ℂ u (H u)).re / c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hH u)
  calc δ ≤ r * -(inner ℂ v (H u)).re := by linarith
       _ ≤ r * (‖H‖ * ((inner ℂ u (H u)).re / c)) := mul_le_mul_of_nonneg_left
         (hmix.trans (mul_le_mul_of_nonneg_left hc' (norm_nonneg H))) hr
       _ = _ := by ring

/-- The Riesz representative on the shifted graph of the principal energy
plus a bounded zero-order operator. A real potential shifted above a
positive constant satisfies the lower-bound hypothesis below. -/
def axialBackgroundOperator (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2) (k : Phase) :
    formGraph k →L[ℂ] formGraph k :=
  (∑ i, ∑ j, (formGraphGrad k i).adjoint.comp ((fieldEntryCLM A hA i j).comp (formGraphGrad k j))) +
    (formGraphValue k).adjoint.comp (W.comp (formGraphValue k))

theorem inner_axialBackgroundOperator (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    (k : Phase) (v u : formGraph k) :
    inner ℂ v (axialBackgroundOperator A hA W k u) =
      weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
        inner ℂ (formGraphValue k v) (W (formGraphValue k u)) := by
  simp only [axialBackgroundOperator,add_apply,sum_apply,ContinuousLinearMap.comp_apply,
    inner_add_right,inner_sum,ContinuousLinearMap.adjoint_inner_right,weakForm_eq_fieldEntryCLM A hA]
  rfl

theorem axialBackgroundOperator_coercive (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    {a b : ℝ} (hell : RealElliptic A a) (hW : ComplexCoercive W b) (k : Phase) :
    ComplexCoercive (axialBackgroundOperator A hA W k) (min a b) := by
  intro u
  let v := formGraphEquiv k u
  have hf := weakForm_floor hA hell v
  rw [kinetic,(gradient_parseval k v.val v.grad v.grad_coeff).tsum_eq] at hf
  simp_rw [← mass_fourierCoeff,mass_eq_norm] at hf
  rw [inner_axialBackgroundOperator,Complex.add_re,formGraph_norm_sq,mul_add]
  change min a b * ‖v.val‖^2 + min a b * (∑ j, ‖v.grad j‖^2) ≤ _
  have hm := (mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg ‖v.val‖)).trans (hW v.val)
  have hg := (mul_le_mul_of_nonneg_right (min_le_left a b)
    (Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖v.grad j‖))).trans hf
  exact (add_le_add hm hg).trans_eq (add_comm _ _)

/-- Physical C196 sign estimate, uniform in the branch, eigenvector, energy
and rescaling r at this phase. The constant may depend on the material,
zero-order term and phase. -/
theorem axial_physical_gap_sign_bound (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic A a) (hW : ComplexCoercive W b)
    (k : Phase) (j : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r μ δ : ℝ), 0 ≤ r →
      (∀ n : Index, δ ≤ |momentum k n j ^ 2 - μ|) →
      ∀ u : FormVector k, ‖u.val‖ = 1 →
      (∀ v : FormVector k, inner ℂ (v.grad j) (u.grad j) +
        (r : ℂ) * (weakForm A v u + inner ℂ v.val (W u.val)) = (μ : ℂ) * inner ℂ v.val u.val) →
      δ ≤ r * C * (weakForm A u u + inner ℂ u.val (W u.val)).re := by
  let H := axialBackgroundOperator A hA W k
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  have hH := axialBackgroundOperator_coercive A hA W hell hW k
  refine ⟨max 1 (‖H‖/c), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro r μ δ hr hgap u hu heq
  let ug := (formGraphEquiv k).symm u
  have h := axial_gap_le_rescaled_energy k j hr hc H hH hgap ug hu (fun v => by
    rw [show H = axialBackgroundOperator A hA W k from rfl,inner_axialBackgroundOperator]
    exact heq (formGraphEquiv k v))
  have hnon : 0 ≤ (inner ℂ ug (H ug)).re := (mul_nonneg hc.le (sq_nonneg _)).trans (hH ug)
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 (‖H‖/c)) hr)
    hnon).trans_eq ?_)
  rw [show H = axialBackgroundOperator A hA W k from rfl,inner_axialBackgroundOperator]
  rfl

/-- Any bounded zero-order operator admits a common positive mass shift. -/
theorem axial_shifted_zeroOrder_coercive (W : CellL2 →L[ℂ] CellL2) :
    ComplexCoercive (W + ((‖W‖ + 1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)) 1 := by
  intro u
  have hmix : -(inner ℂ u (W u)).re ≤ ‖W‖ * ‖u‖^2 := calc
    _ ≤ ‖inner ℂ u (W u)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖u‖ * ‖W u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖W‖ * ‖u‖) := mul_le_mul_of_nonneg_left (W.le_opNorm u) (norm_nonneg _)
    _ = _ := by ring
  simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right,Complex.add_re,
    Complex.re_ofReal_mul,one_mul]
  rw [show (inner ℂ u u).re = ‖u‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm]
  linarith only [hmix]

/-- Distinct axial stiffness values; transverse Fourier indices have no effect. -/
def axialSquareValues (κ : ℝ) : Set ℝ := Set.range (fun m : ℤ => (2 * Real.pi * (m : ℝ) + κ)^2)

theorem axialSquareValues_mem (k : Phase) (j : Fin 3) (n : Index) :
    momentum k n j ^ 2 ∈ axialSquareValues (k j) := ⟨n j,rfl⟩

theorem axialSquareValues_finite_below (κ B : ℝ) : (axialSquareValues κ ∩ Set.Iic B).Finite := by
  let D : Set ℤ := Set.Icc ⌈(-Real.sqrt B - κ) / (2*Real.pi)⌉ ⌊(Real.sqrt B - κ)/(2*Real.pi)⌋
  have hD : D.Finite := Set.finite_Icc ..
  refine (hD.image (fun m : ℤ => (2 * Real.pi * (m:ℝ) + κ)^2)).subset ?_
  rintro y ⟨⟨m,rfl⟩,hy⟩
  refine ⟨m,?_,rfl⟩
  have h := abs_le.mp (Real.abs_le_sqrt (show (2*Real.pi*(m:ℝ)+κ)^2 ≤ B from hy))
  have hp : 0 < 2*Real.pi := by positivity
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hp).mpr (by linarith [h.1])),
    Int.le_floor.mpr ((le_div_iff₀ hp).mpr (by linarith [h.2]))⟩

theorem axialSquareValues_isClosed (κ : ℝ) : IsClosed (axialSquareValues κ) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hF := (axialSquareValues_finite_below κ (x+1)).isClosed
  have hxF : x ∈ (axialSquareValues κ ∩ Set.Iic (x+1))ᶜ := fun hx' => hx hx'.1
  filter_upwards [hF.isOpen_compl.mem_nhds hxF,gt_mem_nhds (show x < x+1 by linarith)] with y hy hlt
  exact fun hmem => hy ⟨hmem,le_of_lt hlt⟩

theorem axialSquareValues_gap {κ x : ℝ} (hx : x ∉ axialSquareValues κ) :
    ∃ δ > 0, ∀ y ∈ axialSquareValues κ, δ ≤ |y - x| := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (axialSquareValues_isClosed κ).isOpen_compl x hx
  refine ⟨δ,hδ,fun y hy => le_of_not_gt (fun h => ?_)⟩
  exact hsub (show y ∈ Metric.ball x δ by rwa [Metric.mem_ball,Real.dist_eq]) hy

theorem axialSquareValues_disjoint : Disjoint (axialSquareValues 0) (axialSquareValues Real.pi) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨m,rfl⟩ ⟨n,hn⟩
  have h := (sq_eq_sq_iff_eq_or_eq_neg.mp hn)
  have hcancel : (2*(n:ℝ)+1 = 2*(m:ℝ)) ∨ (2*(n:ℝ)+1 = -(2*(m:ℝ))) := by
    rcases h with h | h
    · left
      apply mul_left_cancel₀ Real.pi_pos.ne'
      linarith only [h]
    · right
      apply mul_left_cancel₀ Real.pi_pos.ne'
      linarith only [h]
  have hz : (2*n+1=2*m) ∨ (2*n+1= -(2*m)) := by exact_mod_cast hcancel
  omega

/-- Constant unit change in the j-th diagonal entry, at zero Fourier frequency. -/
def axialStiffnessField (j : Fin 3) : Field := fun _ i l => if i = j then (if l = j then 1 else 0) else 0

theorem axialStiffnessField_bounded (j : Fin 3) : BoundedField (axialStiffnessField j) where
  measurable _ _ := aestronglyMeasurable_const
  bound := ⟨1,fun i l => Filter.Eventually.of_forall (fun _ => by
    by_cases hi : i = j <;> by_cases hl : l = j <;> simp [axialStiffnessField,hi,hl])⟩

theorem weakForm_axialStiffnessField (j : Fin 3) {k : Phase} (v u : FormVector k) :
    weakForm (axialStiffnessField j) v u = inner ℂ (v.grad j) (u.grad j) := by
  have hpoint (x : Cell) : pairing (axialStiffnessField j) x (fun i => v.grad i x) (fun l => u.grad l x) =
      inner ℂ (v.grad j x) (u.grad j x) := by
    simp [pairing,axialStiffnessField,ite_mul,apply_ite]
  simp only [weakForm,hpoint,L2.inner_def]

theorem axialStiffnessField_symmetric (j : Fin 3) (x : Cell) (i l : Fin 3) :
    axialStiffnessField j x i l = axialStiffnessField j x l i := by
  by_cases hi : i = j <;> by_cases hl : l = j <;> simp [axialStiffnessField,hi,hl]

theorem axialStiffnessField_real_pairing (j : Fin 3) (x : Cell) (v : Fin 3 → ℝ) :
    (∑ i, ∑ l, axialStiffnessField j x i l * (v i * v l)) = v j ^ 2 := by
  simp [axialStiffnessField,ite_mul,pow_two]

theorem axial_add_nonneg_elliptic (A : Field) {a s : ℝ} (hell : RealElliptic A a)
    (j : Fin 3) (hs : 0 ≤ s) :
    RealElliptic (fun x i l => A x i l + s * axialStiffnessField j x i l) a := by
  intro x v
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,axialStiffnessField_real_pairing]
  exact (hell x v).trans (le_add_of_nonneg_right (mul_nonneg hs (sq_nonneg _)))

end PeriodicAcoustic
