import PeriodicAcoustic.AxialSlopeSign

/-! The determinant path uses only the active-coordinate part of the
weak graph norm. Those individual components are preserved by Fourier signs. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class214

attribute [local instance] circleHaarMeasureSpace

open private signL2 signL2_norm from PeriodicAcoustic.AxialSlopeSign
open private pairing_integrable from PeriodicAcoustic.WeakFibre

private theorem fourierSignGraph_value_norm (k : Phase) (s : Index → Bool) (u : formGraph k) :
    ‖formGraphValue k (fourierSignGraph k s u)‖ = ‖formGraphValue k u‖ := by
  exact signL2_norm s (formGraphValue k u)

private theorem fourierSignGraph_grad_norm (k : Phase) (s : Index → Bool) (u : formGraph k)
    (i : Fin 3) :
    ‖formGraphGrad k i (fourierSignGraph k s u)‖ = ‖formGraphGrad k i u‖ := by
  exact signL2_norm s (formGraphGrad k i u)

private theorem active_pairing_floor (A : Field) (I : Finset (Fin 3)) {a : ℝ}
    (hA : ∀ x (v : Fin 3 → ℝ), a * (∑ i ∈ I, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j))
    (x : Cell) (v : Fin 3 → ℂ) :
    a * (∑ i ∈ I, ‖v i‖ ^ 2) ≤ (pairing A x v v).re := by
  have h₁ := hA x (fun i => (v i).re)
  have h₂ := hA x (fun i => (v i).im)
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hinner (c : ℝ) (z w : ℂ) :
      ((c : ℂ) * inner ℂ z w).re = c * (z.re * w.re + z.im * w.im) := by
    simp [RCLike.inner_apply, Complex.mul_re, mul_comm]
  simpa only [pairing, Complex.re_sum, hinner, hnorm, mul_add, Finset.sum_add_distrib]
    using add_le_add h₁ h₂

private theorem active_weakForm_floor (A : Field) (hB : BoundedField A)
    (I : Finset (Fin 3)) {a : ℝ}
    (hA : ∀ x (v : Fin 3 → ℝ), a * (∑ i ∈ I, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j))
    {k : Phase} (u : FormVector k) :
    a * (∑ i ∈ I, ‖u.grad i‖ ^ 2) ≤ (weakForm A u u).re := by
  have hi (j : Fin 3) : Integrable (fun x => ‖u.grad j x‖ ^ 2) :=
    (Lp.memLp (u.grad j)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hn (j : Fin 3) : ‖u.grad j‖ ^ 2 = ∫ x, ‖u.grad j x‖ ^ 2 := by
    rw [← mass_eq_norm,mass_fourierCoeff]
  simp_rw [hn]
  change _ ≤ RCLike.re (∫ x, pairing A x (fun i => u.grad i x) (fun j => u.grad j x))
  rw [← integral_re (pairing_integrable hB u.grad u.grad),
    ← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ (fun i _ => hi i)).const_mul a)
    (pairing_integrable hB u.grad u.grad).re (fun x => active_pairing_floor A I hA x _)

private theorem fieldEntryCLM_apply_eq_zero (A : Field) (hB : BoundedField A) (i j : Fin 3)
    (hzero : ∀ x, A x i j = 0) (f : CellL2) :
    fieldEntryCLM A hB i j f = 0 := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hB i j f, Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx hz
  simp only [hx,hzero,Complex.ofReal_zero,zero_mul,hz,Pi.zero_apply]

/-- Actual active weak graph contribution satisfies the sign comparison
uniformly with just its active-coordinate ellipticity and bounded mass shift. -/
theorem active_graph_fourierSign_bound (A : Field) (hB : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (I : Finset (Fin 3)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSupported : ∀ x i j, i ∉ I ∨ j ∉ I → A x i j = 0)
    (hEll : ∀ x (v : Fin 3 → ℝ), a * (∑ i ∈ I, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j))
    (hW : ComplexCoercive W b) (k : Phase) :
    let H := axialBackgroundOperator A hB W k;
    ∃ C > 0, (∀ u, 0 ≤ (inner ℂ u (H u)).re) ∧
      ∀ u s, -(inner ℂ (fourierSignGraph k s u) (H u)).re ≤ C*(inner ℂ u (H u)).re := by
  let H := axialBackgroundOperator A hB W k
  let B := ∑ i, ∑ j, ‖fieldEntryCLM A hB i j‖
  let Q (u : formGraph k) := ‖formGraphValue k u‖^2 + ∑ i ∈ I, ‖formGraphGrad k i u‖^2
  let c := min a b
  let C := (B+‖W‖+1)/c
  have hc : 0 < c := lt_min ha hb
  have hBpos : 0 ≤ B := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
  have hC : 0 < C := by dsimp [C]; positivity
  have hQ (u : formGraph k) : 0 ≤ Q u :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hv (u : formGraph k) : ‖formGraphValue k u‖^2 ≤ Q u :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hg (u : formGraph k) (i : Fin 3) (hi : i ∈ I) : ‖formGraphGrad k i u‖^2 ≤ Q u :=
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖formGraphGrad k j u‖) hi).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hdiag (u : formGraph k) : c*Q u ≤ (inner ℂ u (H u)).re := by
    have hh := active_weakForm_floor A hB I hEll (formGraphEquiv k u)
    have hmass := hW (formGraphValue k u)
    rw [show H = axialBackgroundOperator A hB W k from rfl,
      inner_axialBackgroundOperator,Complex.add_re]
    unfold Q
    rw [mul_add,add_comm]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left a b) (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans hh)
      ((mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg _)).trans hmass)
  refine ⟨C,hC,(fun u => (mul_nonneg hc.le (hQ u)).trans (hdiag u)),?_⟩
  intro u s
  let v := fourierSignGraph k s u
  have hpairs (i j : Fin 3) :
      ‖inner ℂ (formGraphGrad k i v) (fieldEntryCLM A hB i j (formGraphGrad k j u))‖ ≤
        ‖fieldEntryCLM A hB i j‖ * Q u := by
    by_cases h : i ∈ I ∧ j ∈ I
    · have hprod : ‖formGraphGrad k i u‖ * ‖formGraphGrad k j u‖ ≤ Q u := by
        nlinarith only [hg u i h.1,hg u j h.2,
          sq_nonneg (‖formGraphGrad k i u‖-‖formGraphGrad k j u‖)]
      calc
        _ ≤ ‖formGraphGrad k i v‖ * ‖fieldEntryCLM A hB i j (formGraphGrad k j u)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖formGraphGrad k i v‖ *
            (‖fieldEntryCLM A hB i j‖*‖formGraphGrad k j u‖) :=
          mul_le_mul_of_nonneg_left ((fieldEntryCLM A hB i j).le_opNorm _) (norm_nonneg _)
        _ = ‖fieldEntryCLM A hB i j‖ * (‖formGraphGrad k i u‖*‖formGraphGrad k j u‖) := by
          rw [fourierSignGraph_grad_norm]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    · have hz := fieldEntryCLM_apply_eq_zero A hB i j
        (fun x => hSupported x i j (not_and_or.mp h)) (formGraphGrad k j u)
      rw [hz,inner_zero_right,norm_zero]
      exact mul_nonneg (norm_nonneg _) (hQ u)
  have hform : ‖weakForm A (formGraphEquiv k v) (formGraphEquiv k u)‖ ≤ B*Q u := by
    rw [weakForm_eq_fieldEntryCLM A hB]
    calc
      _ ≤ ∑ i, ‖∑ j, inner ℂ (formGraphGrad k i v) (fieldEntryCLM A hB i j (formGraphGrad k j u))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖fieldEntryCLM A hB i j‖*Q u := by
        gcongr with i _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpairs i j)
      _ = _ := by simp only [B,Finset.sum_mul]
  have hmass : ‖inner ℂ (formGraphValue k v) (W (formGraphValue k u))‖ ≤ ‖W‖*Q u := calc
      _ ≤ ‖formGraphValue k v‖*‖W (formGraphValue k u)‖ := norm_inner_le_norm _ _
      _ ≤ ‖formGraphValue k v‖*(‖W‖*‖formGraphValue k u‖) :=
        mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)
      _ = ‖W‖*‖formGraphValue k u‖^2 := by rw [fourierSignGraph_value_norm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv u) (norm_nonneg _)
  have htest : -(inner ℂ v (H u)).re ≤ (B+‖W‖+1)*Q u := calc
      _ ≤ ‖inner ℂ v (H u)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ B*Q u + ‖W‖*Q u := by
        rw [show H = axialBackgroundOperator A hB W k from rfl,inner_axialBackgroundOperator]
        exact (norm_add_le _ _).trans (add_le_add hform hmass)
      _ ≤ _ := by nlinarith only [hQ u]
  exact htest.trans (by
    have h := mul_le_mul_of_nonneg_left (hdiag u) hC.le
    have heq : C*(c*Q u) = (B+‖W‖+1)*Q u := by
      dsimp only [C]
      field_simp
    rwa [heq] at h)

end PeriodicAcoustic.Class214
