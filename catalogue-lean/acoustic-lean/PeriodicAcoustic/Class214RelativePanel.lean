import PeriodicAcoustic.AffineRellichInputs
import PeriodicAcoustic.PotentialFibre
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The finite branch panel uses the common local form floor and the exact
speed of the two-coefficient perturbation. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class214

/-- Output of the standard Rellich analytic branch theorem for a common
domain form with one affine and one analytic scalar coefficient.
The local differentiated form identity is expressed in its physical graph. -/
structure PathRellichBranches (A B D : Field) (β : ℝ → ℝ)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (I : Set ℝ) where
  energy : ℕ → ℝ → ℝ
  state : ℕ → ℝ → formGraph k
  analytic : ∀ i, AnalyticOnNhd ℝ (energy i) I
  normalized : ∀ i s, s ∈ I → ‖formGraphValue k (state i s)‖ = 1
  equation : ∀ i s, s ∈ I → ∀ v : formGraph k,
    weakForm (affineField (affineField A B s) D (β s))
      (formGraphEquiv k v) (formGraphEquiv k (state i s)) +
      inner ℂ (formGraphValue k v) (W (formGraphValue k (state i s))) =
        (energy i s : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k (state i s))
  speed : ∀ i s, s ∈ I →
    HasDerivAt (energy i)
      ((weakForm B (formGraphEquiv k (state i s)) (formGraphEquiv k (state i s))).re +
        deriv β s * (weakForm D (formGraphEquiv k (state i s)) (formGraphEquiv k (state i s))).re) s
  enumerates : ∀ s ∈ I, ∀ E,
    PresentWithPotential (affineField (affineField A B s) D (β s)) W k E ↔ ∃ i, energy i s = E
  finite_sublevel : ∀ s ∈ I, ∀ E : ℝ, {i | energy i s ≤ E}.Finite

/-- External input from Kato's type-(B) version of Rellich's theorem
(Chapter VII, Remark 4.22). All its data concern the analytic family on the
common compactly embedded Bloch form domain. -/
def PathRellichTheorem : Prop :=
  ∀ (A B D : Field) (_ : BoundedField A) (_ : BoundedField B) (_ : BoundedField D)
    (β : ℝ → ℝ) (W : CellL2 →L[ℂ] CellL2) (_ : IsSelfAdjoint W)
    (k : Phase) (I : Set ℝ),
    IsOpen I → IsPreconnected I → AnalyticOnNhd ℝ β I →
    (∀ x i j, A x i j = A x j i) → (∀ x i j, B x i j = B x j i) →
    (∀ x i j, D x i j = D x j i) →
    (∀ s ∈ I, ∃ a > 0, RealElliptic (affineField (affineField A B s) D (β s)) a) →
    Nonempty (PathRellichBranches A B D β W k I)

/-- A branch entering a bounded-energy window on a compact scale
interval had a bounded energy at zero. -/
theorem branch_anchor_le_of_relativeSpeed
    (f : ℝ → ℝ) {S C M : ℝ} (hC : 0 ≤ C)
    (hDiff : ∀ x ∈ Icc (0 : ℝ) S, DifferentiableAt ℝ f x)
    (hNonneg : ∀ x ∈ Icc (0 : ℝ) S, 0 ≤ f x)
    (hSpeed : ∀ x ∈ Icc (0 : ℝ) S, |deriv f x| ≤ C*(1+f x))
    {s : ℝ} (hs : s ∈ Icc 0 S) (hM : f s ≤ M) :
    f 0 ≤ (1+M)*Real.exp (C*S)-1 := by
  let g (x : ℝ) := Real.log (1+f x)
  let d (x : ℝ) := deriv f x/(1+f x)
  have hPos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) S) : 0 < 1+f x :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (hNonneg x hx))
  have hD (x : ℝ) (hx : x ∈ Icc (0 : ℝ) S) : HasDerivAt g (d x) x := by
    have h := (Real.hasDerivAt_log (hPos x hx).ne').comp x ((hDiff x hx).hasDerivAt.const_add 1)
    exact h.congr_deriv (g' := d x) (by simp [d,div_eq_mul_inv,mul_comm])
  have hB (x : ℝ) (hx : x ∈ Ico (0 : ℝ) S) : ‖d x‖ ≤ C := by
    have hx' := Ico_subset_Icc_self hx
    rw [Real.norm_eq_abs,show d x = deriv f x/(1+f x) from rfl,abs_div,abs_of_pos (hPos x hx')]
    exact (div_le_iff₀ (hPos x hx')).mpr (hSpeed x hx')
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hD x hx).hasDerivWithinAt) hB s hs
  have hCS : C*(s-0) ≤ C*S := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hs.2 hC
  have hLog : g 0 ≤ g s+C*S := by
    rw [Real.norm_eq_abs] at h
    linarith only [neg_abs_le (g s-g 0),h.trans hCS]
  have hExp := Real.exp_le_exp.mpr hLog
  dsimp only [g] at hExp
  have hZero : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hs.1.trans hs.2⟩
  rw [Real.exp_add,Real.exp_log (hPos 0 hZero),Real.exp_log (hPos s hs)] at hExp
  have h' := mul_le_mul_of_nonneg_right (show 1+f s ≤ 1+M by linarith) (Real.exp_pos (C*S)).le
  linarith only [hExp.trans h']

private theorem tensorNormSum_nonneg (A : Field) (hA : BoundedField A) : 0 ≤ tensorNormSum A hA :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

/-- Every compact window is exhausted by a finite set of physical analytic
branch labels. The constant uses only the compact ellipticity floor and a
uniform bound on the scalar coefficient derivative. -/
theorem pathRellich_finite_panel
    (A B D : Field) (hA : BoundedField A) (hB : BoundedField B) (hD : BoundedField D)
    (β : ℝ → ℝ) (W : CellL2 →L[ℂ] CellL2) (k : Phase) {I : Set ℝ}
    (L : PathRellichBranches A B D β W k I) {S a w N : ℝ}
    (hS : 0 ≤ S) (ha : 0 < a) (hw : 0 < w) (hN : 0 ≤ N)
    (hSI : Icc (0 : ℝ) S ⊆ I)
    (hEll : ∀ s ∈ Icc (0 : ℝ) S, RealElliptic (affineField (affineField A B s) D (β s)) a)
    (hW : ComplexCoercive W w) (hBd : ∀ s ∈ Icc (0 : ℝ) S, |deriv β s| ≤ N)
    (M : ℝ) :
    ∃ F : Finset ℕ, ∀ s ∈ Icc (0 : ℝ) S, ∀ E ≤ M,
      PresentWithPotential (affineField (affineField A B s) D (β s)) W k E →
        ∃ i ∈ F, L.energy i s = E := by
  let m := tensorNormSum B hB+N*tensorNormSum D hD
  let C := m/a
  have hm : 0 ≤ m := add_nonneg (tensorNormSum_nonneg _ _)
    (mul_nonneg hN (tensorNormSum_nonneg _ _))
  have hc : 0 ≤ C := div_nonneg hm ha.le
  have henergy (i : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) :
      a*(∑ j, ‖(formGraphEquiv k (L.state i s)).grad j‖^2) ≤ L.energy i s := by
    let F := affineField (affineField A B s) D (β s)
    let U := formGraphEquiv k (L.state i s)
    have hform := weakForm_floor
      (affineField_bounded _ _ (affineField_bounded A B hA hB s) hD (β s)) (hEll s hs) U
    rw [kinetic,(gradient_parseval k U.val U.grad U.grad_coeff).tsum_eq] at hform
    simp_rw [← mass_fourierCoeff,mass_eq_norm] at hform
    have hW' := (mul_nonneg hw.le (sq_nonneg _)).trans (hW (formGraphValue k (L.state i s)))
    have hEq := congrArg Complex.re (L.equation i s (hSI hs) (L.state i s))
    have hval : (inner ℂ (formGraphValue k (L.state i s)) (formGraphValue k (L.state i s))).re = 1 := by
      change RCLike.re (inner ℂ (formGraphValue k (L.state i s)) (formGraphValue k (L.state i s))) = 1
      rw [← norm_sq_eq_re_inner,L.normalized i s (hSI hs),one_pow]
    simp only [Complex.add_re,Complex.re_ofReal_mul,hval,mul_one] at hEq
    change a*(∑ j, ‖U.grad j‖^2) ≤ L.energy i s
    rw [← hEq]
    exact hform.trans (le_add_of_nonneg_right hW')
  have hp (i : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : 0 ≤ L.energy i s :=
    (mul_nonneg ha.le (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans (henergy i s hs)
  have hg (i : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) :
      |deriv (L.energy i) s| ≤ C*(1+L.energy i s) := by
    let U := formGraphEquiv k (L.state i s)
    let Q := ∑ j, ‖U.grad j‖^2
    have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hD₁ : |(weakForm D U U).re| ≤ tensorNormSum D hD*Q :=
      (Complex.abs_re_le_norm _).trans (weakForm_norm_le_tensorNormSum D hD U)
    have hB₁ : |(weakForm B U U).re| ≤ tensorNormSum B hB*Q :=
      (Complex.abs_re_le_norm _).trans (weakForm_norm_le_tensorNormSum B hB U)
    rw [(L.speed i s (hSI hs)).deriv]
    change |(weakForm B U U).re+deriv β s*(weakForm D U U).re| ≤ _
    calc
      _ ≤ |(weakForm B U U).re|+|deriv β s| * |(weakForm D U U).re| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ tensorNormSum B hB*Q+N*(tensorNormSum D hD*Q) :=
        add_le_add hB₁ (mul_le_mul (hBd s hs) hD₁ (abs_nonneg _) hN)
      _ = C*(a*Q) := by dsimp only [C,m]; field_simp
      _ ≤ C*L.energy i s := mul_le_mul_of_nonneg_left (henergy i s hs) hc
      _ ≤ C*(1+L.energy i s) := mul_le_mul_of_nonneg_left (by linarith) hc
  let cutoff := (1+M)*Real.exp (C*S)-1
  have hZero : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl,hS⟩
  have hF := L.finite_sublevel 0 (hSI hZero) cutoff
  refine ⟨hF.toFinset,?_⟩
  intro s hs E hE hPresent
  obtain ⟨i,hi⟩ := (L.enumerates s (hSI hs) E).mp hPresent
  refine ⟨i,hF.mem_toFinset.mpr ?_,hi⟩
  exact branch_anchor_le_of_relativeSpeed (L.energy i) hc
    (fun x hx => (L.analytic i x (hSI hx)).differentiableAt) (hp i) (hg i) hs (hi.trans_le hE)

end PeriodicAcoustic.Class214
