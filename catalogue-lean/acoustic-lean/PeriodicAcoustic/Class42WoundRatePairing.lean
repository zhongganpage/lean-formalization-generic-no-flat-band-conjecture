import PeriodicAcoustic.Class42AxialResolventDifference
import PeriodicAcoustic.MomentumPairing
import PeriodicAcoustic.VariableScalarConductivity

/-! A bounded physical divergence gives the exact inverse-winding rate
on weak-form vectors. The common Bloch phase cancels in the product rule. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class42

attribute [local instance] circleHaarMeasureSpace

private theorem multiplier_apply_norm_le (f : Cell → ℂ) (hf : SmoothPeriodicScalar f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (u : CellL2) :
    ‖smoothL2Mul f hf u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousScalarL2Mul_ae ⟨f,hf.continuous⟩ u] with x hx
  change ‖continuousScalarL2Mul ⟨f,hf.continuous⟩ u x‖ ≤ _
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private theorem potential_apply_norm_le (f : Cell → ℝ) (hf : BoundedPotential f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (u : CellL2) :
    ‖potentialOperator f hf u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [potentialOperator_ae f hf u] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- Moving a real covariant momentum across a smooth multiplier gives
its ordinary derivative. Both entries can be arbitrary vectors in the
same physical graph. -/
theorem smoothMomentum_pairing_eq (k : Phase) (j : Fin 3)
    (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) (v u : formGraph k) :
    inner ℂ (formGraphValue k v)
        (smoothL2Mul (scalarMomentum j f) (smooth_scalarMomentum hf j) (formGraphValue k u)) =
      inner ℂ (formGraphGrad k j v) (smoothL2Mul f hf (formGraphValue k u)) -
        inner ℂ (formGraphValue k v) (smoothL2Mul f hf (formGraphGrad k j u)) := by
  obtain ⟨G,hG⟩ := exists_smoothGraphMultiplier k f hf
  have h := formGraphGrad_pairing k j v (G u)
  rw [hG.value,hG.grad,inner_add_right] at h
  exact eq_sub_of_add_eq' h.symm

private theorem potential_realCoordinateDeriv_eq (j : Fin 3) (p : Cell → ℝ)
    (hp : SmoothPeriodicScalar (fun x => (p x : ℂ)))
    (hd : BoundedPotential (realCoordinateDeriv j p)) :
    potentialOperator (realCoordinateDeriv j p) hd =
      Complex.I • smoothL2Mul (scalarMomentum j (fun x => (p x : ℂ))) (smooth_scalarMomentum hp j) := by
  ext u : 1
  apply Lp.ext
  let d := scalarMomentum j (fun x => (p x : ℂ))
  let D := smoothL2Mul d (smooth_scalarMomentum hp j)
  change ∀ᵐ x ∂(volume : Measure Cell), potentialOperator (realCoordinateDeriv j p) hd u x =
    ((Complex.I : ℂ) • D u) x
  filter_upwards [potentialOperator_ae _ _ u,Lp.coeFn_smul Complex.I (D u),
    continuousScalarL2Mul_ae ⟨d,(smooth_scalarMomentum hp j).continuous⟩ u] with x hx hs hm
  change D u x = d x*u x at hm
  rw [hx,hs,Pi.smul_apply,smul_eq_mul,hm]
  change (realCoordinateDeriv j p x : ℂ)*u x =
    Complex.I * ((-Complex.I*coordinateDeriv j (fun x => (p x : ℂ)) x)*u x)
  rw [coordinateDeriv_ofReal p hp j]
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg,Complex.I_mul_I,neg_neg]
  rw [← mul_assoc,← mul_assoc,hI,one_mul]

/-- An ordinary derivative of a real bounded multiplier can be paired
against two physical weak form vectors using only their value and
single-coordinate gradient norms. -/
theorem realCoordinateDeriv_pairing_le {k : Phase} (j : Fin 3) (p : Cell → ℝ)
    (hp : SmoothPeriodicScalar (fun x => (p x : ℂ)))
    (hd : BoundedPotential (realCoordinateDeriv j p))
    {M : ℝ} (hM : ∀ x, |p x| ≤ M) (v u : FormVector k) :
    ‖inner ℂ v.val (potentialOperator (realCoordinateDeriv j p) hd u.val)‖ ≤
      M * (‖v.grad j‖*‖u.val‖ + ‖v.val‖*‖u.grad j‖) := by
  let f : Cell → ℂ := fun x => (p x : ℂ)
  have hmp : ∀ x, ‖f x‖ ≤ M := fun x => by
    simpa only [f,Complex.norm_real,Real.norm_eq_abs] using hM x
  have h := smoothMomentum_pairing_eq k j f hp ((formGraphEquiv k).symm v) ((formGraphEquiv k).symm u)
  change inner ℂ v.val (smoothL2Mul (scalarMomentum j f) (smooth_scalarMomentum hp j) u.val) =
    inner ℂ (v.grad j) (smoothL2Mul f hp u.val) -
      inner ℂ v.val (smoothL2Mul f hp (u.grad j)) at h
  rw [potential_realCoordinateDeriv_eq j p hp hd,smul_apply,inner_smul_right,norm_mul,Complex.norm_I,
    one_mul,h]
  exact ((norm_sub_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (multiplier_apply_norm_le f hp hmp _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (multiplier_apply_norm_le f hp hmp _) (norm_nonneg _))))).trans_eq (by ring)

/-- If the scaled coefficient is the divergence of two bounded
transverse primitive components plus a bounded term, its pairing has
the quantitative inverse-winding bound. The derivative bounds of the
physical primitives do not enter the constant. -/
theorem woundPairing_le_of_transverseDivergence {k : Phase} {N : ℝ} (hN : 0 < N)
    (d S : Cell → ℝ) (hd : BoundedPotential d) (hS : BoundedPotential S)
    (P : Fin 2 → Cell → ℝ)
    (hP : ∀ j, SmoothPeriodicScalar (fun x => (P j x : ℂ)))
    (hDP : ∀ j, BoundedPotential (realCoordinateDeriv (Fin.succ j) (P j)))
    (hDiv : ∀ x, N*d x = (∑ j, realCoordinateDeriv (Fin.succ j) (P j) x) - S x)
    {M K : ℝ} (hM : ∀ j x, |P j x| ≤ M) (hK : ∀ x, |S x| ≤ K)
    (v u : FormVector k) (V U : ℝ)
    (hv : ‖v.val‖ ≤ V) (hvg : ∀ j, ‖v.grad j‖ ≤ V)
    (hu : ‖u.val‖ ≤ U) (hug : ∀ j, ‖u.grad j‖ ≤ U) :
    ‖inner ℂ v.val (potentialOperator d hd u.val)‖ ≤ (4*M+K)/N*V*U := by
  let T (j : Fin 2) := potentialOperator (realCoordinateDeriv j.succ (P j)) (hDP j)
  have hEq : (N : ℂ) • potentialOperator d hd = ∑ j, T j - potentialOperator S hS := by
    ext g : 1
    apply Lp.ext
    simp only [smul_apply,sub_apply,sum_apply]
    have hD' (j : Fin 2) := potentialOperator_ae _ (hDP j) g
    filter_upwards [Lp.coeFn_smul (N : ℂ) (potentialOperator d hd g),potentialOperator_ae d hd g,
      Lp.coeFn_sub (∑ j, T j g) (potentialOperator S hS g),
      Lp.coeFn_finsetSum Finset.univ (fun j => T j g),potentialOperator_ae S hS g,
      ae_all_iff.mpr hD'] with x ha hb hc hh hs hp
    have hDc : (N : ℂ)*(d x : ℂ) =
        (∑ j, (realCoordinateDeriv (Fin.succ j) (P j) x : ℂ)) - (S x : ℂ) := by
      exact_mod_cast hDiv x
    simp only [ha,hb,hc,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hh,Finset.sum_apply,hs]
    have he (j : Fin 2) : T j g x = (realCoordinateDeriv j.succ (P j) x : ℂ)*g x := hp j
    simp_rw [he]
    rw [← Finset.sum_mul,← sub_mul,← hDc,mul_assoc]
  have hPair := congrArg (fun T : CellL2 →L[ℂ] CellL2 => inner ℂ v.val (T u.val)) hEq
  simp only [smul_apply,inner_smul_right,sub_apply,sum_apply,inner_sub_right,inner_sum] at hPair
  have hV : 0 ≤ V := (norm_nonneg _).trans hv
  have hU : 0 ≤ U := (norm_nonneg _).trans hu
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hT (j : Fin 2) : ‖inner ℂ v.val (T j u.val)‖ ≤ 2*M*V*U := by
    refine (realCoordinateDeriv_pairing_le j.succ (P j) (hP j) (hDP j) (hM j) v u).trans ?_
    have h₁ := mul_le_mul (hvg j.succ) hu (norm_nonneg _) hV
    have h₂ := mul_le_mul hv (hug j.succ) (norm_nonneg _) hV
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hM₀).trans_eq (by ring)
  have hR : ‖inner ℂ v.val (potentialOperator S hS u.val)‖ ≤ K*V*U := by
    refine (norm_inner_le_norm _ _).trans ?_
    exact (mul_le_mul hv ((potential_apply_norm_le S hS hK _).trans
      (mul_le_mul_of_nonneg_left hu hK₀)) (norm_nonneg _) hV).trans_eq (by ring)
  have hQ : N * ‖inner ℂ v.val (potentialOperator d hd u.val)‖ ≤ (4*M+K)*V*U := by
    rw [← abs_of_pos hN,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,hPair]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hT j)) hR).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [show (4*M+K)/N*V*U = ((4*M+K)*V*U)/N by ring]
  exact (le_div_iff₀ hN).mpr (by simpa only [mul_comm N] using hQ)

end PeriodicAcoustic.Class42
