import PeriodicAcoustic.ScalarLeibniz
import PeriodicAcoustic.ConstantPotential
import PeriodicAcoustic.MomentumPairing

/-! Scalar congruence for a real Fourier polynomial. The Hessian uses
`D = -i∂`, so its sign is opposite to the ordinary second derivative. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def scalarFourierValue (S : Finset Index) (b : Index → ℂ) (x : Cell) : ℂ :=
  ∑ r ∈ S, b r * mFourier r x

abbrev scalarDCoeff (b : Index → ℂ) (j : Fin 3) (r : Index) : ℂ :=
  b r * ((2 * Real.pi * r j : ℝ) : ℂ)

/-- Multiplication by the contraction of the Fourier Hessian with B. -/
def scalarHessianCorrection (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index) (b : Index → ℂ) :
    CellL2 →L[ℂ] CellL2 :=
  ∑ i, ∑ j, (B i j : ℂ) • fourierScalarL2Mul S (scalarDCoeff (scalarDCoeff b j) i)

private theorem scalar_mul_comm (S : Finset Index) (b c : Index → ℂ) (g : CellL2) :
    fourierScalarL2Mul S b (fourierScalarL2Mul S c g) =
      fourierScalarL2Mul S c (fourierScalarL2Mul S b g) := by
  apply Lp.ext
  filter_upwards [fourierScalarL2Mul_ae S b (fourierScalarL2Mul S c g),
    fourierScalarL2Mul_ae S c (fourierScalarL2Mul S b g), fourierScalarL2Mul_ae S b g,
    fourierScalarL2Mul_ae S c g] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  ring

theorem fourierScalarL2Mul_inner_real (S : Finset Index) (b : Index → ℂ)
    (hb : ∀ x, conj (scalarFourierValue S b x) = scalarFourierValue S b x) (g h : CellL2) :
    inner ℂ (fourierScalarL2Mul S b g) h = inner ℂ g (fourierScalarL2Mul S b h) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourierScalarL2Mul_ae S b g, fourierScalarL2Mul_ae S b h] with x hg hh
  change inner ℂ ((fourierScalarL2Mul S b g) x) (h x) =
    inner ℂ (g x) ((fourierScalarL2Mul S b h) x)
  change (fourierScalarL2Mul S b g) x = scalarFourierValue S b x * g x at hg
  change (fourierScalarL2Mul S b h) x = scalarFourierValue S b x * h x at hh
  simp only [hg, hh, RCLike.inner_apply, map_mul, hb]
  ring

private theorem scalar_inner_imaginary (S : Finset Index) (b : Index → ℂ)
    (hb : ∀ x, conj (scalarFourierValue S b x) = -scalarFourierValue S b x) (g h : CellL2) :
    inner ℂ (fourierScalarL2Mul S b g) h = -inner ℂ g (fourierScalarL2Mul S b h) := by
  simp only [L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [fourierScalarL2Mul_ae S b g, fourierScalarL2Mul_ae S b h] with x hg hh
  change inner ℂ ((fourierScalarL2Mul S b g) x) (h x) =
    -inner ℂ (g x) ((fourierScalarL2Mul S b h) x)
  change (fourierScalarL2Mul S b g) x = scalarFourierValue S b x * g x at hg
  change (fourierScalarL2Mul S b h) x = scalarFourierValue S b x * h x at hh
  simp only [hg, hh, RCLike.inner_apply, map_mul, hb]
  ring

theorem constantTensor_fieldEntryCLM (B : Fin 3 → Fin 3 → ℝ) (hB) (i j : Fin 3) (g : CellL2) :
    fieldEntryCLM (constantTensor B hB).field (constantTensor B hB).boundedField i j g =
      (B i j : ℂ) • g := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (constantTensor B hB).field (constantTensor B hB).boundedField i j g,
    Lp.coeFn_smul (B i j : ℂ) g] with x hx hy
  simp only [hx, hy, constantTensor_field, Pi.smul_apply, smul_eq_mul]

private theorem scaled_field_entry (S : Finset Index) (b : Index → ℂ) (B : Fin 3 → Fin 3 → ℝ)
    (A : Field) (hA : BoundedField A)
    (hscale : ∀ x i j, (A x i j : ℂ) = (B i j : ℂ) * scalarFourierValue S b x ^ 2)
    (i j : Fin 3) (g : CellL2) :
    fieldEntryCLM A hA i j g =
      (B i j : ℂ) • fourierScalarL2Mul S b (fourierScalarL2Mul S b g) := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j g, fourierScalarL2Mul_ae S b g,
    fourierScalarL2Mul_ae S b (fourierScalarL2Mul S b g),
    Lp.coeFn_smul (B i j : ℂ) (fourierScalarL2Mul S b (fourierScalarL2Mul S b g))]
      with x hx hg hh hsm
  simp only [hx, hsm, Pi.smul_apply, smul_eq_mul, hscale, hh, hg, scalarFourierValue]
  ring

private theorem scalar_leibniz (k : Phase) (S : Finset Index) (b : Index → ℂ) (u : formGraph k)
    (j : Fin 3) : formGraphGrad k j (fourierScalarGraphMul k S b u) =
      fourierScalarL2Mul S b (formGraphGrad k j u) +
      fourierScalarL2Mul S (scalarDCoeff b j) (formGraphValue k u) :=
  fourierScalarGraphMul_leibniz k S b u j

private theorem scalar_gradient_pair (k : Phase) (S : Finset Index) (b : Index → ℂ)
    (hb : ∀ x, conj (scalarFourierValue S b x) = scalarFourierValue S b x)
    (hdb : ∀ j x, conj (scalarFourierValue S (scalarDCoeff b j) x) =
      -scalarFourierValue S (scalarDCoeff b j) x)
    (hparts : ∀ (i : Fin 3) (v w : formGraph k),
      inner ℂ (formGraphGrad k i v) (formGraphValue k w) =
      inner ℂ (formGraphValue k v) (formGraphGrad k i w))
    (v u : formGraph k) (i j : Fin 3) :
    let M := fourierScalarL2Mul S b
    let G := fourierScalarGraphMul k S b
    let D := fun l => fourierScalarL2Mul S (scalarDCoeff b l)
    let V := formGraphValue k
    let g := formGraphGrad k
    inner ℂ (g i (G v)) (g j (G u)) =
      inner ℂ (M (g i v)) (M (g j u)) +
      inner ℂ (V v) (fourierScalarL2Mul S (scalarDCoeff (scalarDCoeff b j) i) (M (V u))) +
      inner ℂ (V v) (D j (g i (G u))) - inner ℂ (V v) (D i (g j (G u))) := by
  dsimp only
  let U := fourierScalarGraphMul k S b u
  have parts := hparts i v (fourierScalarGraphMul k S (scalarDCoeff b j) U)
  rw [fourierScalarGraphMul_value, scalar_leibniz, inner_add_right] at parts
  have ht : inner ℂ (fourierScalarL2Mul S b (formGraphGrad k i v))
      (fourierScalarL2Mul S (scalarDCoeff b j) (formGraphValue k u)) =
      inner ℂ (formGraphValue k v) (fourierScalarL2Mul S (scalarDCoeff b j) (formGraphGrad k i U)) +
      inner ℂ (formGraphValue k v) (fourierScalarL2Mul S (scalarDCoeff (scalarDCoeff b j) i)
        (fourierScalarL2Mul S b (formGraphValue k u))) := by
    rw [fourierScalarL2Mul_inner_real S b hb, scalar_mul_comm]
    simpa only [U, fourierScalarGraphMul_value] using parts
  rw [scalar_leibniz k S b v i, inner_add_left,
    scalar_inner_imaginary S (scalarDCoeff b i) (hdb i)]
  conv_lhs =>
    lhs
    rw [scalar_leibniz, inner_add_right]
  rw [ht]
  dsimp only [U]
  ring

/-- Pairing with each multiplier on a fixed vector is suited to passage to strong limits. -/
theorem scalar_congruence_split (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (S : Finset Index) (b : Index → ℂ)
    (hb : ∀ x, conj (scalarFourierValue S b x) = scalarFourierValue S b x)
    (hdb : ∀ j x, conj (scalarFourierValue S (scalarDCoeff b j) x) =
      -scalarFourierValue S (scalarDCoeff b j) x)
    (k : Phase) (v u : formGraph k) :
    weakForm (constantTensor B hB).field (formGraphEquiv k (fourierScalarGraphMul k S b v))
      (formGraphEquiv k (fourierScalarGraphMul k S b u)) =
      (∑ i, ∑ j, (B i j : ℂ) * inner ℂ (fourierScalarL2Mul S b (formGraphGrad k i v))
        (fourierScalarL2Mul S b (formGraphGrad k j u))) +
      inner ℂ (fourierScalarL2Mul S b (formGraphValue k v)) (scalarHessianCorrection B S b
        (formGraphValue k u)) := by
  rw [weakForm_eq_fieldEntryCLM _ (constantTensor B hB).boundedField]
  simp only [constantTensor_fieldEntryCLM, inner_smul_right,
    scalarHessianCorrection, sum_apply, smul_apply, inner_sum]
  let M := fourierScalarL2Mul S b
  let G := fourierScalarGraphMul k S b
  let X (i j : Fin 3) := inner ℂ (formGraphValue k v)
    (fourierScalarL2Mul S (scalarDCoeff b j) (formGraphGrad k i (G u)))
  have hsym : (∑ i, ∑ j, (B i j : ℂ) * X i j) = ∑ i, ∑ j, (B i j : ℂ) * X j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hB i j]
  have pair (i j : Fin 3) :
      inner ℂ ((formGraphEquiv k (G v)).grad i) ((formGraphEquiv k (G u)).grad j) =
      inner ℂ (M (formGraphGrad k i v)) (M (formGraphGrad k j u)) +
      inner ℂ (M (formGraphValue k v)) (fourierScalarL2Mul S (scalarDCoeff (scalarDCoeff b j) i)
        (formGraphValue k u)) + X i j - X j i := by
    rw [fourierScalarL2Mul_inner_real S b hb (formGraphValue k v), scalar_mul_comm]
    exact scalar_gradient_pair k S b hb hdb (formGraphGrad_pairing k) v u i j
  change (∑ i, ∑ j, (B i j : ℂ) * inner ℂ ((formGraphEquiv k (G v)).grad i)
    ((formGraphEquiv k (G u)).grad j)) = _
  simp only [pair, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsym]
  rw [add_sub_cancel_right]

/-- Physical weak-form identity. The correction has the sign corresponding to D = −i∂. -/
theorem scalar_congruence_form (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (S : Finset Index) (b : Index → ℂ)
    (hb : ∀ x, conj (scalarFourierValue S b x) = scalarFourierValue S b x)
    (hdb : ∀ j x, conj (scalarFourierValue S (scalarDCoeff b j) x) =
      -scalarFourierValue S (scalarDCoeff b j) x)
    (A : Field) (hA : BoundedField A)
    (hscale : ∀ x i j, (A x i j : ℂ) = (B i j : ℂ) * scalarFourierValue S b x ^ 2)
    (k : Phase) (v u : formGraph k) :
    weakForm (constantTensor B hB).field (formGraphEquiv k (fourierScalarGraphMul k S b v))
      (formGraphEquiv k (fourierScalarGraphMul k S b u)) =
      weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
      inner ℂ (formGraphValue k v) (scalarHessianCorrection B S b
        (fourierScalarL2Mul S b (formGraphValue k u))) := by
  rw [scalar_congruence_split B hB S b hb hdb k v u, weakForm_eq_fieldEntryCLM _ hA]
  simp only [scaled_field_entry S b B A hA hscale, inner_smul_right, scalarHessianCorrection,
    sum_apply, smul_apply, inner_sum, fourierScalarL2Mul_inner_real S b hb, map_sum, map_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [scalar_mul_comm]

/-- Adding the bounded effective potential realizes the congruence of
the two forms at the specified real energy. -/
theorem scalar_congruence_energy (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (S : Finset Index) (b : Index → ℂ)
    (hb : ∀ x, conj (scalarFourierValue S b x) = scalarFourierValue S b x)
    (hdb : ∀ j x, conj (scalarFourierValue S (scalarDCoeff b j) x) =
      -scalarFourierValue S (scalarDCoeff b j) x)
    (A : Field) (hA : BoundedField A)
    (hscale : ∀ x i j, (A x i j : ℂ) = (B i j : ℂ) * scalarFourierValue S b x ^ 2)
    (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (hW : ∀ g, fourierScalarL2Mul S b (W (fourierScalarL2Mul S b g)) =
      -(scalarHessianCorrection B S b (fourierScalarL2Mul S b g)) - (E : ℂ) • g)
    (k : Phase) (v u : formGraph k) :
    weakForm (constantTensor B hB).field (formGraphEquiv k (fourierScalarGraphMul k S b v))
      (formGraphEquiv k (fourierScalarGraphMul k S b u)) +
      inner ℂ (fourierScalarL2Mul S b (formGraphValue k v))
        (W (fourierScalarL2Mul S b (formGraphValue k u))) =
    weakForm A (formGraphEquiv k v) (formGraphEquiv k u) -
      (E : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  rw [scalar_congruence_form B hB S b hb hdb A hA hscale k v u,
    fourierScalarL2Mul_inner_real S b hb, hW, inner_sub_right, inner_neg_right, inner_smul_right]
  ring

end PeriodicAcoustic
