import PeriodicAcoustic.ScalarCongruence

/-! Strong limits of scalar Fourier multipliers preserve the conductivity
congruence when their graph actions and contracted Hessians also converge. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped Topology ComplexConjugate InnerProductSpace BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem constant_graph_form_eq (B : Fin 3 → Fin 3 → ℝ) (hB) (k : Phase)
    (v u : formGraph k) :
    weakForm (constantTensor B hB).field (formGraphEquiv k v) (formGraphEquiv k u) =
      ∑ i, ∑ j, (B i j : ℂ) * inner ℂ (formGraphGrad k i v) (formGraphGrad k j u) := by
  rw [weakForm_eq_fieldEntryCLM _ (constantTensor B hB).boundedField]
  simp only [constantTensor_fieldEntryCLM, inner_smul_right]
  rfl

private theorem scaled_graph_form_eq (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (M : CellL2 →L[ℂ] CellL2)
    (hM : ∀ g, ∀ᵐ x ∂(volume : Measure Cell), M g x = (f x : ℂ) * g x)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = B i j * f x ^ 2)
    (k : Phase) (v u : formGraph k) :
    weakForm A (formGraphEquiv k v) (formGraphEquiv k u) =
      ∑ i, ∑ j, (B i j : ℂ) * inner ℂ (M (formGraphGrad k i v)) (M (formGraphGrad k j u)) := by
  rw [weakForm_eq_fieldEntryCLM _ hA]
  apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let p := formGraphGrad k i v
  let q := formGraphGrad k j u
  change inner ℂ p (fieldEntryCLM A hA i j q) = (B i j : ℂ) * inner ℂ (M p) (M q)
  simp only [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hM p, hM q, fieldEntryCLM_ae A hA i j q] with x hp hq he
  simp only [hp, hq, he, hs, Complex.ofReal_mul, Complex.ofReal_pow, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  ring

/-- Congruence for a real scalar factor approximated together with its graph action
and contracted Hessian. All convergence assumptions are on individual fixed vectors. -/
theorem scalar_congruence_of_strong_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i) (S : ι → Finset Index)
    (b : ι → Index → ℂ)
    (hb : ∀ t x, conj (scalarFourierValue (S t) (b t) x) = scalarFourierValue (S t) (b t) x)
    (hdb : ∀ t j x, conj (scalarFourierValue (S t) (scalarDCoeff (b t) j) x) =
      -scalarFourierValue (S t) (scalarDCoeff (b t) j) x)
    (f : Cell → ℝ) (M H : CellL2 →L[ℂ] CellL2)
    (hM : ∀ g, ∀ᵐ x ∂(volume : Measure Cell), M g x = (f x : ℂ) * g x)
    (hMt : ∀ g, Tendsto (fun t => fourierScalarL2Mul (S t) (b t) g) l (𝓝 (M g)))
    (hHt : ∀ g, Tendsto (fun t => scalarHessianCorrection B (S t) (b t) g) l (𝓝 (H g)))
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = B i j * f x ^ 2)
    (k : Phase) (G : formGraph k →L[ℂ] formGraph k)
    (hGt : ∀ u, Tendsto (fun t => fourierScalarGraphMul k (S t) (b t) u) l (𝓝 (G u)))
    (v u : formGraph k) :
    weakForm (constantTensor B hB).field (formGraphEquiv k (G v)) (formGraphEquiv k (G u)) =
      weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
      inner ℂ (M (formGraphValue k v)) (H (formGraphValue k u)) := by
  rw [constant_graph_form_eq, scaled_graph_form_eq B f M hM A hA hs]
  have hgrad (i : Fin 3) (v : formGraph k) :
      Tendsto (fun t => formGraphGrad k i (fourierScalarGraphMul k (S t) (b t) v)) l
        (𝓝 (formGraphGrad k i (G v))) :=
    ((formGraphGrad k i).continuous.tendsto (G v)).comp (hGt v)
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (Tendsto.inner (hgrad i v) (hgrad j u)).const_mul (B i j : ℂ))
    ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (Tendsto.inner (hMt (formGraphGrad k i v)) (hMt (formGraphGrad k j u))).const_mul
        (B i j : ℂ)).add (Tendsto.inner (hMt (formGraphValue k v)) (hHt (formGraphValue k u))))
  refine Eventually.of_forall fun t => ?_
  simpa only [constant_graph_form_eq] using scalar_congruence_split B hB (S t) (b t)
    (hb t) (hdb t) k v u

end PeriodicAcoustic
