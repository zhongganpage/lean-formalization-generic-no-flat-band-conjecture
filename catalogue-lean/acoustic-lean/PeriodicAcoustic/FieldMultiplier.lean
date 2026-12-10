import PeriodicAcoustic.WeakFibre

/-! Multiplication by any bounded measurable tensor entry as a continuous
complex-linear map on physical L². -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem entry_product_memLp (A : Field) (hA : BoundedField A)
    (i j : Fin 3) (f : CellL2) :
    MemLp (fun x => (A x i j : ℂ) * f x) 2 (volume : Measure Cell) := by
  obtain ⟨b, hb⟩ := hA.bound
  have hInf : MemLp (fun x => (A x i j : ℂ)) ⊤ (volume : Measure Cell) :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hA.measurable i j)) b (by simpa using hb i j)
  exact (Lp.memLp f).mul' hInf

private def entryProduct (A : Field) (hA : BoundedField A) (i j : Fin 3) (f : CellL2) : CellL2 :=
  (entry_product_memLp A hA i j f).toLp _

private theorem entryProduct_ae (A : Field) (hA : BoundedField A) (i j : Fin 3) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), entryProduct A hA i j f x = (A x i j : ℂ) * f x :=
  (entry_product_memLp A hA i j f).coeFn_toLp

private def entryLinear (A : Field) (hA : BoundedField A) (i j : Fin 3) : CellL2 →ₗ[ℂ] CellL2 where
  toFun := entryProduct A hA i j
  map_add' f g := by
    apply Lp.ext
    filter_upwards [entryProduct_ae A hA i j (f+g), entryProduct_ae A hA i j f,
      entryProduct_ae A hA i j g, Lp.coeFn_add f g,
      Lp.coeFn_add (entryProduct A hA i j f) (entryProduct A hA i j g)] with x hx hf hg hfg hsum
    simpa only [Pi.add_apply, hx, hf, hg, hfg, mul_add] using hsum.symm
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [entryProduct_ae A hA i j (z • f), entryProduct_ae A hA i j f,
      Lp.coeFn_smul z f, Lp.coeFn_smul z (entryProduct A hA i j f)] with x hx hf hzf hmul
    change entryProduct A hA i j (z • f) x = (z • entryProduct A hA i j f : CellL2) x
    rw [hx, hmul, hzf, Pi.smul_apply, Pi.smul_apply, hf, smul_eq_mul, smul_eq_mul]
    ring

/-- The bounded multiplication operator for the physical matrix entry Aᵢⱼ. -/
def fieldEntryCLM (A : Field) (hA : BoundedField A) (i j : Fin 3) : CellL2 →L[ℂ] CellL2 :=
  (entryLinear A hA i j).mkContinuous hA.bound.choose (fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [entryProduct_ae A hA i j f, hA.bound.choose_spec i j] with x hx hb
    change ‖entryProduct A hA i j f x‖ ≤ _
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem fieldEntryCLM_ae (A : Field) (hA : BoundedField A) (i j : Fin 3) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), fieldEntryCLM A hA i j f x = (A x i j : ℂ) * f x :=
  entryProduct_ae A hA i j f

/-- Explicit representatives of all nine terms in the weak form. -/
theorem weakForm_eq_fieldEntryCLM (A : Field) (hA : BoundedField A) {k : Phase}
    (v u : FormVector k) : weakForm A v u =
      ∑ i, ∑ j, inner ℂ (v.grad i) (fieldEntryCLM A hA i j (u.grad j)) := by
  let G (i j : Fin 3) := fieldEntryCLM A hA i j (u.grad j)
  have hG : ∀ᵐ x ∂(volume : Measure Cell), ∀ i j, G i j x = (A x i j : ℂ) * u.grad j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => fieldEntryCLM_ae A hA i j (u.grad j)
  have hI (i j : Fin 3) := L2.integrable_inner (𝕜 := ℂ) (v.grad i) (G i j)
  calc
    weakForm A v u = ∫ x, ∑ i, ∑ j, inner ℂ (v.grad i x) (G i j x) := by
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      simp only [pairing, hx, RCLike.inner_apply, mul_assoc]
    _ = ∑ i, ∑ j, inner ℂ (v.grad i) (G i j) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hI i j)]
      simp only [L2.inner_def]

end PeriodicAcoustic
