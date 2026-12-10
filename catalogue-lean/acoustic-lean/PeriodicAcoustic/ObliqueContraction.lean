import PeriodicAcoustic.AxialProductThomas

/-! Contraction of a periodic matrix against a fixed real oblique covector. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- The reference B supplies the axial weight. Its other entries do not
enter the comparison. The covector d is real and need not be rational. -/
structure AxialOblique (A B : Field) (d : Phase) : Prop where
  invariant : AxiallyInvariant A
  normalized : d 0 = 1
  column : ∀ x i, ∑ j, d j * A x i j = if i=0 then B x 0 0 else 0

private theorem entrySum (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (d : Phase) (h : AxialOblique A B d) (i : Fin 3) (v : CellL2) :
    ∑ j, (d j : ℂ) • fieldEntryCLM A hA i j v =
      if i=0 then fieldEntryCLM B hB 0 0 v else 0 := by
  have hrows : ∀ᵐ x : Cell, ∀ j, ((d j : ℂ) • fieldEntryCLM A hA i j v : CellL2) x =
      (d j : ℂ) * ((A x i j : ℂ)*v x) := by
    apply ae_all_iff.mpr; intro j
    filter_upwards [Lp.coeFn_smul (d j : ℂ) (fieldEntryCLM A hA i j v),fieldEntryCLM_ae A hA i j v] with x hs hf
    simp only [hs,Pi.smul_apply,smul_eq_mul,hf]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => (d j : ℂ) • fieldEntryCLM A hA i j v),
    hrows, fieldEntryCLM_ae B hB 0 0 v, (Lp.coeFn_zero ℂ 2 (volume:Measure Cell))] with x hsum hr hw hz
  rw [hsum]
  simp only [hr,← mul_assoc,← Finset.sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,h.column]
  by_cases hi : i=0
  · simp [hi,hw]
  · simp only [hi,ite_false,Complex.ofReal_zero,zero_mul]
    exact hz.symm

private theorem entry_sym (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (i j : Fin 3) (v : CellL2) : fieldEntryCLM A hA i j v = fieldEntryCLM A hA j i v := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j v,fieldEntryCLM_ae A hA j i v] with x hx hy
  rw [hx,hy,hs x i j]

private theorem contract (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (d : Phase) (h : AxialOblique A B d) (x y : Fin 3 → CellL2) :
    ∑ i,∑ j, (d j : ℂ)*inner ℂ (x i) (fieldEntryCLM A hA i j (y i)) =
      inner ℂ (x 0) (fieldEntryCLM B hB 0 0 (y 0)) := by
  simp_rw [← inner_smul_right,← inner_sum,entrySum A B hA hB d h]
  simp [Fin.sum_univ_three]

/-- Only the axial entries survive when the two complex shifts are
parallel to d. The unshifted gradients may point in all directions. -/
theorem oblique_mixed_sum (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hs : ∀ x i j, A x i j = A x j i) (d : Phase) (h : AxialOblique A B d)
    (g : Fin 3 → CellL2) (v : CellL2) (z : ℂ) :
    (∑ i,∑ j, complexPhaseMixedEntry (fieldEntryCLM A hA i j) (g i) (g j) v (z*(d i:ℂ)) (z*(d j:ℂ))) =
      z * inner ℂ (g 0) (fieldEntryCLM B hB 0 0 v) +
      z * inner ℂ v (fieldEntryCLM B hB 0 0 (g 0)) + z^2 * inner ℂ v (fieldEntryCLM B hB 0 0 v) := by
  let M := fieldEntryCLM A hA
  let T := fieldEntryCLM B hB 0 0
  have h1 := contract A B hA hB d h g (fun _ => v)
  have h2 : (∑ i,∑ j, (d i:ℂ)*inner ℂ v (M i j (g j))) = inner ℂ v (T (g 0)) := by
    rw [Finset.sum_comm]
    simpa only [M,T,entry_sym A hA hs] using contract A B hA hB d h (fun _=>v) g
  have h3 : (∑ i,∑ j, (d i:ℂ)*(d j:ℂ)*inner ℂ v (M i j v)) = inner ℂ v (T v) := by
    have hr := contract A B hA hB d h (fun i => (d i:ℂ) • v) (fun _=>v)
    simpa only [h.normalized,Complex.ofReal_one,one_smul,inner_smul_left,Complex.conj_ofReal,M,T,
      mul_left_comm,mul_assoc] using hr
  change _ = z*inner ℂ (g 0) (T v) + z*inner ℂ v (T (g 0)) + z^2*inner ℂ v (T v)
  rw [← h2, ← h3, ← h1]
  simp only [complexPhaseMixedEntry,Finset.sum_add_distrib,Finset.mul_sum,M]
  simp only [Fin.sum_univ_three]
  ring

end PeriodicAcoustic
