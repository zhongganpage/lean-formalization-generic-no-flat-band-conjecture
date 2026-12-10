import PeriodicAcoustic.ObliqueThomas

/-! Physical complex shifts along a fixed constant-aligned direction.
The identities apply to arbitrary real directions in the invariant plane. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class31

attribute [local instance] circleHaarMeasureSpace

def alignedShift (k e : Phase) (z : ℂ) : Fin 3 → ℂ :=
  fun j => (k j : ℂ)+z*(e j : ℂ)

def directedMomentum (k v : Phase) (u : formGraph 0) : CellL2 :=
  ∑ i, (v i : ℂ) • shiftedFormGrad k i u

private theorem aligned_entry_sum (A : Field) (hA : BoundedField A)
    (e v : Phase) (hcol : ∀ x i, ∑ j, e j*A x i j = v i) (i : Fin 3) (w : CellL2) :
    (∑ j, (e j : ℂ) • fieldEntryCLM A hA i j w) = (v i : ℂ) • w := by
  have hrows : ∀ᵐ x : Cell, ∀ j,
      ((e j : ℂ) • fieldEntryCLM A hA i j w : CellL2) x = (e j : ℂ)*((A x i j : ℂ)*w x) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Lp.coeFn_smul (e j : ℂ) (fieldEntryCLM A hA i j w),
      fieldEntryCLM_ae A hA i j w] with x hs hm
    simp only [hs,Pi.smul_apply,smul_eq_mul,hm]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => (e j : ℂ) • fieldEntryCLM A hA i j w),
    hrows,Lp.coeFn_smul (v i : ℂ) w] with x hsum hr hv
  rw [hsum]
  simp only [hr,← mul_assoc,← Finset.sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,hcol,
    hv,Pi.smul_apply,smul_eq_mul]

private theorem entry_symm (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (i j : Fin 3) (w : CellL2) : fieldEntryCLM A hA i j w = fieldEntryCLM A hA j i w := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j w,fieldEntryCLM_ae A hA j i w] with x hi hj
  rw [hi,hj,hs x i j]

private theorem aligned_sum_inner (A : Field) (hA : BoundedField A) (e v : Phase)
    (hcol : ∀ x i, ∑ j, e j*A x i j = v i) (g : Fin 3 → CellL2) (w : CellL2) :
    (∑ i,∑ j, (e j : ℂ)*inner ℂ (g i) (fieldEntryCLM A hA i j w)) =
      ∑ i, (v i : ℂ)*inner ℂ (g i) w := by
  simp_rw [← inner_smul_right,← inner_sum,aligned_entry_sum A hA e v hcol]

/-- After the normalization (Ae=v), shifting along (e) makes the
linear and quadratic corrections constant-coefficient operators on the
physical form. The real phase is arbitrary. -/
theorem alignedShift_pencil_pairing (A : Field) (hA : BoundedField A) (e v k : Phase)
    (hs : ∀ x i j, A x i j = A x j i) (hcol : ∀ x i, ∑ j, e j*A x i j = v i)
    (E : ℝ) (z : ℂ) (s u : formGraph 0) :
    inner ℂ s (complexFormPencil A hA E (alignedShift k e z) u) =
      inner ℂ s (formPencil A hA E k u) +
        z*inner ℂ (directedMomentum k v s) (formGraphValue 0 u) +
        z*inner ℂ (formGraphValue 0 s) (directedMomentum k v u) +
        z^2*((∑ i, e i*v i : ℝ) : ℂ)*inner ℂ (formGraphValue 0 s) (formGraphValue 0 u) := by
  let X := shiftedFormGrad k
  let V := formGraphValue 0
  let M := fieldEntryCLM A hA
  have hright :
      (∑ i,∑ j, (e j : ℂ)*inner ℂ (X i s) (M i j (V u))) =
        inner ℂ (directedMomentum k v s) (V u) := by
    rw [aligned_sum_inner A hA e v hcol]
    simp only [directedMomentum,sum_inner,inner_smul_left,Complex.conj_ofReal,X]
  have hleft :
      (∑ i,∑ j, (e i : ℂ)*inner ℂ (V s) (M i j (X j u))) =
        inner ℂ (V s) (directedMomentum k v u) := by
    rw [Finset.sum_comm]
    simp only [M,entry_symm A hA hs]
    rw [show (∑ j, ∑ i, (e i : ℂ)*inner ℂ (V s) (fieldEntryCLM A hA j i (X j u))) =
        ∑ j, (v j : ℂ)*inner ℂ (V s) (X j u) from by
      simp_rw [← inner_smul_right,← inner_sum,aligned_entry_sum A hA e v hcol]]
    simp only [directedMomentum,inner_sum,inner_smul_right,X]
  have hquad :
      (∑ i,∑ j, (e i : ℂ)*(e j : ℂ)*inner ℂ (V s) (M i j (V u))) =
        ((∑ i, e i*v i : ℝ) : ℂ)*inner ℂ (V s) (V u) := by
    have hh := aligned_sum_inner A hA e v hcol (fun i => (e i : ℂ) • V s) (V u)
    simp only [inner_smul_left,Complex.conj_ofReal] at hh
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
    convert hh using 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  have hentry (i j : Fin 3) :
      inner ℂ (formGraphGrad 0 i s + conj (alignedShift k e z i) • V s)
        (M i j (formGraphGrad 0 j u + alignedShift k e z j • V u)) =
      inner ℂ (X i s) (M i j (X j u)) +
        z*((e j : ℂ)*inner ℂ (X i s) (M i j (V u))) +
        z*((e i : ℂ)*inner ℂ (V s) (M i j (X j u))) +
        z^2*((e i : ℂ)*(e j : ℂ)*inner ℂ (V s) (M i j (V u))) := by
    simp only [alignedShift,map_add,map_mul,Complex.conj_ofReal,add_smul,mul_smul,X,shiftedFormGrad,
      add_apply,smul_apply,inner_add_left,inner_add_right,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_conj]
    ring
  rw [inner_complexFormPencil,inner_formPencil]
  change (∑ i,∑ j, inner ℂ (formGraphGrad 0 i s + conj (alignedShift k e z i) • V s)
    (M i j (formGraphGrad 0 j u + alignedShift k e z j • V u))) -
      (E : ℂ)*inner ℂ (V s) (V u) = _
  simp only [hentry,Finset.sum_add_distrib,← Finset.mul_sum]
  change _ = (∑ i,∑ j, inner ℂ (X i s) (M i j (X j u))) -
    (E : ℂ)*inner ℂ (V s) (V u) + _ + _ + _
  simp only [← Finset.mul_sum] at hleft
  rw [hright,hleft,hquad]
  ring

/-- If a physical vector has fixed Fourier label on coordinate `i`,
the shifted derivative on that coordinate acts by the corresponding
real momentum. -/
theorem shiftedFormGrad_eq_smul_of_supported (k : Phase) (u : formGraph 0)
    (i : Fin 3) (r : ℤ)
    (h : ∀ n : Index, n i ≠ r → mFourierCoeff (formGraphValue 0 u) n = 0) :
    shiftedFormGrad k i u = ((2*Real.pi*r+k i : ℝ) : ℂ) • formGraphValue 0 u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  change mFourierBasis.repr (shiftedFormGrad k i u) n =
    mFourierBasis.repr (((2*Real.pi*r+k i : ℝ) : ℂ) • formGraphValue 0 u) n
  rw [mFourierBasis_repr,mFourierBasis_repr]
  rw [← coefficientCLM_apply n (shiftedFormGrad k i u),
    ← coefficientCLM_apply n (((2*Real.pi*r+k i : ℝ) : ℂ) • formGraphValue 0 u)]
  simp only [shiftedFormGrad,add_apply,smul_apply,map_add,map_smul,
    smul_eq_mul,coefficientCLM_apply]
  have hs := (mem_formGraph 0 _).mp u.property i n
  change mFourierCoeff (formGraphGrad 0 i u) n =
    (momentum 0 n i : ℂ)*mFourierCoeff (formGraphValue 0 u) n at hs
  rw [hs]
  by_cases hn : n i = r
  · simp [momentum,hn]
    ring
  · simp [h n hn]

/-- The exact scalar shift in a sector with both invariant frequencies
fixed. Only the components of (v) in the invariant plane contribute. -/
theorem alignedShift_sector_pairing (A : Field) (hA : BoundedField A) (e v k : Phase)
    (hs : ∀ x i j, A x i j = A x j i) (hcol : ∀ x i, ∑ j, e j*A x i j = v i)
    (r : Index) (u s : formGraph 0)
    (hu : ∀ i, v i ≠ 0 → ∀ n : Index, n i ≠ r i → mFourierCoeff (formGraphValue 0 u) n = 0)
    (ht : ∀ i, v i ≠ 0 → ∀ n : Index, n i ≠ r i → mFourierCoeff (formGraphValue 0 s) n = 0)
    (τ E : ℝ) :
    inner ℂ s (complexFormPencil A hA E (alignedShift k e ((τ : ℂ)*Complex.I)) u) =
      inner ℂ s (formPencil A hA E k u) +
      (-(τ^2*(∑ i, e i*v i) : ℝ) +
        (2*τ*(∑ i, v i*(2*Real.pi*r i+k i)) : ℝ)*Complex.I) *
        inner ℂ (formGraphValue 0 s) (formGraphValue 0 u) := by
  let m : ℝ := ∑ i, v i*(2*Real.pi*r i+k i)
  have hd (w : formGraph 0)
      (hw : ∀ i, v i ≠ 0 → ∀ n : Index, n i ≠ r i → mFourierCoeff (formGraphValue 0 w) n = 0) :
      directedMomentum k v w = (m : ℂ) • formGraphValue 0 w := by
    unfold directedMomentum m
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hvi : v i = 0
    · simp [hvi]
    · rw [shiftedFormGrad_eq_smul_of_supported k w i (r i) (hw i hvi),smul_smul]
  rw [alignedShift_pencil_pairing A hA e v k hs hcol,hd u hu,hd s ht,
    inner_smul_right,inner_smul_left,Complex.conj_ofReal]
  dsimp only [m]
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring

end PeriodicAcoustic.Class31
