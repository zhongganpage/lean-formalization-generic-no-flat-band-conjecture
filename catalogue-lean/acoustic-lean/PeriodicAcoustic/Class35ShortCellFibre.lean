import PeriodicAcoustic.Class35ShortCellMomenta
import PeriodicAcoustic.Class38LayeredPhysicalCross
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Real-phase passage between an axial cover and its short-cell characters. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class35

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

private def axialCoverAddHom (m : ℕ) : Cell →+ Cell where
  toFun := axialCoverCell m
  map_zero' := by ext i; fin_cases i <;> simp [axialCoverCell]
  map_add' x y := by ext i; fin_cases i <;> simp [axialCoverCell]

private theorem axialCoverCell_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (axialCoverCell m) := by
  intro x
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  refine ⟨torusProjection (fun i => if i = 0 then y 0/(m : ℝ) else y i), ?_⟩
  ext i
  fin_cases i
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    change m • ((y 0/(m : ℝ) : ℝ) : UnitAddCircle) = (y 0 : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    exact congrArg (fun t : ℝ => (t : UnitAddCircle)) (by field_simp)
  · rfl
  · rfl

theorem axialCoverCell_measurePreserving (m : ℕ) (hm : 0 < m) :
    MeasurePreserving (axialCoverCell m) (volume : Measure Cell) volume :=
  AddMonoidHom.measurePreserving (f := axialCoverAddHom m) (axialCoverCell_continuous m)
    (axialCoverCell_surjective m hm) rfl

/-- Pull back to the axial cover and multiply by the chosen residue character. -/
def shortCellL2 (m : ℕ) (j : Fin m) : CellL2 →L[ℂ] CellL2 :=
  (characterL2Mul (axialSectorCharacter (j.val : ℤ))).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (axialCoverCell_measurePreserving m
      (Nat.zero_lt_of_lt j.isLt))).toContinuousLinearMap

theorem shortCellL2_ae (m : ℕ) (j : Fin m) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), shortCellL2 m j u x =
      mFourier (axialSectorCharacter (j.val : ℤ)) x * u (axialCoverCell m x) := by
  let h := axialCoverCell_measurePreserving m (Nat.zero_lt_of_lt j.isLt)
  let P : CellL2 →ₗᵢ[ℂ] CellL2 := Lp.compMeasurePreservingₗᵢ ℂ (axialCoverCell m) h
  filter_upwards [characterL2Mul_ae (axialSectorCharacter (j.val : ℤ)) (P u),
    Lp.coeFn_compMeasurePreserving (f := axialCoverCell m) u h] with x hx hp
  change characterL2Mul _ (P u) x = _
  rw [hx]
  exact congrArg (_ * ·) hp

private theorem shortCell_character (m : ℕ) (j : Fin m) (n : Index) (x : Cell) :
    mFourier (axialSectorCharacter (j.val : ℤ)) x * mFourier n (axialCoverCell m x) =
      mFourier (shortCellLabel m j n) x := by
  have h₀ : fourier (n 0) (m • x 0) = fourier ((m : ℤ) * n 0) (x 0) := by
    simp only [fourier_apply]
    rw [← natCast_zsmul (n := m), smul_smul, mul_comm (n 0)]
  have hadd (a b : ℤ) : fourier (a+b) (x 0) = fourier a (x 0) * fourier b (x 0) := by
    simp only [fourier_apply, add_smul, AddCircle.toCircle_add, Circle.coe_mul]
  have h₁ : axialSectorCharacter (j.val : ℤ) 1 = 0 := rfl
  have h₂ : axialSectorCharacter (j.val : ℤ) 2 = 0 := rfl
  have hax : axialCoverCell m x 0 = m • x 0 := rfl
  have hx₁ : axialCoverCell m x 1 = x 1 := rfl
  have hx₂ : axialCoverCell m x 2 = x 2 := rfl
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three, h₁, h₂, hax, hx₁, hx₂,
    shortCellLabel, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), fourier_zero,
    mul_one, h₀, hadd]
  change fourier (j.val : ℤ) (x 0) * _ = _
  ring

private theorem shortCellL2_basis (m : ℕ) (j : Fin m) (n : Index) :
    shortCellL2 m j (mFourierBasis n) = mFourierBasis (shortCellLabel m j n) := by
  let h := axialCoverCell_measurePreserving m (Nat.zero_lt_of_lt j.isLt)
  apply Lp.ext
  filter_upwards [shortCellL2_ae m j (mFourierBasis n),
    h.quasiMeasurePreserving.ae (coeFn_mFourierLp (d := Fin 3) 2 n),
    coeFn_mFourierLp (d := Fin 3) 2 (shortCellLabel m j n)] with x hx hu hv
  rw [hx, coe_mFourierBasis, hu, hv, shortCell_character]

theorem shortCellL2_coeff_image (m : ℕ) (j : Fin m) (u : CellL2) (n : Index) :
    mFourierCoeff (shortCellL2 m j u) (shortCellLabel m j n) = mFourierCoeff u n := by
  have hu : HasSum (fun i => mFourierCoeff u i • mFourierBasis i) u := by
    simpa only [mFourierBasis_repr] using mFourierBasis.hasSum_repr u
  have h := ((hu.mapL (shortCellL2 m j)).mapL (coefficientCLM (shortCellLabel m j n)))
  simp only [map_smul, shortCellL2_basis, coefficientCLM_apply, ← mFourierBasis_repr,
    HilbertBasis.repr_self] at h
  rw [← mFourierBasis_repr]
  apply h.unique
  convert hasSum_ite_eq n (mFourierCoeff u n) using 1
  ext i
  by_cases hi : i = n
  · subst i; simp [mFourierBasis_repr, lp.single_apply]
  · have hh := fun e : shortCellLabel m j n = shortCellLabel m j i =>
      hi ((shortCellLabel_injective m j e).symm)
    rw [lp.single_apply, Pi.single_eq_of_ne hh, smul_zero, ite_eq_right hi]

theorem shortCellL2_coeff_outside (m : ℕ) (j : Fin m) (u : CellL2) (n : Index)
    (hn : n ∉ range (shortCellLabel m j)) : mFourierCoeff (shortCellL2 m j u) n = 0 := by
  have hu : HasSum (fun i => mFourierCoeff u i • mFourierBasis i) u := by
    simpa only [mFourierBasis_repr] using mFourierBasis.hasSum_repr u
  have h := ((hu.mapL (shortCellL2 m j)).mapL (coefficientCLM n))
  simp only [map_smul, shortCellL2_basis, coefficientCLM_apply, ← mFourierBasis_repr,
    HilbertBasis.repr_self] at h
  have hz (i : Index) : (mFourierBasis.repr u i : ℂ) •
      (lp.single (E := fun _ : Index => ℂ) 2 (shortCellLabel m j i) (1 : ℂ)) n = 0 := by
    have hi : n ≠ shortCellLabel m j i := fun he => hn ⟨i, he.symm⟩
    rw [lp.single_apply, Pi.single_eq_of_ne hi, smul_zero]
  simp_rw [hz] at h
  simpa only [tsum_zero, mFourierBasis_repr] using h.tsum_eq.symm


private theorem l2_ext {u v : CellL2}
    (h : ∀ n, mFourierCoeff u n = mFourierCoeff v n) : u = v := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

/-- Componentwise derivative scale of the axial cover. -/
def shortCellScale (m : ℕ) : Fin 3 → ℝ := Fin.cases (m : ℝ) (fun _ => 1)

private theorem shortCellScale_ne_zero (m : ℕ) (j : Fin m) (i : Fin 3) :
    (shortCellScale m i : ℂ) ≠ 0 := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  refine Fin.cases ?_ (fun a => ?_) i
  · simpa [shortCellScale] using hm
  · simp [shortCellScale]

private theorem shortCell_momentum (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ)
    (s : ℝ) (n : Index) (i : Fin 3) :
    (momentum (linkedPhase b c s) (shortCellLabel m j n) i : ℂ) =
      (shortCellScale m i : ℂ) * (momentum (shortCellLinkedPhase m j b c s) n i : ℂ) := by
  refine Fin.cases ?_ (fun a => ?_) i
  · simp only [shortCellScale, Fin.cases_zero, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (shortCellLabel_axial_momentum m j b c s n)
  · simp only [shortCellScale, Fin.cases_succ, Complex.ofReal_one, one_mul]
    exact congrArg Complex.ofReal (shortCellLabel_transverse_momentum m j b c s n a)

/-- The cover transports the value and all three physical shifted gradients. -/
def shortCellFormLift (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ) (s : ℝ)
    (u : FormVector (shortCellLinkedPhase m j b c s)) : FormVector (linkedPhase b c s) where
  val := shortCellL2 m j u.val
  grad i := (shortCellScale m i : ℂ) • shortCellL2 m j (u.grad i)
  grad_coeff i n := by
    rw [← coefficientCLM_apply, map_smul, coefficientCLM_apply, smul_eq_mul]
    by_cases hn : n ∈ range (shortCellLabel m j)
    · obtain ⟨p, rfl⟩ := hn
      rw [shortCellL2_coeff_image, shortCellL2_coeff_image, u.grad_coeff, shortCell_momentum, mul_assoc]
    · rw [shortCellL2_coeff_outside _ _ _ _ hn, shortCellL2_coeff_outside _ _ _ _ hn, mul_zero, mul_zero]

def shortCellL2Restriction (m : ℕ) (j : Fin m) (u : CellL2) : CellL2 :=
  synthesizeL2 (fun n => mFourierCoeff u (shortCellLabel m j n))
    ((hasSum_sq_mFourierCoeff u).summable.comp_injective (shortCellLabel_injective m j))

@[simp] theorem shortCellL2Restriction_coeff (m : ℕ) (j : Fin m) (u : CellL2) (n : Index) :
    mFourierCoeff (shortCellL2Restriction m j u) n = mFourierCoeff u (shortCellLabel m j n) :=
  fourierCoeff_synthesizeL2 _ _ _

/-- Restrict a long-cell fibre vector to one character and remove its
covering scale from the derivatives. -/
def shortCellFormRestriction (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ) (s : ℝ)
    (u : FormVector (linkedPhase b c s)) : FormVector (shortCellLinkedPhase m j b c s) where
  val := shortCellL2Restriction m j u.val
  grad i := (shortCellScale m i : ℂ)⁻¹ • shortCellL2Restriction m j (u.grad i)
  grad_coeff i n := by
    rw [← coefficientCLM_apply, map_smul, coefficientCLM_apply, smul_eq_mul,
      shortCellL2Restriction_coeff, shortCellL2Restriction_coeff, u.grad_coeff,
      shortCell_momentum, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (shortCellScale_ne_zero m j i),
      one_mul]

private theorem coverCell_unique_residue (m : ℕ) (hm : 0 < m) (n : Index) :
    ∃ j : Fin m, ∀ a : Fin m, n ∈ range (shortCellLabel m a) ↔ a = j := by
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr₀ := Int.emod_nonneg (n 0) hmz.ne'
  have hr₁ := Int.emod_lt_of_pos (n 0) hmz
  let j : Fin m := ⟨(n 0 % (m : ℤ)).toNat, by omega⟩
  have hj : (j.val : ℤ) = n 0 % (m : ℤ) := Int.toNat_of_nonneg hr₀
  refine ⟨j, fun a => ?_⟩
  rw [shortCellLabel_range]
  change n 0 % (m : ℤ) = (a.val : ℤ) ↔ a = j
  rw [← hj, eq_comm]
  constructor
  · intro h
    exact Fin.ext (by exact_mod_cast h)
  · intro h
    exact congrArg (fun k : Fin m => (k.val : ℤ)) h

/-- The character embeddings give the entire long-cell L² space by a
finite sum of the short-cell restrictions. -/
theorem shortCellL2_sum (m : ℕ) (hm : 0 < m) (u : CellL2) :
    ∑ j : Fin m, shortCellL2 m j (shortCellL2Restriction m j u) = u := by
  classical
  apply l2_ext
  intro n
  rw [← coefficientCLM_apply, map_sum]
  simp only [coefficientCLM_apply]
  obtain ⟨j, hj⟩ := coverCell_unique_residue m hm n
  rw [Finset.sum_eq_single j]
  · obtain ⟨p, rfl⟩ := (hj j).2 rfl
    rw [shortCellL2_coeff_image, shortCellL2Restriction_coeff]
  · intro a _ ha
    exact shortCellL2_coeff_outside _ _ _ _ (fun h => ha ((hj a).1 h))
  · intro h
    exact (h (Finset.mem_univ j)).elim


private theorem shortCellL2_inner_same (m : ℕ) (a : Fin m) (u v : CellL2) :
    inner ℂ (shortCellL2 m a u) (shortCellL2 m a v) = inner ℂ u v := by
  let r := axialSectorCharacter (a.val : ℤ)
  let P : CellL2 →ₗᵢ[ℂ] CellL2 :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (axialCoverCell_measurePreserving m (Nat.zero_lt_of_lt a.isLt))
  have h (w : CellL2) : characterL2Mul (-r) (characterL2Mul r w) = w := by
    apply l2_ext
    intro n
    rw [characterL2Mul_coeff, characterL2Mul_coeff, sub_neg_eq_add, add_sub_cancel_right]
  change inner ℂ (characterL2Mul r (P u)) (characterL2Mul r (P v)) = _
  rw [characterL2Mul_inner_move, h]
  exact P.inner_map_map _ _

private theorem shortCellL2_inner_other (m : ℕ) (a j : Fin m) (ha : a ≠ j) (u v : CellL2) :
    inner ℂ (shortCellL2 m a u) (shortCellL2 m j v) = 0 := by
  have h := hasSum_prod_mFourierCoeff (shortCellL2 m a u) (shortCellL2 m j v)
  have hz (n : Index) : conj (mFourierCoeff (shortCellL2 m a u) n) *
      mFourierCoeff (shortCellL2 m j v) n = 0 := by
    by_cases hn : n ∈ range (shortCellLabel m a)
    · have hm : n ∉ range (shortCellLabel m j) := by
        intro hh
        rw [shortCellLabel_range] at hn hh
        exact ha (Fin.ext (by exact_mod_cast hn.symm.trans hh))
      rw [shortCellL2_coeff_outside _ _ _ _ hm, mul_zero]
    · rw [shortCellL2_coeff_outside _ _ _ _ hn, map_zero, zero_mul]
  simp_rw [hz] at h
  simpa only [L2.inner_def, RCLike.inner_apply', tsum_zero] using h.tsum_eq.symm

private theorem shortCellFormLift_grad_sum (m : ℕ) (hm : 0 < m) (b c : Fin 2 → ℝ)
    (s : ℝ) (u : FormVector (linkedPhase b c s)) (i : Fin 3) :
    ∑ j : Fin m, (shortCellFormLift m j b c s (shortCellFormRestriction m j b c s u)).grad i =
      u.grad i := by
  calc
    _ = ∑ j : Fin m, shortCellL2 m j (shortCellL2Restriction m j (u.grad i)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [shortCellFormLift, shortCellFormRestriction, map_smul, smul_smul,
        mul_inv_cancel₀ (shortCellScale_ne_zero m j i), one_smul]
    _ = _ := shortCellL2_sum m hm (u.grad i)

/-- In short-cell units the first row and first column each acquire a
factor of the covering degree. -/
def shortCellScaledField (m : ℕ) (A : Field) : Field :=
  fun x i j => shortCellScale m i * shortCellScale m j * A x i j

private theorem shortCellScaledField_continuous (m : ℕ) (A : Field)
    (hA : ∀ i j, Continuous fun x => A x i j) (i j : Fin 3) :
    Continuous fun x => shortCellScaledField m A x i j :=
  continuous_const.mul (hA i j)

private theorem shortCellL2_entry (m : ℕ) (a : Fin m) (A : Field)
    (hA : BoundedField (fun x => A (axialCoverCell m x)))
    (hB : BoundedField (shortCellScaledField m A))
    (i j : Fin 3) (u : CellL2) :
    ((shortCellScale m i * shortCellScale m j : ℝ) : ℂ) •
      fieldEntryCLM (fun x => A (axialCoverCell m x)) hA i j (shortCellL2 m a u) =
      shortCellL2 m a (fieldEntryCLM (shortCellScaledField m A) hB i j u) := by
  apply Lp.ext
  let h := axialCoverCell_measurePreserving m (Nat.zero_lt_of_lt a.isLt)
  let v := fieldEntryCLM (fun x => A (axialCoverCell m x)) hA i j (shortCellL2 m a u)
  let k : ℂ := ((shortCellScale m i * shortCellScale m j : ℝ) : ℂ)
  filter_upwards [Lp.coeFn_smul k v, shortCellL2_ae m a u,
    fieldEntryCLM_ae (fun x => A (axialCoverCell m x)) hA i j (shortCellL2 m a u),
    shortCellL2_ae m a (fieldEntryCLM (shortCellScaledField m A) hB i j u),
    h.quasiMeasurePreserving.ae (fieldEntryCLM_ae (shortCellScaledField m A) hB i j u)]
    with x hz hx hy hw ht
  change (k • v : CellL2) x = _
  rw [hz, Pi.smul_apply, smul_eq_mul]
  change k * (fieldEntryCLM (fun x => A (axialCoverCell m x)) hA i j (shortCellL2 m a u)) x = _
  rw [hy, hx, hw, ht]
  simp only [shortCellScaledField, Complex.ofReal_mul, k]
  ring

private theorem shortCellFormLift_weakForm (m : ℕ) (a j : Fin m) (b c : Fin 2 → ℝ)
    (s : ℝ) (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (v : FormVector (shortCellLinkedPhase m a b c s))
    (u : FormVector (shortCellLinkedPhase m j b c s)) :
    weakForm (fun x => A (axialCoverCell m x))
      (shortCellFormLift m a b c s v) (shortCellFormLift m j b c s u) =
      ∑ i, ∑ k, inner ℂ (shortCellL2 m a (v.grad i))
        (shortCellL2 m j (fieldEntryCLM (shortCellScaledField m A)
          (continuous_boundedField (shortCellScaledField_continuous m A hA)) i k (u.grad k))) := by
  let hL : BoundedField (fun x => A (axialCoverCell m x)) :=
    continuous_boundedField fun i k => (hA i k).comp (axialCoverCell_continuous m)
  let hS := continuous_boundedField (shortCellScaledField_continuous m A hA)
  rw [weakForm_eq_fieldEntryCLM _ hL]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  change inner ℂ ((shortCellScale m i : ℂ) • shortCellL2 m a (v.grad i))
    (fieldEntryCLM _ hL i k ((shortCellScale m k : ℂ) • shortCellL2 m j (u.grad k))) = _
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← inner_smul_right, shortCellL2_entry m j A hL hS]

theorem shortCellFormLift_weakForm_same (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ)
    (s : ℝ) (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (v u : FormVector (shortCellLinkedPhase m j b c s)) :
    weakForm (fun x => A (axialCoverCell m x))
      (shortCellFormLift m j b c s v) (shortCellFormLift m j b c s u) =
      weakForm (shortCellScaledField m A) v u := by
  rw [shortCellFormLift_weakForm m j j b c s A hA,
    weakForm_eq_fieldEntryCLM _ (continuous_boundedField (shortCellScaledField_continuous m A hA))]
  simp_rw [shortCellL2_inner_same]

theorem shortCellFormLift_weakForm_other (m : ℕ) (a j : Fin m) (haj : a ≠ j)
    (b c : Fin 2 → ℝ) (s : ℝ) (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (v : FormVector (shortCellLinkedPhase m a b c s))
    (u : FormVector (shortCellLinkedPhase m j b c s)) :
    weakForm (fun x => A (axialCoverCell m x))
      (shortCellFormLift m a b c s v) (shortCellFormLift m j b c s u) = 0 := by
  rw [shortCellFormLift_weakForm m a j b c s A hA]
  simp_rw [shortCellL2_inner_other m a j haj, Finset.sum_const_zero]


private theorem coverWeakForm_sum_right (m : ℕ) (hm : 0 < m) (b c : Fin 2 → ℝ)
    (s : ℝ) (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (v u : FormVector (linkedPhase b c s)) :
    weakForm (fun x => A (axialCoverCell m x)) v u =
      ∑ j : Fin m, weakForm (fun x => A (axialCoverCell m x)) v
        (shortCellFormLift m j b c s (shortCellFormRestriction m j b c s u)) := by
  let hL : BoundedField (fun x => A (axialCoverCell m x)) :=
    continuous_boundedField fun i k => (hA i k).comp (axialCoverCell_continuous m)
  let e (j : Fin m) := shortCellFormLift m j b c s (shortCellFormRestriction m j b c s u)
  let P (i k : Fin 3) := fieldEntryCLM (fun x => A (axialCoverCell m x)) hL i k
  simp_rw [weakForm_eq_fieldEntryCLM _ hL]
  change (∑ i, ∑ k, inner ℂ (v.grad i) (P i k (u.grad k))) =
    ∑ j : Fin m, ∑ i, ∑ k, inner ℂ (v.grad i) (P i k ((e j).grad k))
  calc
    _ = ∑ i, ∑ k, ∑ j : Fin m, inner ℂ (v.grad i) (P i k ((e j).grad k)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [← shortCellFormLift_grad_sum m hm b c s u k, map_sum, inner_sum]
    _ = ∑ i, ∑ j : Fin m, ∑ k, inner ℂ (v.grad i) (P i k ((e j).grad k)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem coverWeakForm_sum_left (m : ℕ) (hm : 0 < m) (b c : Fin 2 → ℝ)
    (s : ℝ) (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (v u : FormVector (linkedPhase b c s)) :
    weakForm (fun x => A (axialCoverCell m x)) v u =
      ∑ j : Fin m, weakForm (fun x => A (axialCoverCell m x))
        (shortCellFormLift m j b c s (shortCellFormRestriction m j b c s v)) u := by
  let hL : BoundedField (fun x => A (axialCoverCell m x)) :=
    continuous_boundedField fun i k => (hA i k).comp (axialCoverCell_continuous m)
  let e (j : Fin m) := shortCellFormLift m j b c s (shortCellFormRestriction m j b c s v)
  let P (i k : Fin 3) := fieldEntryCLM (fun x => A (axialCoverCell m x)) hL i k
  simp_rw [weakForm_eq_fieldEntryCLM _ hL]
  change (∑ i, ∑ k, inner ℂ (v.grad i) (P i k (u.grad k))) =
    ∑ j : Fin m, ∑ i, ∑ k, inner ℂ ((e j).grad i) (P i k (u.grad k))
  calc
    _ = ∑ i, ∑ k, ∑ j : Fin m, inner ℂ ((e j).grad i) (P i k (u.grad k)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [← shortCellFormLift_grad_sum m hm b c s v i, sum_inner]
    _ = ∑ i, ∑ j : Fin m, ∑ k, inner ℂ ((e j).grad i) (P i k (u.grad k)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem shortCellL2_inner_right (m : ℕ) (j : Fin m) (v u : CellL2) :
    inner ℂ (shortCellL2 m j v) u = inner ℂ v (shortCellL2Restriction m j u) := by
  classical
  conv_lhs => rw [← shortCellL2_sum m (Nat.zero_lt_of_lt j.isLt) u, inner_sum]
  rw [Finset.sum_eq_single j]
  · exact shortCellL2_inner_same _ _ _ _
  · intro a _ ha
    exact shortCellL2_inner_other _ _ _ ha.symm _ _
  · intro h
    exact (h (Finset.mem_univ j)).elim

private theorem shortCellL2_inner_left (m : ℕ) (j : Fin m) (v u : CellL2) :
    inner ℂ v (shortCellL2 m j u) = inner ℂ (shortCellL2Restriction m j v) u := by
  classical
  conv_lhs => rw [← shortCellL2_sum m (Nat.zero_lt_of_lt j.isLt) v, sum_inner]
  rw [Finset.sum_eq_single j]
  · exact shortCellL2_inner_same _ _ _ _
  · intro a _ ha
    exact shortCellL2_inner_other _ _ _ ha _ _
  · intro h
    exact (h (Finset.mem_univ j)).elim

private theorem shortCellFormLift_test_left (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ)
    (s : ℝ) (A : Field) (hA : ∀ i k, Continuous fun x => A x i k)
    (v : FormVector (shortCellLinkedPhase m j b c s)) (u : FormVector (linkedPhase b c s)) :
    weakForm (fun x => A (axialCoverCell m x)) (shortCellFormLift m j b c s v) u =
      weakForm (shortCellScaledField m A) v (shortCellFormRestriction m j b c s u) := by
  classical
  rw [coverWeakForm_sum_right m (Nat.zero_lt_of_lt j.isLt) b c s A hA, Finset.sum_eq_single j]
  · exact shortCellFormLift_weakForm_same m j b c s A hA v _
  · intro a _ ha
    exact shortCellFormLift_weakForm_other m j a ha.symm b c s A hA v _
  · intro h
    exact (h (Finset.mem_univ j)).elim

private theorem shortCellFormLift_test_right (m : ℕ) (j : Fin m) (b c : Fin 2 → ℝ)
    (s : ℝ) (A : Field) (hA : ∀ i k, Continuous fun x => A x i k)
    (v : FormVector (linkedPhase b c s)) (u : FormVector (shortCellLinkedPhase m j b c s)) :
    weakForm (fun x => A (axialCoverCell m x)) v (shortCellFormLift m j b c s u) =
      weakForm (shortCellScaledField m A) (shortCellFormRestriction m j b c s v) u := by
  classical
  rw [coverWeakForm_sum_left m (Nat.zero_lt_of_lt j.isLt) b c s A hA, Finset.sum_eq_single j]
  · exact shortCellFormLift_weakForm_same m j b c s A hA _ u
  · intro a _ ha
    exact shortCellFormLift_weakForm_other m a j ha b c s A hA _ u
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- The long-cell weak spectrum at a specified real phase is the union
of its finitely many short-cell character spectra at the same energy. -/
theorem present_axialCover_iff_shortCell (m : ℕ) (hm : 0 < m)
    (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (b c : Fin 2 → ℝ) (s E : ℝ) :
    Present (fun x => A (axialCoverCell m x)) (linkedPhase b c s) E ↔
      ∃ j : Fin m, Present (shortCellScaledField m A) (shortCellLinkedPhase m j b c s) E := by
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin m, shortCellL2Restriction m j u.val ≠ 0 := by
      by_contra! h
      apply hu
      calc
        _ = ∑ j : Fin m, shortCellL2 m j (shortCellL2Restriction m j u.val) :=
          (shortCellL2_sum m hm _).symm
        _ = 0 := by simp [h]
    refine ⟨j, shortCellFormRestriction m j b c s u, hj, fun v => ?_⟩
    have h := he (shortCellFormLift m j b c s v)
    rw [shortCellFormLift_test_left m j b c s A hA] at h
    change _ = (E : ℂ) * inner ℂ (shortCellL2 m j v.val) u.val at h
    rw [shortCellL2_inner_right] at h
    exact h
  · rintro ⟨j, u, hu, he⟩
    refine ⟨shortCellFormLift m j b c s u, ?_, fun v => ?_⟩
    · intro h
      change shortCellL2 m j u.val = 0 at h
      apply hu
      apply l2_ext
      intro n
      have heq := shortCellL2_coeff_image m j u.val n
      rw [h] at heq
      simpa only [← coefficientCLM_apply, map_zero] using heq.symm
    · rw [shortCellFormLift_test_right m j b c s A hA, he]
      change (E : ℂ) * inner ℂ (shortCellL2Restriction m j v.val) u.val =
        (E : ℂ) * inner ℂ v.val (shortCellL2 m j u.val)
      rw [shortCellL2_inner_left]


theorem shortCellScaledField_stationary (m : ℕ) (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) :
    shortCellScaledField m (stationaryField α G c) =
      stationaryField (fun x => (m : ℝ)^2 * α x) G (fun j => (m : ℝ) * c j) := by
  have hc (l : Fin 2) (i : Fin 3) :
      horizontalLift (fun j => (m : ℝ) * c j) l i = shortCellScale m i * horizontalLift c l i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [horizontalLift, shortCellScale]
  funext x i j
  simp only [shortCellScaledField, stationaryField, hc, mul_add]
  congr 1
  · by_cases hi : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hi
      simp [shortCellScale, pow_two]
    · simp [hi]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- The short-cell horizontal marking for a stationary tensor has
slope `m * c` and transverse parameter shifted by `2πjc`. -/
theorem present_stationary_axialCover_iff_shortCell (m : ℕ) (hm : 0 < m)
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (b c : Fin 2 → ℝ) (s E : ℝ) :
    Present (stationaryField (α ∘ axialCoverCell m) G c) (linkedPhase b c s) E ↔
      ∃ j : Fin m, Present
        (stationaryField (fun x => (m : ℝ)^2 * α x) G (fun i => (m : ℝ) * c i))
        (shortCellLinkedPhase m j b c s) E := by
  have hcover : (fun x => stationaryField α G c (axialCoverCell m x)) =
      stationaryField (α ∘ axialCoverCell m) G c := by
    have ht (x : Cell) : transversePoint (axialCoverCell m x) = transversePoint x := by
      funext i
      fin_cases i <;> rfl
    funext x i j
    simp only [stationaryField, ht, Function.comp_apply]
  simpa only [hcover, shortCellScaledField_stationary] using
    present_axialCover_iff_shortCell m hm _ (stationaryField_continuous α G c hα hG) b c s E

end PeriodicAcoustic.Class35





