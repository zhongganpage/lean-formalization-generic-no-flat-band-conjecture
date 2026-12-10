import PeriodicAcoustic.Class53MatrixSquareForm
import PeriodicAcoustic.Class52FiniteForms

/-! Exactly restrict or retain whole matrix-stencil rows, with the
constant diagonal on the entire exterior. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- All output labels reached by a finite input set and a matrix stencil. -/
def matrixReachedOutputs (L : MatrixStencil) (F : Finset Index) : Finset Index :=
  F.biUnion fun r => (L.map fun p => r+p.1).toFinset

/-- The source lower rule keeps a square only if all its inputs lie in F. -/
def retainMatrixOutput (L : MatrixStencil) (F : Finset Index) (l : Index) : Prop :=
  ∀ p ∈ L, l-p.1 ∈ F

def finiteMatrixStencilRow (L : MatrixStencil) (k : Phase) (F : Finset Index)
    (z : F → ℂ) (l : Index) (i : Fin 3) : ℂ :=
  matrixStencilRow L k (Class52.extendCoefficients F z) l i

theorem finiteMatrixStencilRow_zero_of_not_reached (L : MatrixStencil) (k : Phase)
    (F : Finset Index) (z : F → ℂ) (l : Index) (i : Fin 3)
    (h : l ∉ matrixReachedOutputs L F) :
    finiteMatrixStencilRow L k F z l i = 0 := by
  unfold finiteMatrixStencilRow matrixStencilRow
  apply Finset.sum_eq_zero
  intro j _
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have hn : l-p.1 ∉ F := by
    intro hr
    apply h
    exact Finset.mem_biUnion.mpr ⟨l-p.1,hr,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p,hp,sub_add_cancel l p.1⟩)⟩
  simp [Class52.extendCoefficients,hn]

theorem finiteMatrixStencilRow_eq_of_retained (L : MatrixStencil) (k : Phase)
    (F : Finset Index) (c : Index → ℂ) (l : Index) (i : Fin 3)
    (h : retainMatrixOutput L F l) :
    finiteMatrixStencilRow L k F (fun r => c r) l i = matrixStencilRow L k c l i := by
  unfold finiteMatrixStencilRow matrixStencilRow
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [Class52.extendCoefficients,h p hp]

theorem finiteMatrixStencilRow_eq_of_supported (L : MatrixStencil) (k : Phase)
    (F : Finset Index) (c : Index → ℂ) (hc : ∀ r ∉ F, c r = 0) (l : Index) (i : Fin 3) :
    finiteMatrixStencilRow L k F (fun r => c r) l i = matrixStencilRow L k c l i := by
  have h : Class52.extendCoefficients F (fun r => c r) = c := by
    funext r
    by_cases hr : r ∈ F <;> simp [Class52.extendCoefficients,hr,hc]
  rw [finiteMatrixStencilRow,h]

/-- The finite energy-shifted comparison for the chosen output rows. -/
def finiteMatrixSquareForm {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (k : Phase) (E : ℝ) (F : Finset Index) (O : ι → Finset Index) (z : F → ℂ) : ℝ :=
  (∑ r : F, (constantMatrixDiagonal D.constant k r-E)*‖z r‖^2)+
    ∑ j, ∑ l ∈ O j, D.weight j*∑ i, ‖finiteMatrixStencilRow (D.factor j) k F z l i‖^2

/-- The exact exterior part of the shifted constant diagonal. -/
def exteriorMatrixDiagonal (C : MaterialMatrix) (k : Phase) (E : ℝ)
    (F : Finset Index) (c : Index → ℂ) : ℝ :=
  ∑' r : ↑(F : Set Index)ᶜ, (constantMatrixDiagonal C k r-E)*‖c r‖^2

private theorem shiftedConstantMatrixDiagonal_hasSum (C : MaterialMatrix) (E : ℝ) {k : Phase}
    (u : FormVector k) :
    HasSum (fun r => (constantMatrixDiagonal C k r-E)*‖mFourierCoeff u.val r‖^2)
      (constantMatrixEnergy C u-E*‖u.val‖^2) := by
  apply ((constantMatrixDiagonal_hasSum C u).sub ((Class49.Transverse.sq_sum u.val).mul_left E)).congr_fun
  intro r
  ring

private theorem matrixWeakEnergy_shifted_eq_rows {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (E : ℝ) {k : Phase} (u : FormVector k) :
    matrixWeakEnergy D.field u-E*‖u.val‖^2 =
      (∑' r, (constantMatrixDiagonal D.constant k r-E)*‖mFourierCoeff u.val r‖^2)+
        ∑ j, ∑' l, D.weight j * ∑ i, ‖matrixStencilRow (D.factor j) k (mFourierCoeff u.val) l i‖^2 := by
  rw [matrixWeakEnergy_eq_rows,(constantMatrixDiagonal_hasSum D.constant u).tsum_eq,
    (shiftedConstantMatrixDiagonal_hasSum D.constant E u).tsum_eq]
  ring

/-- The upper finite comparison is the exact physical shifted form on
the trial space, with every reached square output. -/
theorem matrixWeakEnergy_eq_upper_of_supported {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) {k : Phase} (E : ℝ) (u : FormVector k) (F : Finset Index)
    (hu : ∀ r ∉ F, mFourierCoeff u.val r = 0) :
    matrixWeakEnergy D.field u-E*‖u.val‖^2 =
      finiteMatrixSquareForm D k E F (fun j => matrixReachedOutputs (D.factor j) F)
        (fun r => mFourierCoeff u.val r) := by
  rw [matrixWeakEnergy_shifted_eq_rows,finiteMatrixSquareForm]
  congr 1
  · rw [Finset.sum_coe_sort F (fun r : Index =>
      (constantMatrixDiagonal D.constant k r-E)*‖mFourierCoeff u.val r‖^2)]
    exact tsum_eq_sum (fun r hr => by simp [hu r hr])
  · apply Finset.sum_congr rfl
    intro j _
    simp_rw [← finiteMatrixStencilRow_eq_of_supported (D.factor j) k F _ hu]
    apply tsum_eq_sum
    intro l hl
    simp [finiteMatrixStencilRow_zero_of_not_reached _ _ _ _ _ _ hl]

/-- Dropping all nonretained matrix squares bounds the actual form below
by the finite lower form plus the entire shifted exterior diagonal. -/
theorem matrixWeakEnergy_ge_lower_retained {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) {k : Phase} (E : ℝ) (u : FormVector k)
    (F : Finset Index) (O : ι → Finset Index)
    (hO : ∀ j l, l ∈ O j → retainMatrixOutput (D.factor j) F l) :
    finiteMatrixSquareForm D k E F O (fun r => mFourierCoeff u.val r)+
      exteriorMatrixDiagonal D.constant k E F (mFourierCoeff u.val) ≤
      matrixWeakEnergy D.field u-E*‖u.val‖^2 := by
  rw [matrixWeakEnergy_shifted_eq_rows,finiteMatrixSquareForm]
  have hs := (shiftedConstantMatrixDiagonal_hasSum D.constant E u).summable
  rw [← hs.sum_add_tsum_compl (s := F),Finset.sum_coe_sort F (fun r : Index =>
    (constantMatrixDiagonal D.constant k r-E)*‖mFourierCoeff u.val r‖^2)]
  change _ ≤ (_+exteriorMatrixDiagonal D.constant k E F (mFourierCoeff u.val))+_
  rw [add_right_comm]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun l hl => ?_)))
    (((matrixStencilRow_hasSum (D.factor j) u).summable.mul_left (D.weight j)).sum_le_tsum _
      (fun l _ => mul_nonneg (D.weight_nonneg j) (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  simp_rw [finiteMatrixStencilRow_eq_of_retained (D.factor j) k F _ l _ (hO j l hl)]

/-- The exterior shifted form is nonnegative, and strictly positive on
any state with nonzero exterior Fourier mass, above a strict diagonal cut. -/
theorem exteriorMatrixDiagonal_pos_of_outside (C : MaterialMatrix) {k : Phase} (E : ℝ)
    (u : FormVector k) (F : Finset Index) (hF : ∀ r ∉ F, E < constantMatrixDiagonal C k r)
    (hOutside : ∃ r ∉ F, mFourierCoeff u.val r ≠ 0) :
    0 < exteriorMatrixDiagonal C k E F (mFourierCoeff u.val) := by
  obtain ⟨r,hr,hc⟩ := hOutside
  have hs := (shiftedConstantMatrixDiagonal_hasSum C E u).summable
  exact (hs.subtype ((F : Set Index)ᶜ)).tsum_pos
    (fun n => mul_nonneg (sub_nonneg.mpr (hF n n.property).le) (sq_nonneg _)) ⟨r,hr⟩
    (mul_pos (sub_pos.mpr (hF r hr)) (sq_pos_of_pos (norm_pos_iff.mpr hc)))

end PeriodicAcoustic.Class53
