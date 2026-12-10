import PeriodicAcoustic.Class214NonlinearLimit
import PeriodicAcoustic.Class214ScalarPath
import PeriodicAcoustic.Class214PassiveSign
import PeriodicAcoustic.Class214ActiveSign
import PeriodicAcoustic.AffineRellichInputs

/-! The determinant compensation in the actual weak Bloch graph. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class214

/-- One active axial increment with a constant passive block scaled to
preserve the mean determinant. -/
def determinantField (A : Field) (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (q : ℕ) (γ : ℝ) (t : Fin 3) (s : ℝ) : Field :=
  affineField (affineField A (axialStiffnessField t) s) (constantTensor P hP).field (passiveScale q γ s)

/-- Bounded weak graphs of the nonlinearly normalized determinant path
have a limit in the actual axial Fourier squares. The active form has no
passive-coordinate coercivity, and the bounded mass shift is common. -/
theorem determinant_physical_branch_limit
    (A : Field) (hA : BoundedField A) (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (W : CellL2 →L[ℂ] CellL2) (I : Finset (Fin 3)) (q : ℕ) (t : Fin 3) (k : Phase)
    {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (hSupported : ∀ x i j, i ∉ I ∨ j ∉ I → A x i j = 0)
    (hEll : ∀ x (v : Fin 3 → ℝ), a * (∑ i ∈ I, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j))
    (hPEll : RealElliptic (constantTensor P hP).field 0) (hW : ComplexCoercive W b)
    (energy : ℝ → ℝ) (u : ℝ → formGraph k)
    (hu : ∀ r ∈ Ioo (0 : ℝ) 1, ‖formGraphValue k (u r)‖ = 1)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : formGraph k,
      weakForm (determinantField A P hP q γ t r⁻¹) (formGraphEquiv k v) (formGraphEquiv k (u r)) +
        inner ℂ (formGraphValue k v) (W (formGraphValue k (u r))) =
          (↑(energy r/r) : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k (u r)))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt energy
      ((weakForm A (formGraphEquiv k (u r)) (formGraphEquiv k (u r)) +
        inner ℂ (formGraphValue k (u r)) (W (formGraphValue k (u r)))).re +
          deriv (normalizedPassiveScale q γ) r *
            (weakForm (constantTensor P hP).field (formGraphEquiv k (u r)) (formGraphEquiv k (u r))).re) r) :
    ∃ L ∈ axialSquareValues (k t), Tendsto energy (𝓝[>] 0) (𝓝 L) := by
  let Ha := axialBackgroundOperator A hA W k
  let PA := (constantTensor P hP).field
  let HP := (constantTensor P hP).boundedField
  let Hp := axialBackgroundOperator PA HP (0 : CellL2 →L[ℂ] CellL2) k
  have hPA := active_graph_fourierSign_bound A hA W I ha hb hSupported hEll hW k
  obtain ⟨C,_,ha_pos,ha_sign⟩ := hPA
  have hp_sign v s := constantPassive_graph_fourierSign_bound P hP hPEll k s v
  have hp_eq (v w : formGraph k) :
      inner ℂ v (Hp w) = weakForm PA (formGraphEquiv k v) (formGraphEquiv k w) := by
    simp only [Hp,inner_axialBackgroundOperator,zero_apply,inner_zero_right,add_zero]
  have hp_pos (v : formGraph k) : 0 ≤ (inner ℂ v (Hp v)).re := by
    rw [hp_eq]
    simpa only [zero_mul] using weakForm_floor HP hPEll (formGraphEquiv k v)
  refine determinant_rescaled_branch_limit k t Ha Hp (q := q) hγ energy u ha_pos hp_pos ha_sign hp_sign hu ?_ ?_
  · intro r hr v
    have h := heq r hr v
    let V := formGraphEquiv k v
    let U := formGraphEquiv k (u r)
    change weakForm (determinantField A P hP q γ t r⁻¹) V U + inner ℂ V.val (W U.val) = _ at h
    unfold determinantField at h
    rw [affineField_weakForm _ _
      (affineField_bounded A _ hA (axialStiffnessField_bounded t) _) HP,
      affineField_weakForm _ _ hA (axialStiffnessField_bounded t),weakForm_axialStiffnessField] at h
    have h' := congrArg (fun z : ℂ => (r : ℂ)*z) h
    have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    change inner ℂ (V.grad t) (U.grad t) + (r:ℂ)*inner ℂ v (Ha (u r)) +
      (normalizedPassiveScale q γ r : ℂ)*inner ℂ v (Hp (u r)) = _
    rw [hp_eq,show Ha = axialBackgroundOperator A hA W k from rfl,inner_axialBackgroundOperator,
      normalizedPassiveScale_eq_div q hγ hr.1]
    change inner ℂ (V.grad t) (U.grad t) + (r:ℂ)*(weakForm A V U + inner ℂ V.val (W U.val)) +
      (↑(r * passiveScale q γ r⁻¹) : ℂ)*weakForm PA V U =
        (energy r : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k (u r))
    push_cast at h' ⊢
    have hnonzero : (r:ℂ)*(r:ℂ)⁻¹ = 1 := mul_inv_cancel₀ hne
    rw [mul_add,mul_add,mul_add,← mul_assoc,hnonzero,one_mul,← mul_assoc] at h'
    have hRHS : (r:ℂ)*(↑(energy r)/(r:ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k (u r))) =
        ↑(energy r) * inner ℂ (formGraphValue k v) (formGraphValue k (u r)) := by
      rw [← mul_assoc,show (r:ℂ)*(↑(energy r)/(r:ℂ)) = ↑(energy r) by field_simp]
    rw [hRHS] at h'
    linear_combination h'
  · intro r hr
    rw [hp_eq,show Ha = axialBackgroundOperator A hA W k from rfl,inner_axialBackgroundOperator]
    exact hd r hr

end PeriodicAcoustic.Class214
