import PeriodicAcoustic.VariableScalarConductivity

/-! The marked-axis branch of exact imaginary alignment, including a
bounded weighted mass and a bounded zero-order term. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The weak fibre equation with a bounded zero-order term and a
bounded mass operator on the right-hand side. -/
def PresentWithPotentialAndMass (A : Field) (W M : CellL2 →L[ℂ] CellL2)
    (k : Phase) (E : ℝ) : Prop :=
  ∃ u : FormVector k, u.val ≠ 0 ∧ ∀ v : FormVector k,
    weakForm A v u + inner ℂ v.val (W u.val) = (E : ℂ) * inner ℂ v.val (M u.val)

theorem presentWithPotentialAndMass_iff (A : Field) (W M : CellL2 →L[ℂ] CellL2)
    (k : Phase) (E : ℝ) :
    PresentWithPotentialAndMass A W M k E ↔
      PresentWithPotential A (W-(E : ℂ) • M) k 0 := by
  constructor <;> rintro ⟨u,hu,h⟩ <;> refine ⟨u,hu,fun v => ?_⟩
  · simp only [sub_apply,smul_apply,inner_sub_right,inner_smul_right,Complex.ofReal_zero,zero_mul]
    linear_combination h v
  · have hp := h v
    simp only [sub_apply,smul_apply,inner_sub_right,inner_smul_right,Complex.ofReal_zero,zero_mul] at hp
    linear_combination hp

/-- The marked component of a fixed aligned direction cannot be zero
or negative when the alignment weight is positive. -/
theorem markedAxisAlignment_component_pos (B : Field) (e : Phase) (θ : Cell → ℝ)
    (hθ : ∀ x, 0 < θ x) {a : ℝ} (ha : 0 < a) (hell : RealElliptic B a)
    (halign : ∀ x i, (∑ j, B x i j * e j) = if i = 0 then θ x else 0) :
    0 < e 0 := by
  have he : e ≠ 0 := by
    intro hz
    have h := halign (0 : Cell) 0
    simp only [hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero,ite_true] at h
    exact (hθ 0).ne' h.symm
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, e i ≠ 0 := by
    by_contra! h
    exact he (funext h)
  have hs : 0 < ∑ i, e i^2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f := fun i : Fin 3 => e i^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hpair : (∑ i, ∑ j, B 0 i j * (e i * e j)) = θ 0 * e 0 := by
    calc
      _ = ∑ i, (∑ j, B 0 i j * e j) * e i := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp [halign,ite_mul]
  have hpos : 0 < θ 0 * e 0 := (mul_pos ha hs).trans_le ((hell 0 e).trans_eq hpair)
  by_contra! he₀
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hθ 0).le he₀)) hpos

/-- Class 31 for one marked coordinate, listed first, with an arbitrary
aligned direction and bounded operator coupling the axial Fourier sectors. -/
theorem markedAxisAlignment_scalarSmooth_omitted_in_open (B : Field)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hsym : ∀ x i j, B x i j = B x j i) (hinv : AxiallyInvariant B)
    (e : Phase) (θ : Cell → ℝ) (hθ : ∀ x, 0 < θ x)
    (halign : ∀ x i, (∑ j, B x i j * e j) = if i = 0 then θ x else 0)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic B a)
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential (fun x i j => B x i j * f x^2) Q k E := by
  have he := markedAxisAlignment_component_pos B e θ hθ ha hell halign
  let d (j : Fin 3) : ℝ := e j / e 0
  have hd : d 0 = 1 := div_self he.ne'
  have hcol x (i : Fin 3) (hi : i ≠ 0) : ∑ j, d j * B x i j = 0 := by
    calc
      _ = (e 0)⁻¹ * ∑ j, B x i j * e j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [d,div_eq_mul_inv]
        ring
      _ = _ := by rw [halign,ite_eq_right hi,mul_zero]
  exact obliqueMetric_scalarSmooth_omitted_in_open B hB hsym d hd hinv hcol a ha hell f hf hpos
    Q E U hU hne

/-- The one-marked-coordinate alignment excludes a fixed energy in the
presence of a bounded real potential and a bounded periodic mass density. -/
theorem markedAxisAlignment_scalarSmooth_density_omitted_in_open (B : Field)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hsym : ∀ x i j, B x i j = B x j i) (hinv : AxiallyInvariant B)
    (e : Phase) (θ : Cell → ℝ) (hθ : ∀ x, 0 < θ x)
    (halign : ∀ x i, (∑ j, B x i j * e j) = if i = 0 then θ x else 0)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic B a)
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (E : ℝ) (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotentialAndMass (fun x i j => B x i j * f x^2)
      (potentialOperator V hV) (potentialOperator ρ hρ) k E := by
  obtain ⟨k,hk,hnot⟩ := markedAxisAlignment_scalarSmooth_omitted_in_open
    B hB hsym hinv e θ hθ halign ha hell f hf hpos
    (potentialOperator V hV-(E : ℂ) • potentialOperator ρ hρ) 0 U hU hne
  exact ⟨k,hk,fun h => hnot ((presentWithPotentialAndMass_iff _ _ _ _ _).mp h)⟩

end PeriodicAcoustic
