import PeriodicAcoustic.ContrastJoinSixMomentum
import PeriodicAcoustic.FieldAERepresentative
import PeriodicAcoustic.ConstantTensor
import Mathlib.Data.Int.Lemmas

/-! Three fixed material directions at the contrast-two join already
determine the coefficient field almost everywhere. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The constant tensor with material value `2a` along the unit-sign
direction `p` and value `a` on its orthogonal complement. -/
def contrastJoinSixConstant (a : ℝ) (p : Index) (i j : Fin 3) : ℝ :=
  a*(if i = j then 1 else 0) + (a/3)*(p i : ℝ)*(p j : ℝ)

theorem contrastJoinSixConstant_symmetric (a : ℝ) (p : Index) (i j : Fin 3) :
    contrastJoinSixConstant a p i j = contrastJoinSixConstant a p j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [contrastJoinSixConstant,ite_eq_right h,ite_eq_right (Ne.symm h)]
    ring

private theorem cast_direction_two (p : Index) (i : Fin 3) :
    (contrastJoinSixDirection p 2 i : ℝ) =
      -(contrastJoinSixDirection p 0 i : ℝ) - (contrastJoinSixDirection p 1 i : ℝ) := by
  fin_cases i <;> norm_num [contrastJoinSixDirection,Fin.ext_iff] <;> ring

private theorem contrastJoinSix_eq_const_of_rows (C : Fin 3 → Fin 3 → ℝ)
    (a : ℝ) (p : Index) (hp : ∀ j, (p j).natAbs = 1)
    (hAp : ∀ i, (∑ l, C i l * (p l : ℝ)) = 2*a*(p i : ℝ))
    (hAq₀ : ∀ i, (∑ l, C i l * (contrastJoinSixDirection p 0 l : ℝ)) =
      a*(contrastJoinSixDirection p 0 i : ℝ))
    (hAq₁ : ∀ i, (∑ l, C i l * (contrastJoinSixDirection p 1 l : ℝ)) =
      a*(contrastJoinSixDirection p 1 i : ℝ)) :
    C = contrastJoinSixConstant a p := by
  funext i j
  have hsq : (p j : ℝ)^2 = 1 := by
    have hp' : (p j).natAbs = (1 : ℤ).natAbs := hp j
    have hi := Int.natAbs_eq_iff_sq_eq.mp hp'
    exact_mod_cast hi
  have hpj : (p j : ℝ) ≠ 0 := by
    intro hzero
    simp [hzero] at hsq
  have hq (j : Fin 3) :
      (∑ l, C i l * (contrastJoinSixDirection p j l : ℝ)) =
        a*(contrastJoinSixDirection p j i : ℝ) := by
    fin_cases j
    · exact hAq₀ i
    · exact hAq₁ i
    · change (∑ l, C i l * (contrastJoinSixDirection p 2 l : ℝ)) =
        a*(contrastJoinSixDirection p 2 i : ℝ)
      simp only [cast_direction_two,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
        hAq₀,hAq₁]
  have hqcomp (l : Fin 3) :
      (contrastJoinSixDirection p j l : ℝ) =
        (p l : ℝ) - (if l = j then 3*(p j : ℝ) else 0) := by
    by_cases h : l = j
    · subst l
      simp only [contrastJoinSixDirection,ite_true,Int.cast_neg,Int.cast_mul,Int.cast_ofNat]
      ring
    · simp [contrastJoinSixDirection,h]
  have hrow : (∑ l, C i l * (contrastJoinSixDirection p j l : ℝ)) =
      (∑ l, C i l * (p l : ℝ)) - C i j*(3*(p j : ℝ)) := by
    simp only [hqcomp,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero]
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j)]
  have he := hq j
  rw [hrow,hAp i] at he
  have hprod : (a/3)*(p i : ℝ)*(p j : ℝ)*(p j : ℝ) = (a/3)*(p i : ℝ) := by
    calc
      _ = (a/3)*(p i : ℝ)*((p j : ℝ)^2) := by ring
      _ = _ := by rw [hsq,mul_one]
  apply mul_right_cancel₀ hpj
  rw [contrastJoinSixConstant,add_mul,hprod]
  by_cases hij : i = j
  · subst i
    simp only [contrastJoinSixDirection,ite_true,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,
      mul_one] at he ⊢
    linear_combination -(1/3 : ℝ)*he
  · simp only [contrastJoinSixDirection,hij,ite_false,mul_zero,zero_mul,zero_add] at he ⊢
    linear_combination -(1/3 : ℝ)*he

/-- The material relations on the three fixed sign directions determine
the field up to a null set. -/
theorem ae_eq_contrastJoinSixConstant_of_material_rows {A : Field} {a : ℝ} {p : Index}
    (hp : ∀ j, (p j).natAbs = 1)
    (hAp : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (p l : ℝ)) = 2*a*(p i : ℝ))
    (hAq₀ : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (contrastJoinSixDirection p 0 l : ℝ)) =
        a*(contrastJoinSixDirection p 0 i : ℝ))
    (hAq₁ : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (contrastJoinSixDirection p 1 l : ℝ)) =
        a*(contrastJoinSixDirection p 1 i : ℝ)) :
    A =ᵐ[volume] fun _ => contrastJoinSixConstant a p := by
  filter_upwards [hAp,hAq₀,hAq₁] with x h₁ h₂ h₃
  exact contrastJoinSix_eq_const_of_rows (A x) a p hp h₁ h₂ h₃

/-- Once the three material directions have been established almost
everywhere, every energy is omitted at some real phase. -/
theorem noFlatOn_univ_of_contrastJoinSix_material_rows {A : Field} {a : ℝ} {p : Index}
    (ha : 0 < a) (hp : ∀ j, (p j).natAbs = 1)
    (hAp : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (p l : ℝ)) = 2*a*(p i : ℝ))
    (hAq₀ : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (contrastJoinSixDirection p 0 l : ℝ)) =
        a*(contrastJoinSixDirection p 0 i : ℝ))
    (hAq₁ : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (contrastJoinSixDirection p 1 l : ℝ)) =
        a*(contrastJoinSixDirection p 1 i : ℝ)) :
    NoFlatOn A univ := by
  let B := contrastJoinSixConstant a p
  let hB := contrastJoinSixConstant_symmetric a p
  have hAB : A =ᵐ[volume] (constantTensor B hB).field := by
    filter_upwards [ae_eq_contrastJoinSixConstant_of_material_rows hp hAp hAq₀ hAq₁] with x hx
    rw [hx]
    funext i j
    exact (constantTensor_field B hB x i j).symm
  have h00 : 0 < B 0 0 := by
    change 0 < contrastJoinSixConstant a p 0 0
    rw [contrastJoinSixConstant,ite_eq_left rfl,mul_one,mul_assoc,← pow_two]
    positivity
  intro E _
  obtain ⟨k,_,hk⟩ := constantTensor_omitted_in_open B hB h00 E univ isOpen_univ univ_nonempty
  exact ⟨k,fun h => hk ((present_congr_ae hAB k E).mp h)⟩

end PeriodicAcoustic
