import PeriodicAcoustic.Class69PhysicalLiouvilleConformalVariation
import PeriodicAcoustic.Class69PhysicalMassNormalization

/-! The source Liouville example in the literal separated weak-fibre
data. The field is exactly the one whose transported shape varies. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

structure LiouvilleProfiles where
  u : C(UnitAddCircle,ℝ)
  v : C(UnitAddCircle,ℝ)
  a : C(UnitAddCircle,ℝ)
  b₁ : C(UnitAddCircle,ℝ)
  b₂ : C(UnitAddCircle,ℝ)
  w₁ : C(UnitAddCircle,ℝ)
  w₂ : C(UnitAddCircle,ℝ)
  r₀ : C(UnitAddCircle,ℝ)
  d₀ : ℝ

private def transverseCoordinateProfile (f : C(UnitAddCircle,ℝ)) (i : Fin 2) : C(TransverseCell,ℝ) :=
  ⟨fun y => f (y i),f.continuous.comp (continuous_apply i)⟩

namespace LiouvilleProfiles

variable (p : LiouvilleProfiles)

def mass : C(TransverseCell,ℝ) := transverseCoordinateProfile p.u 0+transverseCoordinateProfile p.v 1

def potential₁ : C(TransverseCell,ℝ) := transverseCoordinateProfile p.w₁ 0+transverseCoordinateProfile p.w₂ 1

def diagonal₂ (i : Fin 2) : C(TransverseCell,ℝ) :=
  if i = 0 then ContinuousMap.const _ p.d₀+transverseCoordinateProfile p.v 1
  else ContinuousMap.const _ p.d₀-transverseCoordinateProfile p.u 0

def potential₂ : C(TransverseCell,ℝ) :=
  p.diagonal₂ 0*transverseCoordinateProfile p.w₁ 0+p.diagonal₂ 1*transverseCoordinateProfile p.w₂ 1

def separated : SeparatedFieldData (Fin 2) where
  transverseMass := p.mass
  axialConductivity := p.a
  axialDensity := p.r₀
  transverseTime := ![p.b₁,p.b₂]
  transverseTensor k i j :=
    if k = 0 then ContinuousMap.const _ ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    else if i = j then p.diagonal₂ i else 0
  transverseDensity := ![p.potential₁,p.potential₂]

theorem separated_field_eq : p.separated.field =
    liouvillePrincipalField p.a p.b₁ p.b₂ p.u p.v p.d₀ := by
  funext x i j
  revert j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp [separated,SeparatedFieldData.field,liouvillePrincipalField,
        Ne.symm (Fin.succ_ne_zero j)]
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [separated,SeparatedFieldData.field,liouvillePrincipalField,
        Fin.succ_ne_zero i]
    · simp only [SeparatedFieldData.field,Fin.cases_succ,liouvillePrincipalField,
        Matrix.diagonal_apply,Fin.succ_inj]
      fin_cases i <;> fin_cases j <;>
        simp [separated,mass,diagonal₂,transverseCoordinateProfile,transversePoint,
          separatedCellProfile,Fin.sum_univ_two,Matrix.one_apply]

theorem separated_density_eq (x : Cell) : p.separated.density x =
    p.r₀ (x 0)*p.mass (transversePoint x)+
      p.b₁ (x 0)*p.potential₁ (transversePoint x)+p.b₂ (x 0)*p.potential₂ (transversePoint x) := by
  simp only [separated,SeparatedFieldData.density,separatedCellProfile,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem mass_positive (hu : ∀ x, 0 < p.u x) (hv : ∀ x, 0 < p.v x) (y : TransverseCell) :
    0 < p.mass y :=
  add_pos (hu (y 0)) (hv (y 1))

theorem transverseTime_positive (h₁ : ∀ x, 0 < p.b₁ x) (h₂ : ∀ x, 0 < p.b₂ x) :
    ∀ j x, 0 < p.separated.transverseTime j x := by
  intro j x
  fin_cases j
  · exact h₁ x
  · exact h₂ x

private theorem positive_diagonalQuadratic (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) : 0 < a*(v 0*v 0)+b*(v 1*v 1) := by
  by_cases h₀ : v 0 = 0
  · have h₁ : v 1 ≠ 0 := by
      intro h
      apply hv
      funext i
      fin_cases i
      · exact h₀
      · exact h
    rw [h₀,zero_mul,mul_zero,zero_add]
    exact mul_pos hb (mul_self_pos.mpr h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (mul_self_pos.mpr h₀))
      (mul_nonneg hb.le (mul_self_nonneg _))

theorem transverseTensor_positive
    (hu : ∀ x, 0 < p.u x) (hv : ∀ x, 0 < p.v x) (huD : ∀ x, p.u x < p.d₀) :
    ∀ j y (v : Fin 2 → ℝ), v ≠ 0 →
      0 < ∑ i, ∑ l, p.separated.transverseTensor j i l y*(v i*v l) := by
  intro j y v hv₀
  fin_cases j
  · simpa [separated,Fin.sum_univ_two,Matrix.one_apply] using
      positive_diagonalQuadratic 1 1 zero_lt_one zero_lt_one v hv₀
  · have hd : 0 < p.d₀ := (hu (y 0)).trans (huD (y 0))
    simpa [separated,diagonal₂,transverseCoordinateProfile,Fin.sum_univ_two] using
      positive_diagonalQuadratic (p.d₀+p.v (y 1)) (p.d₀-p.u (y 0))
        (add_pos hd (hv (y 1))) (sub_pos.mpr (huD (y 0))) v hv₀

/-- A constant positive background density can be chosen so the two
literal potential profiles give a strictly positive total density. -/
theorem exists_positive_background_density
    (hu : ∀ x, 0 < p.u x) (hv : ∀ x, 0 < p.v x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, 0 < ({p with r₀ := ContinuousMap.const _ r} : LiouvilleProfiles).separated.density x := by
  obtain ⟨y,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set TransverseCell).Nonempty) p.mass.continuous.continuousOn
  let m₀ := p.mass y
  have h₀ : 0 < m₀ := p.mass_positive hu hv y
  let K := ‖p.b₁‖*‖p.potential₁‖+‖p.b₂‖*‖p.potential₂‖
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let r := (K+1)/m₀
  have hr : 0 < r := div_pos (add_pos_of_nonneg_of_pos hK zero_lt_one) h₀
  refine ⟨r,hr,fun x => ?_⟩
  rw [separated_density_eq]
  change 0 < r*p.mass (transversePoint x)+
    p.b₁ (x 0)*p.potential₁ (transversePoint x)+p.b₂ (x 0)*p.potential₂ (transversePoint x)
  have hMain : K+1 ≤ r*p.mass (transversePoint x) := by
    rw [show K+1 = r*m₀ from (div_mul_cancel₀ _ h₀.ne').symm]
    exact mul_le_mul_of_nonneg_left (hmin (mem_univ _)) hr.le
  have hB (b : C(UnitAddCircle,ℝ)) (V : C(TransverseCell,ℝ)) :
      -(‖b‖*‖V‖) ≤ b (x 0)*V (transversePoint x) := by
    have hh : |b (x 0)*V (transversePoint x)| ≤ ‖b‖*‖V‖ := by
      rw [abs_mul]
      exact mul_le_mul (b.norm_coe_le_norm _) (V.norm_coe_le_norm _)
        (abs_nonneg _) (norm_nonneg _)
    exact (abs_le.mp hh).1
  have h₁ := hB p.b₁ p.potential₁
  have h₂ := hB p.b₂ p.potential₂
  dsimp only [K] at hMain
  linarith only [hMain,h₁,h₂]

end LiouvilleProfiles

end PeriodicAcoustic.Class69

