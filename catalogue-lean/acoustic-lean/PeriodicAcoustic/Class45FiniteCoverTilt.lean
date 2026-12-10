import PeriodicAcoustic.Class45LiteralExample
import PeriodicAcoustic.Class45PreliminaryTiltShear
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Real.Irrational

/-! A finite cover retains the integral marking of the period lattice.
An irrational constant tilt survives every marked triangular linear shear
that descends to such a cover. -/

noncomputable section

open UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Class45

open Class37 Class43

/-- The fixed inclusion of integral periods in the real marked coordinate
space. -/
def markedPeriodVector {ι : Type*} : (ι → ℤ) →+ (ι → ℝ) where
  toFun p i := p i
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

/-- The real lattice corresponding to a subgroup of marked integral periods. -/
def markedRealPeriodLattice {ι : Type*} (Λ : AddSubgroup (ι → ℤ)) :
    AddSubgroup (ι → ℝ) :=
  Λ.map markedPeriodVector

/-- Add a multiple of coordinate `j` to coordinate `i`, fixing the other
marked coordinates. -/
def markedLinearShear {ι : Type*} [DecidableEq ι] (i j : ι) (s : ℝ) :
    (ι → ℝ) →+ (ι → ℝ) where
  toFun x k := if k = i then x k + s*x j else x k
  map_zero' := by ext k; simp
  map_add' _ _ := by
    ext k
    by_cases h : k = i
    · simp [h]
      ring
    · simp [h]

/-- A marked shear descends from the cover associated with `Λ` to the cover
associated with `Γ` exactly when it sends every period of `Λ` into `Γ`. -/
def MarkedLinearShearDescends {ι : Type*} [DecidableEq ι] (i j : ι)
    (Λ Γ : AddSubgroup (ι → ℤ)) (s : ℝ) : Prop :=
  markedRealPeriodLattice Λ ≤ (markedRealPeriodLattice Γ).comap (markedLinearShear i j s)

theorem markedLinearShearDescends_iff_periods {ι : Type*} [DecidableEq ι] (i j : ι)
    (Λ Γ : AddSubgroup (ι → ℤ)) (s : ℝ) :
    MarkedLinearShearDescends i j Λ Γ s ↔
      ∀ p ∈ Λ, ∃ q ∈ Γ,
        markedPeriodVector q = markedLinearShear i j s (markedPeriodVector p) := by
  constructor
  · intro h p hp
    exact AddSubgroup.mem_map.mp (h (AddSubgroup.mem_map.mpr ⟨p,hp,rfl⟩))
  · rintro h _ ⟨p,hp,rfl⟩
    exact AddSubgroup.mem_map.mpr (h p hp)

/-- The lattice condition is equivalent to an actual additive map on the
real quotients that intertwines their marked quotient maps. -/
theorem markedLinearShearDescends_iff_quotient_map {ι : Type*} [DecidableEq ι] (i j : ι)
    (Λ Γ : AddSubgroup (ι → ℤ)) (s : ℝ) :
    MarkedLinearShearDescends i j Λ Γ s ↔
      ∃ T : ((ι → ℝ) ⧸ markedRealPeriodLattice Λ) →+ ((ι → ℝ) ⧸ markedRealPeriodLattice Γ),
        ∀ x, T (QuotientAddGroup.mk' (markedRealPeriodLattice Λ) x) =
          QuotientAddGroup.mk' (markedRealPeriodLattice Γ) (markedLinearShear i j s x) := by
  constructor
  · intro h
    exact ⟨QuotientAddGroup.map _ _ _ h,fun _ => rfl⟩
  · rintro ⟨T,hT⟩ x hx
    change markedLinearShear i j s x ∈ markedRealPeriodLattice Γ
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' (markedRealPeriodLattice Γ) (markedLinearShear i j s x) = 0
    rw [← hT x]
    have hzero : QuotientAddGroup.mk' (markedRealPeriodLattice Λ) x = 0 :=
      (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [hzero,map_zero]

/-- Any descent from a finite marked period cover forces a rational shear
coefficient. The target need only be a subgroup of the marked integral lattice. -/
theorem not_irrational_of_markedLinearShearDescends {ι : Type*} [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (Λ Γ : AddSubgroup (ι → ℤ)) [Λ.FiniteIndex] {s : ℝ}
    (h : MarkedLinearShearDescends i j Λ Γ s) : ¬ Irrational s := by
  have hIndex : Λ.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  let p : ι → ℤ := Λ.index • Pi.single j 1
  have hp : p ∈ Λ := Λ.nsmul_index_mem (Pi.single j 1)
  obtain ⟨q,_,hq⟩ := (markedLinearShearDescends_iff_periods i j Λ Γ s).mp h p hp
  have he := congrFun hq i
  have hmul : s*(Λ.index : ℝ) = (q i : ℝ) := by
    simpa [markedLinearShear,markedPeriodVector,p,Pi.smul_apply,Pi.single_eq_of_ne hij,
      nsmul_eq_mul] using he.symm
  intro hs
  refine (irrational_iff_ne_rational s).mp hs (q i) (Λ.index : ℤ)
    (by exact_mod_cast hIndex) ?_
  apply (eq_div_iff (by exact_mod_cast hIndex)).mpr
  simpa only [Int.cast_natCast] using hmul

/-- The two-coordinate Jacobian has the same triangular marking as the
preliminary periodic shear. -/
def markedLinearShearMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1,s;0,1]

theorem markedLinearShearMatrix_mulVec (s : ℝ) (y : TransversePhase) :
    (markedLinearShearMatrix s).mulVec y = markedLinearShear 0 1 s y := by
  funext i
  fin_cases i <;> simp [markedLinearShearMatrix,markedLinearShear,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- The linear version of the marked transverse congruence changes the
mixed entry from `J` to `J+sF`. -/
theorem markedLinearShear_layeredTransverseMatrix (D J F : UnitAddCircle → ℝ) (s : ℝ)
    (y : TransverseCell) :
    markedLinearShearMatrix s * layeredTransverseMatrix D J F y * (markedLinearShearMatrix s).transpose =
      layeredTransverseMatrix (fun z => D z+2*s*J z+s^2*F z) (fun z => J z+s*F z) F y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,markedLinearShearMatrix,layeredTransverseMatrix,Fin.sum_univ_two] <;> ring

/-- The preliminary shear retains the same mean for the literal choice
of the constant mixed and last conductivities. -/
theorem layeredMeanSlope_literal (c : ℝ) :
    layeredMeanSlope (fun _ => c) (fun _ => 1) = c := by
  simp [layeredMeanSlope]

/-- The corresponding three-coordinate marked shear fixes the physical
axial and last coordinates. -/
def markedPhysicalShearMatrix (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0;0,1,s;0,0,1]

theorem markedPhysicalShearMatrix_mulVec (s : ℝ) (x : Phase) :
    (markedPhysicalShearMatrix s).mulVec x = markedLinearShear 1 2 s x := by
  funext i
  fin_cases i <;>
    simp [markedPhysicalShearMatrix,markedLinearShear,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three,Matrix.cons_val_two]

/-- The shear changes the physical mixed entry of the literal example to
`c+s` at every point. -/
theorem exampleField_markedLinearShear_mixed_entry (c s : ℝ) (N M : ℕ) (k : ℤ) (x : Cell) :
    (markedPhysicalShearMatrix s *
        Matrix.of (exampleField c N M k x) *
        (markedPhysicalShearMatrix s).transpose) 1 2 = c+s := by
  unfold exampleField
  simp [Matrix.mul_apply,markedPhysicalShearMatrix,Fin.sum_univ_three,Matrix.cons_val_two]
  change c+s*1 = c+s
  rw [mul_one]

/-- The irrational mixed entry of the literal tensor cannot be removed by
a marked linear shear on a finite period cover of the physical three-torus. -/
theorem exampleField_no_markedLinearShear_on_finitePeriodCover {c : ℝ} (hc : Irrational c)
    (N M : ℕ) (k : ℤ) (Λ Γ : AddSubgroup (Fin 3 → ℤ)) [Λ.FiniteIndex] :
    ¬ ∃ s : ℝ, MarkedLinearShearDescends (1 : Fin 3) 2 Λ Γ s ∧
      ∀ x, (markedPhysicalShearMatrix s *
        Matrix.of (exampleField c N M k x) *
        (markedPhysicalShearMatrix s).transpose) 1 2 = 0 := by
  rintro ⟨s,hDesc,hZero⟩
  have hMix := hZero (0 : Cell)
  rw [exampleField_markedLinearShear_mixed_entry] at hMix
  have hs : s = -c := by linarith only [hMix]
  exact not_irrational_of_markedLinearShearDescends (by decide) Λ Γ hDesc
    (hs.symm ▸ hc.neg)

/-- The same obstruction expressed directly using the quotient of the
physical coordinate space by a finite-index integral period lattice. -/
theorem exampleField_no_markedLinearShear_quotient_map {c : ℝ} (hc : Irrational c)
    (N M : ℕ) (k : ℤ) (Λ Γ : AddSubgroup (Fin 3 → ℤ)) [Λ.FiniteIndex] :
    ¬ ∃ (s : ℝ) (T : (Phase ⧸ markedRealPeriodLattice Λ) →+ (Phase ⧸ markedRealPeriodLattice Γ)),
      (∀ x, T (QuotientAddGroup.mk' (markedRealPeriodLattice Λ) x) =
        QuotientAddGroup.mk' (markedRealPeriodLattice Γ) (markedLinearShear 1 2 s x)) ∧
      ∀ x, (markedPhysicalShearMatrix s * Matrix.of (exampleField c N M k x) *
        (markedPhysicalShearMatrix s).transpose) 1 2 = 0 := by
  rintro ⟨s,T,hT,hZero⟩
  exact exampleField_no_markedLinearShear_on_finitePeriodCover hc N M k Λ Γ
    ⟨s,(markedLinearShearDescends_iff_quotient_map 1 2 Λ Γ s).mpr ⟨T,hT⟩,hZero⟩

end PeriodicAcoustic.Class45
