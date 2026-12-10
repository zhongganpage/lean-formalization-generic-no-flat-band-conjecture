import PeriodicAcoustic.MarkedCoordinates
import PeriodicAcoustic.BlochMultipliers
import Mathlib.Topology.Connected.TotallyDisconnected

/-! A finite torus return determines an integral period marking, including
the transverse winding of its Euclidean lift. -/

noncomputable section

open Set UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class11

/-- A time-one return of finite order makes the descended moving chart
periodic over its enlarged axial cell. -/
theorem movingChart_period_of_finite_return {Y : Type*} (Φ : ℝ → Y → Y) (R : Y → Y)
    (hStep : ∀ t y, Φ (t+1) y = Φ t (R y)) (m : ℕ) (hReturn : R^[m] = id) :
    ∀ t y, Φ (t+(m:ℝ)) y = Φ t y := by
  have h (q : ℕ) (t : ℝ) (y : Y) : Φ (t+(q:ℝ)) y = Φ t ((R^[q]) y) := by
    induction q generalizing y with
    | zero => simp
    | succ q ih =>
      rw [Nat.cast_succ, ← add_assoc, hStep, ih, Function.iterate_succ_apply]
  intro t y
  simpa only [hReturn, id_eq] using h m t y

/-- A return on the torus lifts to a single integral translation on
the cover. Smoothness is unnecessary for this winding calculation. -/
theorem lift_increment_of_torus_return (F : Phase → Phase) (hF : Continuous F)
    (p : Phase) (hReturn : ∀ x, torusProjection (F (p+x)) = torusProjection (F x)) :
    ∃ n : Index, ∀ x, F (p+x) = latticeEmbedding n + F x := by
  choose w hw using fun x => integer_translate_of_equal_projection (hReturn x)
  have hconst (i : Fin 3) : Continuous (fun x : Phase => w x i) := by
    apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    have he : (fun a : ℤ => (a:ℝ)) ∘ (fun x : Phase => w x i) =
        fun x => F (p+x) i-F x i := by
      funext x
      have hh := congrFun (hw x) i
      change F (p+x) i = (w x i : ℝ)+F x i at hh
      exact (eq_sub_iff_add_eq.mpr hh.symm)
    rw [he]
    exact ((continuous_apply i).comp (hF.comp (continuous_const.add continuous_id))).sub
      ((continuous_apply i).comp hF)
  refine ⟨w 0, fun x => ?_⟩
  have he : w x = w 0 := funext fun i =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace Phase) (hconst i)
  rw [← he]
  exact hw x

private theorem latticeEmbedding_single (j : Fin 3) :
    latticeEmbedding (Pi.single j (1 : ℤ)) = coordinateUnit j := by
  funext i
  by_cases hi : i = j <;> simp [latticeEmbedding,coordinateUnit,hi]

/-- Returns of all three unit directions give one integral marking
matrix for the descended smooth map. The axial column can carry
nonzero angular winding. -/
theorem exists_integral_marking_of_torus_returns (F : Phase → Phase) (hF : Continuous F)
    (hReturn : ∀ j x, torusProjection (F (coordinateUnit j+x)) = torusProjection (F x)) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℤ, ∀ n x,
      F (latticeEmbedding n+x) = (fun i j => (N i j : ℝ)) *ᵥ latticeEmbedding n+F x := by
  choose w hw using fun j => lift_increment_of_torus_return F hF (coordinateUnit j) (hReturn j)
  let N : Matrix (Fin 3) (Fin 3) ℤ := fun i j => w j i
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (N i j : ℝ)
  let P (n : Index) := ∀ x, F (latticeEmbedding n+x) = M *ᵥ latticeEmbedding n+F x
  let H : AddSubgroup Index :=
    { carrier := {n | P n}
      zero_mem' := by
        change P 0
        intro x
        simp
      add_mem' := by
        intro a b ha hb
        change P a at ha
        change P b at hb
        change P (a+b)
        intro x
        rw [map_add, add_assoc, ha, hb, Matrix.mulVec_add, add_assoc]
      neg_mem' := by
        intro a ha
        change P a at ha
        change P (-a)
        intro x
        have h := ha (latticeEmbedding (-a)+x)
        rw [← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add] at h
        calc
          _ = -(M *ᵥ latticeEmbedding a)+(M *ᵥ latticeEmbedding a+F (latticeEmbedding (-a)+x)) :=
            (neg_add_cancel_left _ _).symm
          _ = -(M *ᵥ latticeEmbedding a)+F x := by rw [← h]
          _ = _ := by rw [map_neg, Matrix.mulVec_neg] }
  have hBasis (j : Fin 3) : Pi.single j (1 : ℤ) ∈ H := by
    change P (Pi.single j (1 : ℤ))
    intro x
    rw [latticeEmbedding_single, hw j, show M *ᵥ coordinateUnit j = (fun i => M i j) from
      Matrix.mulVec_single_one M j]
    rfl
  refine ⟨N,fun n => ?_⟩
  have hDecompose : (∑ j : Fin 3, n j • Pi.single j (1 : ℤ)) = n := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have h : n ∈ H := by
    rw [← hDecompose]
    exact H.sum_mem fun j _ => H.zsmul_mem (hBasis j) (n j)
  exact h

/-- A normalized axial clock of period m and unchanged transverse
period directions have a marking of determinant m. The integral
winding in the axial column is unconstrained. -/
theorem exists_clockedCoverMarking (m : ℕ) (F : Phase → Phase) (hF : Continuous F)
    (hClock : ∀ x, F x 0 = (m : ℝ)*x 0)
    (hAngular : ∀ j : Fin 3, j ≠ 0 → ∀ x, F (coordinateUnit j+x) = coordinateUnit j+F x)
    (hReturn : ∀ x, torusProjection (F (coordinateUnit 0+x)) = torusProjection (F x)) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℤ,
      let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (N i j : ℝ)
      M.det = (m : ℝ) ∧ ∀ n x, F (latticeEmbedding n+x) = M *ᵥ latticeEmbedding n+F x := by
  have hAll (j : Fin 3) (x : Phase) :
      torusProjection (F (coordinateUnit j+x)) = torusProjection (F x) := by
    by_cases h : j = 0
    · simpa only [h] using hReturn x
    · rw [hAngular j h x, ← latticeEmbedding_single]
      exact torusProjection_lattice_add _ _
  obtain ⟨N,hN⟩ := exists_integral_marking_of_torus_returns F hF hAll
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (N i j : ℝ)
  refine ⟨N,?_,hN⟩
  change M.det = _
  have hColumn (j : Fin 3) : F (coordinateUnit j) = (fun i => M i j) + F 0 := by
    have h := hN (Pi.single j (1 : ℤ)) 0
    rw [latticeEmbedding_single, add_zero] at h
    exact h.trans (congrArg (fun x : Phase => x+F 0) (Matrix.mulVec_single_one M j))
  have hAxial : M 0 0 = (m : ℝ) := by
    have h := congrFun (hColumn 0) 0
    simpa only [Pi.add_apply, hClock, coordinateUnit, Pi.single_eq_same, mul_one,
      Pi.zero_apply, mul_zero, add_zero] using h.symm
  have hTrans (j : Fin 3) (hj : j ≠ 0) : (fun i => M i j) = coordinateUnit j := by
    have h := hAngular j hj 0
    rw [add_zero, hColumn j] at h
    exact add_right_cancel h
  have hEntry₁ (i : Fin 3) : M i 1 = coordinateUnit 1 i :=
    congrFun (hTrans 1 (by decide)) i
  have hEntry₂ (i : Fin 3) : M i 2 = coordinateUnit 2 i :=
    congrFun (hTrans 2 (by decide)) i
  norm_num [Matrix.det_fin_three, hAxial, hEntry₁, hEntry₂, coordinateUnit, Pi.single_apply]
  simp only [show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (0 : Fin 3) ≠ 2 by decide, ite_false, add_zero, sub_zero]


end PeriodicAcoustic.Class11
