import PeriodicAcoustic.Class39TransverseCover
import PeriodicAcoustic.TrigTensor

/-! Finite character expansions survive transverse repetition. In
particular the physical independent diagonal examples still have a finite
Fourier tensor at every positive integer repetition. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class39

open Class43

/-- An actual finite character expansion on the physical torus. -/
def HasFiniteCharacterExpansion {d : Type*} [Fintype d] (f : UnitAddTorus d → ℂ) : Prop :=
  ∃ (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ), ∀ x, f x = ∑ n ∈ S, a n * mFourier n x

/-- Pull back a finite expansion through a map of characters. -/
theorem HasFiniteCharacterExpansion.pullback {d e : Type*} [Fintype d] [Fintype e]
    {f : UnitAddTorus d → ℂ} (hf : HasFiniteCharacterExpansion f)
    (F : UnitAddTorus e → UnitAddTorus d) (J : (d → ℤ) ↪ (e → ℤ))
    (hJ : ∀ n x, mFourier n (F x) = mFourier (J n) x) : HasFiniteCharacterExpansion (f ∘ F) := by
  classical
  obtain ⟨S,a,ha⟩ := hf
  let b := a ∘ Function.invFun J
  refine ⟨S.map J,b,fun x => ?_⟩
  rw [Function.comp_apply,ha,Finset.sum_map]
  exact Finset.sum_congr rfl fun n _ => by
    rw [hJ,show b (J n) = a n from congrArg a (Function.leftInverse_invFun J.injective n)]

theorem HasFiniteCharacterExpansion.const_mul {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : HasFiniteCharacterExpansion f) (c : ℂ) : HasFiniteCharacterExpansion (fun x => c * f x) := by
  obtain ⟨S,a,ha⟩ := hf
  refine ⟨S,fun n => c * a n,fun x => ?_⟩
  change c * f x = _
  rw [ha,Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => (mul_assoc _ _ _).symm

theorem finiteCharacterExpansion_const {d : Type*} [Fintype d] (c : ℂ) :
    HasFiniteCharacterExpansion (fun _ : UnitAddTorus d => c) := by
  classical
  exact ⟨{0},fun _ => c,fun x => by simp [mFourier_zero]⟩

private def repeatedIndex (j : ℕ) (n : Index) : Index :=
  ![n 0,(j : ℤ) * n 1,(j : ℤ) * n 2]

private theorem repeatedIndex_injective {j : ℕ} (hj : 0 < j) : Function.Injective (repeatedIndex j) := by
  intro n m h
  have hjz : (j : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact mul_left_cancel₀ hjz (congrFun h 1)
  · exact mul_left_cancel₀ hjz (congrFun h 2)

private theorem fourier_mul_index_nsmul (j : ℕ) (n : ℤ) (x : UnitAddCircle) :
    fourier n (j • x) = fourier ((j : ℤ) * n) x := by
  rw [fourier_apply,fourier_apply,mul_comm (j : ℤ),mul_smul,natCast_zsmul]

theorem mFourier_transverseCoverCell (j : ℕ) (n : Index) (x : Cell) :
    mFourier n (transverseCoverCell j x) = mFourier (repeatedIndex j n) x := by
  simp only [mFourier,ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  fin_cases i
  · rfl
  · exact fourier_mul_index_nsmul j (n 1) (x 1)
  · exact fourier_mul_index_nsmul j (n 2) (x 2)

theorem HasFiniteCharacterExpansion.transverseCoverCell {f : Cell → ℂ}
    (hf : HasFiniteCharacterExpansion f) {j : ℕ} (hj : 0 < j) :
    HasFiniteCharacterExpansion (f ∘ Class39.transverseCoverCell j) :=
  hf.pullback _ ⟨repeatedIndex j,repeatedIndex_injective hj⟩ (mFourier_transverseCoverCell j)

theorem HasFiniteCharacterExpansion.transversePoint {f : TransverseCell → ℂ}
    (hf : HasFiniteCharacterExpansion f) : HasFiniteCharacterExpansion (f ∘ Class43.transversePoint) := by
  let J : TransverseIndex ↪ Index := ⟨fun n => Fin.cases 0 n, fun n m h => by
    funext i
    simpa only [Fin.cases_succ] using congrFun h i.succ⟩
  refine hf.pullback _ J fun n x => ?_
  change mFourier n (Class43.transversePoint x) = mFourier (Fin.cases 0 n) x
  rw [mFourier,mFourier]
  simp only [ContinuousMap.coe_mk,Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ,
    fourier_zero,one_mul,Class43.transversePoint]

theorem HasFiniteCharacterExpansion.coordinate {f : UnitAddCircle → ℂ}
    (hf : HasFiniteCharacterExpansion (fun x : UnitAddTorus (Fin 1) => f (x 0))) (i : Fin 2) :
    HasFiniteCharacterExpansion (fun y : TransverseCell => f (y i)) := by
  let J : (Fin 1 → ℤ) ↪ TransverseIndex :=
    ⟨fun n => Pi.single i (n 0), fun n m h => by
      have he := congrFun h i
      change (Pi.single i (n 0) : TransverseIndex) i = (Pi.single i (m 0) : TransverseIndex) i at he
      rw [Pi.single_eq_same,Pi.single_eq_same] at he
      funext j
      exact Fin.eq_zero j ▸ he⟩
  have h := hf.pullback (fun y : TransverseCell => fun _ => y i) J (fun n y => by
    fin_cases i <;> simp [J,mFourier,Fin.prod_univ_two,Pi.single_apply])
  exact h

/-- Entrywise finite Fourier structure of the repeated physical block
diagonal tensor. The axial and transverse frequency sets can be unrelated. -/
theorem finiteCharacterExpansion_stationaryRepetition (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : HasFiniteCharacterExpansion (fun x => (α x : ℂ)))
    (hG : ∀ i j, HasFiniteCharacterExpansion (fun y => (G y i j : ℂ))) {r : ℕ} (hr : 0 < r)
    (i j : Fin 3) :
    HasFiniteCharacterExpansion (fun x => (stationaryField (α ∘ transverseCoverCell r) G 0 x i j : ℂ)) := by
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [stationaryField,horizontalLift,Function.comp_def] using hα.transverseCoverCell hr
    · simpa [stationaryField,horizontalLift] using (finiteCharacterExpansion_const (d := Fin 3) 0)
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [stationaryField,horizontalLift] using (finiteCharacterExpansion_const (d := Fin 3) 0)
    · simpa [stationaryField,horizontalLift,ite_mul,mul_ite,Function.comp_def] using (hG i j).transversePoint

/-- In the separated diagonal family, each independent one-dimensional
coefficient may have any finite Fourier support and any fixed scale. -/
theorem finiteCharacterExpansion_independentRepetition (α : Cell → ℝ)
    (a : Fin 2 → UnitAddCircle → ℝ) (c : ℝ)
    (hα : HasFiniteCharacterExpansion (fun x => (α x : ℂ)))
    (ha : ∀ i, HasFiniteCharacterExpansion (fun x : UnitAddTorus (Fin 1) => (a i (x 0) : ℂ)))
    {r : ℕ} (hr : 0 < r) (i j : Fin 3) :
    HasFiniteCharacterExpansion (fun x => (stationaryField (α ∘ transverseCoverCell r)
      (fun y => Matrix.diagonal (fun i => c * a i (y i))) 0 x i j : ℂ)) := by
  apply finiteCharacterExpansion_stationaryRepetition _ _ hα _ hr i j
  intro p q
  by_cases hpq : p = q
  · subst q
    have hcoord := HasFiniteCharacterExpansion.coordinate (f := fun t => (a p t : ℂ)) (ha p) p
    simpa only [Matrix.diagonal_apply_eq,Complex.ofReal_mul] using hcoord.const_mul (c : ℂ)
  · simpa only [Matrix.diagonal_apply_ne _ hpq,Complex.ofReal_zero] using
      (finiteCharacterExpansion_const (d := Fin 2) 0)

end PeriodicAcoustic.Class39
