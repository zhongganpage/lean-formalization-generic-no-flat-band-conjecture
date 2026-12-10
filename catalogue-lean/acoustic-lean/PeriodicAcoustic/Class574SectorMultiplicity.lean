import PeriodicAcoustic.Class574QuarterScrewFloor
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The distinct screw characters and the multiplicity consequence of
sector persistence from Class 574. -/

noncomputable section

namespace PeriodicAcoustic.Class574

def screwSectorCharacter (q : ℕ) (s : ℝ) (l : Fin q) : ℂ :=
  Complex.exp ((((s + 2 * Real.pi * (l.val : ℝ)) / (q : ℝ) : ℝ) : ℂ) * Complex.I)

theorem screwSectorCharacter_injective (q : ℕ) (s : ℝ) :
    Function.Injective (screwSectorCharacter q s) := by
  intro i j hij
  have hiq : i.val < q := i.isLt
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
  have h := congrArg Complex.im hm
  norm_num [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,Complex.intCast_re,Complex.intCast_im] at h
  have hs : (i.val : ℝ) - (j.val : ℝ) = (m : ℝ) * (q : ℝ) := by
    have h' := congrArg (fun x : ℝ => x * (q : ℝ)) h
    simp only [add_mul, div_mul_cancel₀ _ hq.ne'] at h'
    have hprod : (2 * Real.pi) * ((i.val : ℝ) - (j.val : ℝ) - (m : ℝ) * (q : ℝ)) = 0 := by
      linear_combination h'
    have hzero := (mul_eq_zero.mp hprod).resolve_left (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact sub_eq_zero.mp hzero
  have hi : (i.val : ℝ) < (q : ℝ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < (q : ℝ) := by exact_mod_cast j.isLt
  have hneg : (-1 : ℝ) * (q : ℝ) < (m : ℝ) * (q : ℝ) := by
    rw [← hs]
    linarith only [hj,show 0 ≤ (i.val : ℝ) by positivity]
  have hpos : (m : ℝ) * (q : ℝ) < 1 * (q : ℝ) := by
    rw [← hs]
    linarith only [hi,show 0 ≤ (j.val : ℝ) by positivity]
  have hmneg : (-1 : ℤ) < m := by exact_mod_cast (lt_of_mul_lt_mul_right hneg hq.le)
  have hmpos : m < (1 : ℤ) := by exact_mod_cast (lt_of_mul_lt_mul_right hpos hq.le)
  have hmzero : m = 0 := by omega
  rw [hmzero,Int.cast_zero,zero_mul] at hs
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp hs

theorem screwSectorCharacter_pow (q : ℕ) (s : ℝ) (l : Fin q) :
    (screwSectorCharacter q s l)^q = Complex.exp ((s : ℂ) * Complex.I) := by
  have hl := l.isLt
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [screwSectorCharacter, ← Complex.exp_nat_mul]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(l.val : ℤ), ?_⟩
  rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_comm (q : ℝ),
    div_mul_cancel₀ _ hq]
  push_cast
  ring

def nextScrewSector {q : ℕ} (l : Fin q) : Fin q :=
  ⟨(l.val + 1) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt l.isLt)⟩

/-- Increasing the axial phase by a full period advances the character
by one sector, including the wrap from the last sector to the first. -/
theorem screwSectorCharacter_axialShift (q : ℕ) (s : ℝ) (l : Fin q) :
    screwSectorCharacter q (s + 2*Real.pi) l = screwSectorCharacter q s (nextScrewSector l) := by
  have hl := l.isLt
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  by_cases hnext : l.val + 1 < q
  · simp only [screwSectorCharacter,nextScrewSector,Nat.mod_eq_of_lt hnext,Nat.cast_add,Nat.cast_one]
    congr 3
    ring
  · have he : l.val + 1 = q := by omega
    have hcast : (l.val : ℝ) + 1 = (q : ℝ) := by exact_mod_cast he
    unfold screwSectorCharacter
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨1,?_⟩
    simp only [nextScrewSector,he,Nat.mod_self,Nat.cast_zero,mul_zero,add_zero,Int.cast_one,one_mul]
    have hadd : (s+2*Real.pi+2*Real.pi*(l.val : ℝ))/(q : ℝ) =
        s/(q : ℝ)+2*Real.pi := by
      field_simp [hq]
      linear_combination (2 * Real.pi) * hcast
    rw [hadd]
    push_cast
    ring

/-- One state of each screw character forces multiplicity at least q in
the fibre eigenspace on which the screw action acts. -/
theorem screwSector_finrank_ge {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (q : ℕ) (s : ℝ) (T : Module.End ℂ V)
    (hsector : ∀ l : Fin q, ∃ u, u ≠ 0 ∧ T u = screwSectorCharacter q s l • u) :
    q ≤ Module.finrank ℂ V := by
  choose u hne hTu using hsector
  have hEigen (l : Fin q) : T.HasEigenvector (screwSectorCharacter q s l) (u l) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (hTu l), hne l⟩
  have hi := T.eigenvectors_linearIndependent' (screwSectorCharacter q s)
    (screwSectorCharacter_injective q s) u hEigen
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

/-- Combine analytic persistence and cyclic permutation of the sectors
with the linear independence of vectors in distinct screw characters. -/
theorem screwSector_finrank_ge_of_cyclic_cover (q : ℕ) (V : ℝ → Type*)
    [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)] [∀ s, Module.Finite ℂ (V s)]
    (T : ∀ s, Module.End ℂ (V s)) (σ : Fin q → Fin q)
    (htransitive : ∀ i j, ∃ n : ℕ, (σ^[n]) i = j) (period : ℝ) (present : Fin q → Set ℝ)
    (hdiscrete : ∀ i, (present i).Countable ∨ ∀ s, s ∈ present i)
    (hcover : ∀ s, ∃ i, s ∈ present i)
    (hcycle : ∀ i s, s ∈ present i ↔ s+period ∈ present (σ i))
    (hsector : ∀ i s, s ∈ present i → ∃ u : V s, u ≠ 0 ∧ T s u = screwSectorCharacter q s i • u) :
    ∀ s, q ≤ Module.finrank ℂ (V s) := by
  intro s
  apply screwSector_finrank_ge q s (T s)
  intro i
  exact hsector i s (allSectors_present_of_cyclic_cover σ htransitive period present
    hdiscrete hcover hcycle i s)

end PeriodicAcoustic.Class574
