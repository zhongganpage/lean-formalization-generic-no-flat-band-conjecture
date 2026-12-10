import PeriodicAcoustic.Class227IntegerMatrix
import Mathlib.Analysis.Matrix.PosDef

/-! Plain mixed-radix coordinates for arithmetic certificates on the Class 227 box. -/

open UnitAddTorus Matrix
open scoped ComplexConjugate ComplexOrder Matrix

namespace PeriodicAcoustic.Inertia.R159

open Class52

def class227GridIndex (i : Fin 1500) : Index :=
  ![((i.val / 100 : ℕ) : ℤ)-7, (((i.val % 100) / 10 : ℕ) : ℤ)-5, ((i.val % 10 : ℕ) : ℤ)-5]

def class227CoreSlot (r : class227Core) : Fin 1500 :=
  ⟨100*(r.val 0+7).toNat + 10*(r.val 1+5).toNat + (r.val 2+5).toNat,by
    have h := (mem_class227Core r.val).mp r.property
    obtain ⟨hn,hx,hz,_⟩ := h
    omega⟩

@[simp] theorem class227GridIndex_coreSlot (r : class227Core) : class227GridIndex (class227CoreSlot r) = r.val := by
  have h := (mem_class227Core r.val).mp r.property
  obtain ⟨hn,hx,hz,_⟩ := h
  funext j
  fin_cases j
  · change (((class227CoreSlot r).val / 100 : ℕ) : ℤ)-7 = r.val 0
    simp only [class227CoreSlot, Fin.val_mk]
    omega
  · change ((((class227CoreSlot r).val % 100) / 10 : ℕ) : ℤ)-5 = r.val 1
    simp only [class227CoreSlot, Fin.val_mk]
    omega
  · change (((class227CoreSlot r).val % 10 : ℕ) : ℤ)-5 = r.val 2
    simp only [class227CoreSlot, Fin.val_mk]
    omega

theorem class227CoreSlot_injective : Function.Injective class227CoreSlot := by
  intro r t h
  apply Subtype.ext
  simpa only [class227GridIndex_coreSlot] using congrArg class227GridIndex h

/-- Insert the four deleted modes as a decoupled positive diagonal block.
The active block is unchanged. -/
def class227GridIntegerMatrix (s : ℤ) : Matrix (Fin 1500) (Fin 1500) (ℤ × ℤ) :=
  fun i j =>
    let r := class227GridIndex i
    let t := class227GridIndex j
    if class227InCore r && class227InCore t then class227IntegerEntry s r t
    else if i=j then (64,0) else (0,0)

noncomputable def class227GridComplexMatrix (s : ℤ) : Matrix (Fin 1500) (Fin 1500) ℂ :=
  fun i j => complexOfGaussian (class227GridIntegerMatrix s i j)

theorem class227GridComplexMatrix_isHermitian (s : ℤ) :
    (class227GridComplexMatrix s).IsHermitian := by
  change (class227GridComplexMatrix s)ᴴ = class227GridComplexMatrix s
  ext i j
  change star (class227GridComplexMatrix s j i) = class227GridComplexMatrix s i j
  by_cases hi : class227InCore (class227GridIndex i) = true <;>
    by_cases hj : class227InCore (class227GridIndex j) = true
  · let r : class227Core := ⟨class227GridIndex i, (class227InCore_iff _).mp hi⟩
    let t : class227Core := ⟨class227GridIndex j, (class227InCore_iff _).mp hj⟩
    simp only [class227GridComplexMatrix,class227GridIntegerMatrix,hi,hj,Bool.and_self,ite_true]
    change star (complexOfGaussian (class227IntegerEntry s t r)) =
      complexOfGaussian (class227IntegerEntry s r t)
    rw [class227IntegerEntry_cast, class227IntegerEntry_cast, star_mul,
      (class227CoreMatrix_isHermitian s (104/25)).apply]
    ring_nf
    simp
  all_goals
    by_cases he : i = j
    · subst j
      simp_all [class227GridComplexMatrix,class227GridIntegerMatrix,complexOfGaussian] <;>
        apply Complex.ext <;> simp
    · simp_all [class227GridComplexMatrix,class227GridIntegerMatrix,complexOfGaussian,Ne.symm he]
      all_goals
        apply Complex.ext <;> simp

theorem class227GridIntegerMatrix_submatrix (s : ℤ) :
    (class227GridComplexMatrix s).submatrix class227CoreSlot class227CoreSlot =
      (1250 : ℂ) • class227CoreMatrix s (104/25) := by
  ext r t
  have hr := (class227InCore_iff r.val).mpr r.property
  have ht := (class227InCore_iff t.val).mpr t.property
  simpa only [Matrix.submatrix_apply,class227GridComplexMatrix,class227GridIntegerMatrix,
    class227GridIndex_coreSlot,hr,ht,Bool.and_self,ite_true,Matrix.smul_apply,smul_eq_mul]
    using class227IntegerEntry_cast s r t

theorem class227CoreMatrix_posDef_of_grid (s : ℤ)
    (h : (class227GridComplexMatrix s).PosDef) :
    (class227CoreMatrix s (104/25)).PosDef := by
  have hScaled := h.submatrix class227CoreSlot_injective
  rw [class227GridIntegerMatrix_submatrix] at hScaled
  have ht : (0 : ℂ) < (1250 : ℂ)⁻¹ := by norm_num [Complex.lt_def]
  have hh := hScaled.smul ht
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (1250:ℂ) ≠ 0), one_smul] at hh
  exact hh

end PeriodicAcoustic.Inertia.R159
