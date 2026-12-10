import PeriodicAcoustic.PackedGramResidual
import Mathlib.Logic.Equiv.Fin.Basic

/-! Pack an entire rectangular Gram block by a product of two packed columns. -/

open scoped BigOperators

namespace PeriodicAcoustic.GaussianGramResidual

variable {r s m : ℕ}

def rectangularPack (B : ℤ) (f : Fin r → Fin s → ℤ) : ℤ :=
  ∑ i, ∑ j, f i j * B^(s*i.val + j.val)

/-- The rectangular exponent is the single digit index of the ordinary
row-major packing, so all existing digit bounds and decoder results apply. -/
theorem rectangularPack_eq_signedHorner (B : ℤ) (f : Fin r → Fin s → ℤ) :
    rectangularPack B f = signedHornerPackFin B (fun k : Fin (r*s) =>
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  rw [signedHornerPackFin_eq_sum]
  let e : Fin r × Fin s ≃ Fin (r*s) := finProdFinEquiv
  let g (k : Fin (r*s)) := f (e.symm k).1 (e.symm k).2 * B^k.val
  change rectangularPack B f = ∑ k, g k
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  simp only [rectangularPack, g, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f i j * B^(s*i.val+j.val) = f i j * B^(j.val+s*i.val)
  rw [Nat.add_comm]

theorem rectangularPack_outer (B : ℤ) (u : Fin r → ℤ) (v : Fin s → ℤ) :
    rectangularPack B (fun i j => u i * v j) =
      signedHornerPackFin (B^s) u * signedHornerPackFin B v := by
  rw [signedHornerPackFin_eq_sum, signedHornerPackFin_eq_sum, Finset.sum_mul]
  simp only [rectangularPack, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, pow_mul]
  ring

private theorem rectangularPack_add (B : ℤ) (f g : Fin r → Fin s → ℤ) :
    rectangularPack B (fun i j => f i j + g i j) = rectangularPack B f + rectangularPack B g := by
  simp only [rectangularPack, add_mul, Finset.sum_add_distrib]

private theorem rectangularPack_sub (B : ℤ) (f g : Fin r → Fin s → ℤ) :
    rectangularPack B (fun i j => f i j - g i j) = rectangularPack B f - rectangularPack B g := by
  simp only [rectangularPack, sub_mul, Finset.sum_sub_distrib]

private theorem rectangularPack_sum (B : ℤ) (f : Fin m → Fin r → Fin s → ℤ) :
    rectangularPack B (fun i j => ∑ k, f k i j) = ∑ k, rectangularPack B (f k) := by
  simp only [rectangularPack, Finset.sum_mul]
  calc
    (∑ i : Fin r, ∑ j : Fin s, ∑ k : Fin m, f k i j * B^(s*i.val + j.val)) =
      ∑ i : Fin r, ∑ k : Fin m, ∑ j : Fin s, f k i j * B^(s*i.val + j.val) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

def gaussianGramBlock (L : Fin r → Fin m → ℤ × ℤ) (R : Fin s → Fin m → ℤ × ℤ)
    (i : Fin r) (j : Fin s) : ℤ × ℤ :=
  (∑ k, ((L i k).1*(R j k).1 + (L i k).2*(R j k).2),
    ∑ k, ((L i k).2*(R j k).1 - (L i k).1*(R j k).2))

/-- Four short integer products per active factor column give the real
and imaginary packed Gram block. The column packs can be cached. -/
theorem rectangularPack_gaussianGramBlock (B : ℤ)
    (L : Fin r → Fin m → ℤ × ℤ) (R : Fin s → Fin m → ℤ × ℤ)
    (lpack rpack : Fin m → ℤ × ℤ)
    (hL : ∀ k, (signedHornerPackFin (B^s) (fun i => (L i k).1),
      signedHornerPackFin (B^s) (fun i => (L i k).2)) = lpack k)
    (hR : ∀ k, (signedHornerPackFin B (fun j => (R j k).1),
      signedHornerPackFin B (fun j => (R j k).2)) = rpack k) :
    (rectangularPack B (fun i j => (gaussianGramBlock L R i j).1),
      rectangularPack B (fun i j => (gaussianGramBlock L R i j).2)) =
    (∑ k, ((lpack k).1*(rpack k).1 + (lpack k).2*(rpack k).2),
      ∑ k, ((lpack k).2*(rpack k).1 - (lpack k).1*(rpack k).2)) := by
  have hL₁ k := congrArg Prod.fst (hL k)
  have hL₂ k := congrArg Prod.snd (hL k)
  have hR₁ k := congrArg Prod.fst (hR k)
  have hR₂ k := congrArg Prod.snd (hR k)
  dsimp only at hL₁ hL₂ hR₁ hR₂
  apply Prod.ext
  · simp only [gaussianGramBlock, rectangularPack_sum, rectangularPack_add, rectangularPack_outer,
      hL₁, hL₂, hR₁, hR₂]
  · simp only [gaussianGramBlock, rectangularPack_sum, rectangularPack_sub, rectangularPack_outer,
      hL₁, hL₂, hR₁, hR₂]


end PeriodicAcoustic.GaussianGramResidual
