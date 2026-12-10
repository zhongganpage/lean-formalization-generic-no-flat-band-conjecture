import PeriodicAcoustic.LowEnergyContrast
import PeriodicAcoustic.AxialContrastJoinFour
import PeriodicAcoustic.ContrastFixedJoins
import PeriodicAcoustic.ContrastJoin22
import PeriodicAcoustic.ContrastJoinSix

/-! Assemble the touching low-energy intervals by filling their single
joining energies with the physical endpoint theorems. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic

/-- The contrast table with its verified equality joins. The two indicated
rows use strict contrast. -/
theorem noFlatOn_lowEnergyContrast (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (i : Fin 11) (hi : b ≤ (lowEnergyStrictContrast i : ℝ)*a)
    (hstrict : i = 2 ∨ i = 3 → b < (lowEnergyStrictContrast i : ℝ)*a) :
    NoFlatOn A (Ico 0 (a*Real.pi^2*(lowEnergyContrastEndpoint i : ℝ))) := by
  refine noFlatOn_lowEnergyContrast_of_join A hA hsym ha hb hell hupper i hi ?_
  intro hEq
  have hratio : (0 : ℝ) < (lowEnergyStrictContrast i : ℝ) := by
    fin_cases i <;> norm_num [lowEnergyStrictContrast]
  have hbpos : 0 < b := by rw [hEq]; exact mul_pos hratio ha
  fin_cases i <;> norm_num [lowEnergyStrictContrast,lowEnergyContrastJoinLevel] at hEq hstrict ⊢
  · have hu := not_flat_fourfold_contrast_join A hA hsym ha hell
      (fun x z => by rw [← hEq]; exact hupper x z)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hu
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrast_join_5 A hA hsym ha hbpos hell hupper (by linarith only [hEq])
  · exact ((not_lt_of_ge hEq.ge) (hstrict (Or.inl rfl))).elim
  · exact ((not_lt_of_ge hEq.ge) (hstrict (Or.inr rfl))).elim
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrast_join_12 A hA hsym ha hbpos hell hupper (by linarith only [hEq])
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrast_join_13 A hA hsym ha hbpos hell hupper (by linarith only [hEq])
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrast_join_14 A hA hsym ha hbpos hell hupper (by linarith only [hEq])
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrast_join_19 A hA hsym ha hbpos hell hupper (by linarith only [hEq])
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrast_join_20 A hA hsym ha hbpos hell hupper (by linarith only [hEq])
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrast_join_21 A hA hsym ha hbpos hell hupper (by linarith only [hEq])
  · simpa only [mul_comm,mul_left_comm,mul_assoc] using
      not_flat_contrastJoin_22 A hA hsym ha hbpos hell hupper (by linarith only [hEq])

/-- At contrast at most five halves, the original open right endpoint
`6aπ²` is valid, including the formerly touching level `5aπ²`. -/
theorem noFlatOn_lowEnergy_fiveHalvesContrast (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (hi : b ≤ (5/2 : ℝ)*a) :
    NoFlatOn A (Ico 0 (6*a*Real.pi^2)) := by
  have hr : (lowEnergyStrictContrast 1 : ℝ) = 5/2 := by norm_num [lowEnergyStrictContrast]
  have hi' : b ≤ (lowEnergyStrictContrast 1 : ℝ)*a := by simpa only [hr] using hi
  have h := noFlatOn_lowEnergyContrast_of_join A hA hsym ha hb hell hupper 1 hi'
  rw [hr] at h
  have hj : b = (5/2 : ℝ)*a → ¬ Flat A (a*Real.pi^2*(lowEnergyContrastJoinLevel 1 : ℝ)) := by
    intro he
    have hp : 0 < b := by rw [he]; positivity
    have h' := not_flat_contrast_join_5 A hA hsym ha hp hell hupper (by linarith only [he])
    norm_num [lowEnergyContrastJoinLevel]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using h'
  have hw := h hj
  norm_num [lowEnergyContrastEndpoint] at hw
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hw

/-- The combined eleven-row table from the first-shell and higher-shell
comparisons. Only the row at contrast `11/8` uses strict contrast. -/
theorem noFlatOn_lowEnergyContrast_with_twofold_join (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (i : Fin 11) (hi : b ≤ (lowEnergyStrictContrast i : ℝ)*a)
    (hstrict : i = 3 → b < (lowEnergyStrictContrast i : ℝ)*a) :
    NoFlatOn A (Ico 0 (a*Real.pi^2*(lowEnergyContrastEndpoint i : ℝ))) := by
  by_cases h : i = 2
  · subst i
    have hr : (lowEnergyStrictContrast 2 : ℝ) = 2 := by
      exact_mod_cast (show lowEnergyStrictContrast 2 = 2 by decide)
    have hend : lowEnergyContrastEndpoint 2 = 11 := by decide
    have hwindow := noFlatOn_lowEnergy_twofoldContrast A hA hsym ha hb hell hupper (hr ▸ hi)
    simpa only [hend,Int.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using hwindow
  · exact noFlatOn_lowEnergyContrast A hA hsym ha hb hell hupper i hi
      (fun he => he.elim (fun he' => (h he').elim) hstrict)

/-- The row in the eleven-row low-energy table corresponding to a row
of the eight-row higher-shell table. -/
def higherShellContrastRow (i : Fin 8) : Fin 11 :=
  ⟨i.val+3,by have := i.isLt; omega⟩

/-- The complete higher-shell contrast table. The first row is strict
and every other row includes the stated contrast equality. -/
theorem noFlatOn_higherShellContrast (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (i : Fin 8) (hi : b ≤ (lowEnergyStrictContrast (higherShellContrastRow i) : ℝ)*a)
    (hfirst : i = 0 → b < (lowEnergyStrictContrast (higherShellContrastRow i) : ℝ)*a) :
    NoFlatOn A (Ico 0 (a*Real.pi^2*(lowEnergyContrastEndpoint (higherShellContrastRow i) : ℝ))) := by
  refine noFlatOn_lowEnergyContrast A hA hsym ha hb hell hupper (higherShellContrastRow i) hi ?_
  rintro (h|h)
  · have hval := congrArg Fin.val h
    change i.val+3 = 2 at hval
    omega
  · apply hfirst
    apply Fin.ext
    have hval := congrArg Fin.val h
    change i.val+3 = 3 at hval
    omega

end PeriodicAcoustic
