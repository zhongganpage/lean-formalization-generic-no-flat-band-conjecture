import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal finite Fourier coefficients in the two physical coordinates. -/

noncomputable section

namespace PeriodicAcoustic.Remark030

abbrev Position := ℝ × ℝ
abbrev Lattice := ℤ × ℤ

def character (n : Lattice) (p : Position) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi : ℝ) *
    ((n.1 : ℂ) * p.1 + (n.2 : ℂ) * p.2))

theorem character_add (m n : Lattice) : character (m+n) = character m * character n := by
  funext p
  change character (m+n) p = character m p * character n p
  unfold character
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

def characterMonoid : Submonoid (Position → ℂ) where
  carrier := Set.range character
  one_mem' := ⟨0, by funext p; simp [character]⟩
  mul_mem' := by
    rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n, character_add m n⟩

def trigonometricAlgebra : Subalgebra ℂ (Position → ℂ) :=
  Algebra.adjoin ℂ (characterMonoid : Set (Position → ℂ))

theorem character_mem (n : Lattice) : character n ∈ trigonometricAlgebra :=
  Algebra.subset_adjoin ⟨n,rfl⟩

theorem trigonometricAlgebra_expansion (f : Position → ℂ) (hf : f ∈ trigonometricAlgebra) :
    ∃ c : Lattice →₀ ℂ, ∀ p, f p = ∑ n ∈ c.support, c n * character n p := by
  have hs : f ∈ Submodule.span ℂ (Set.range character) := by
    change f ∈ (Algebra.adjoin ℂ (characterMonoid : Set (Position → ℂ))).toSubmodule at hf
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  refine ⟨c,fun p => ?_⟩
  have he := congrFun hc p
  simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he.symm

private theorem sine_half_exponent (t : ℝ) :
    (Real.sin t : ℂ) =
      (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * t) - Complex.exp (Complex.I * (-t : ℝ))) := by
  have h : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I,
    Complex.ofReal_sin]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  field_simp
  ring

private theorem cosine_half_exponent (t : ℝ) :
    (Real.cos t : ℂ) =
      (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * t) + Complex.exp (Complex.I * (-t : ℝ))) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I]
  push_cast
  simp only [Complex.sin_neg, Complex.cos_neg]
  ring

theorem trigonometricAlgebra_sin_first :
    (fun p : Position => (Real.sin (2 * Real.pi * p.1) : ℂ)) ∈ trigonometricAlgebra := by
  have he : (fun p : Position => (Real.sin (2 * Real.pi * p.1) : ℂ)) =
      (2 * Complex.I)⁻¹ • (character (1,0) - character (-1,0)) := by
    funext p
    rw [sine_half_exponent]
    simp [character]
    congr 1 <;> ring_nf
  rw [he]
  exact trigonometricAlgebra.smul_mem
    (trigonometricAlgebra.sub_mem (character_mem _) (character_mem _)) _

theorem trigonometricAlgebra_cos_first :
    (fun p : Position => (Real.cos (2 * Real.pi * p.1) : ℂ)) ∈ trigonometricAlgebra := by
  have he : (fun p : Position => (Real.cos (2 * Real.pi * p.1) : ℂ)) =
      (2 : ℂ)⁻¹ • (character (1,0) + character (-1,0)) := by
    funext p
    rw [cosine_half_exponent]
    simp [character]
    congr 1 <;> ring_nf
  rw [he]
  exact trigonometricAlgebra.smul_mem
    (trigonometricAlgebra.add_mem (character_mem _) (character_mem _)) _

theorem trigonometricAlgebra_sin_second :
    (fun p : Position => (Real.sin (2 * Real.pi * p.2) : ℂ)) ∈ trigonometricAlgebra := by
  have he : (fun p : Position => (Real.sin (2 * Real.pi * p.2) : ℂ)) =
      (2 * Complex.I)⁻¹ • (character (0,1) - character (0,-1)) := by
    funext p
    rw [sine_half_exponent]
    simp [character]
    congr 1 <;> ring_nf
  rw [he]
  exact trigonometricAlgebra.smul_mem
    (trigonometricAlgebra.sub_mem (character_mem _) (character_mem _)) _

theorem trigonometricAlgebra_cos_second :
    (fun p : Position => (Real.cos (2 * Real.pi * p.2) : ℂ)) ∈ trigonometricAlgebra := by
  have he : (fun p : Position => (Real.cos (2 * Real.pi * p.2) : ℂ)) =
      (2 : ℂ)⁻¹ • (character (0,1) + character (0,-1)) := by
    funext p
    rw [cosine_half_exponent]
    simp [character]
    congr 1 <;> ring_nf
  rw [he]
  exact trigonometricAlgebra.smul_mem
    (trigonometricAlgebra.add_mem (character_mem _) (character_mem _)) _

/-- Absolute coordinate slices, through the given point at its coordinate. -/
def coordinateSlice (j : Fin 2) (p : Position) (t : ℝ) : Position :=
  if j = 0 then (t,p.2) else (p.1,t)

def coordinateValue (j : Fin 2) (p : Position) : ℝ :=
  if j = 0 then p.1 else p.2

def coordinateRate (j : Fin 2) (n : Lattice) : ℂ :=
  Complex.I * (2 * Real.pi : ℝ) * (if j = 0 then (n.1 : ℂ) else n.2)

theorem character_hasCoordinateDerivative (j : Fin 2) (n : Lattice) (p : Position) :
    HasDerivAt (fun t => character n (coordinateSlice j p t))
      (coordinateRate j n * character n p) (coordinateValue j p) := by
  have hc (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    have h := (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    change HasDerivAt (fun x : ℝ => (x : ℂ)) ((1 : ℝ) : ℂ) t at h
    simpa only [Complex.ofReal_one] using h
  fin_cases j
  · have h := (((hc p.1).const_mul (n.1 : ℂ)).add_const ((n.2 : ℂ)*p.2)).const_mul
      (Complex.I*(2*Real.pi : ℝ))
    convert h.cexp using 1 <;>
      simp [character, coordinateSlice, coordinateValue, coordinateRate, mul_comm]
  · have h := (((hc p.2).const_mul (n.2 : ℂ)).const_add ((n.1 : ℂ)*p.1)).const_mul
      (Complex.I*(2*Real.pi : ℝ))
    convert h.cexp using 1 <;>
      simp [character, coordinateSlice, coordinateValue, coordinateRate, mul_comm]

theorem trigonometricAlgebra_coordinateDerivative (j : Fin 2) (f : Position → ℂ)
    (hf : f ∈ trigonometricAlgebra) :
    (fun p => deriv (fun t => f (coordinateSlice j p t)) (coordinateValue j p)) ∈
      trigonometricAlgebra := by
  obtain ⟨c,hc⟩ := trigonometricAlgebra_expansion f hf
  let g : Position → ℂ := ∑ n ∈ c.support, (c n * coordinateRate j n) • character n
  have hg : g ∈ trigonometricAlgebra := trigonometricAlgebra.sum_mem fun n _ =>
    trigonometricAlgebra.smul_mem (character_mem n) _
  have he : (fun p => deriv (fun t => f (coordinateSlice j p t)) (coordinateValue j p)) = g := by
    funext p
    have H := HasDerivAt.fun_sum (u := c.support) fun n _ =>
      (character_hasCoordinateDerivative j n p).const_mul (c n)
    have heq : (fun t => f (coordinateSlice j p t)) =
        fun t => ∑ n ∈ c.support, c n * character n (coordinateSlice j p t) :=
      funext fun t => hc _
    rw [heq,H.deriv]
    simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rwa [he]

end PeriodicAcoustic.Remark030
