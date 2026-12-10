import Mathlib.Algebra.QuadraticAlgebra.Basic
import PeriodicAcoustic.ComplexFourierBandwidth
import PeriodicAcoustic.SharpComplexFourierWeight
import PeriodicAcoustic.RationalWeightedGram

/-! Exact rational coefficients for the complex Fourier pencil, in units
of `2π` for phase and `4π²` for energy. -/

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
open MeasureTheory UnitAddTorus

namespace PeriodicAcoustic

noncomputable section

attribute [local instance] circleHaarMeasureSpace

/-- The Gaussian rationals with their computable ring operations. -/
abbrev GaussianRat := QuadraticAlgebra ℚ (-1) 0

namespace GaussianRat

/-- Interpret a pair of rationals as a complex scalar. -/
def toComplex : GaussianRat →+* ℂ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := -1) (b := 0) ⟨Complex.I, by
    simp [Algebra.smul_def, Complex.I_mul_I]⟩).toRingHom

theorem toComplex_eq (x : GaussianRat) : toComplex x = ⟨(x.re : ℝ), (x.im : ℝ)⟩ := by
  apply Complex.ext <;>
    simp [toComplex, QuadraticAlgebra.lift, Algebra.smul_def, Complex.mul_re, Complex.mul_im]

@[simp] theorem toComplex_real (x : ℚ) : toComplex (QuadraticAlgebra.C x) = (x : ℂ) := by
  apply Complex.ext <;> simp

@[simp] theorem toComplex_star (x : GaussianRat) : toComplex (star x) = conj (toComplex x) := by
  apply Complex.ext <;> simp only [toComplex_eq,Complex.conj_re,Complex.conj_im,
    QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,zero_mul,add_zero,Rat.cast_neg]

/-- Read an exact Gaussian-rational matrix as a complex matrix. -/
def complexMatrix {ι κ : Type*} (M : Matrix ι κ GaussianRat) : Matrix ι κ ℂ := M.map toComplex

theorem complexMatrix_eq_parts {ι κ : Type*} (M : Matrix ι κ GaussianRat) :
    complexMatrix M = Inertia.rationalComplexMatrix (M.map QuadraticAlgebra.re) (M.map QuadraticAlgebra.im) := by
  ext i j
  exact toComplex_eq (M i j)

theorem complexMatrix_conjTranspose {ι κ : Type*} (M : Matrix ι κ GaussianRat) :
    complexMatrix Mᴴ = (complexMatrix M)ᴴ := by
  ext i j
  exact toComplex_star (M j i)

end GaussianRat

/-- Finite rational Fourier data, including sine and mixed coefficients. -/
structure RationalTrigTensor where
  frequencies : Finset Index
  background : Fin 3 → Fin 3 → ℚ
  amplitude : Index → Fin 3 → Fin 3 → GaussianRat
  background_symm : ∀ i j, background i j = background j i
  amplitude_symm : ∀ g ∈ frequencies, ∀ i j, amplitude g i j = amplitude g j i

namespace RationalTrigTensor

/-- Materialize the exact data in the physical tensor representation. -/
def toTrig (A : RationalTrigTensor) : TrigTensor where
  frequencies := A.frequencies
  background i j := A.background i j
  amplitude g i j := GaussianRat.toComplex (A.amplitude g i j)
  background_symm i j := congrArg (fun r : ℚ => (r : ℝ)) (A.background_symm i j)
  amplitude_symm g hg i j := congrArg GaussianRat.toComplex (A.amplitude_symm g hg i j)

/-- Total Gaussian-rational Fourier coefficient, including both signs. -/
def coefficient (A : RationalTrigTensor) (h : Index) (i j : Fin 3) : GaussianRat :=
  (if h = 0 then QuadraticAlgebra.C (A.background i j) else 0) +
    ∑ g ∈ A.frequencies, ((if g = h then A.amplitude g i j else 0) +
      (if -g = h then star (A.amplitude g i j) else 0))

theorem coefficient_toComplex (A : RationalTrigTensor) (h : Index) (i j : Fin 3) :
    GaussianRat.toComplex (A.coefficient h i j) = A.toTrig.coefficient h i j := by
  simp only [coefficient,TrigTensor.coefficient,toTrig,map_add,map_sum,apply_ite,map_zero,
    GaussianRat.toComplex_real,GaussianRat.toComplex_star,Complex.ofReal_ratCast]

/-- Entries of the dimensionless complex pencil, row before column. -/
def pencilEntry (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) (n m : Index) : GaussianRat :=
  (∑ i, ∑ j, (QuadraticAlgebra.C (n i : ℚ) + q i) * A.coefficient (n-m) i j *
    (QuadraticAlgebra.C (m j : ℚ) + q j)) - (if n = m then QuadraticAlgebra.C e else 0)

/-- The finite submatrix with the indicated ordered row and column labels. -/
def pencilMatrix (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ)
    (S F : Finset Index) : Matrix S F GaussianRat := fun n m => A.pencilEntry q e n m

end RationalTrigTensor

/-- Energy unit associated to the Fourier normalization. -/
def fourierEnergyUnit : ℝ := 4 * Real.pi^2

theorem fourierEnergyUnit_pos : 0 < fourierEnergyUnit := by
  unfold fourierEnergyUnit
  positivity

/-- Embed the normalized Gaussian-rational phase in the physical phase space. -/
def rationalPhysicalComplexPhase (q : Fin 3 → GaussianRat) : Fin 3 → ℂ :=
  fun j => ((2 * Real.pi : ℝ) : ℂ) * GaussianRat.toComplex (q j)

theorem complexMomentum_rationalPhysicalComplexPhase (q : Fin 3 → GaussianRat) (n : Index) (j : Fin 3) :
    complexMomentum (rationalPhysicalComplexPhase q) n j =
      ((2 * Real.pi : ℝ) : ℂ) * GaussianRat.toComplex (QuadraticAlgebra.C (n j : ℚ) + q j) := by
  simp only [complexMomentum,rationalPhysicalComplexPhase,map_add,GaussianRat.toComplex_real]
  push_cast
  ring

/-- A rational pencil entry is the physical complex entry divided by `4π²`. -/
theorem RationalTrigTensor.pencilEntry_eq_physical (A : RationalTrigTensor) (q : Fin 3 → GaussianRat)
    (e : ℚ) (n m : Index) :
    A.toTrig.complexBlochEntry (rationalPhysicalComplexPhase q) n m -
      (if n = m then ((fourierEnergyUnit*(e : ℝ) : ℝ) : ℂ) else 0) =
      (fourierEnergyUnit : ℂ) * GaussianRat.toComplex (A.pencilEntry q e n m) := by
  unfold RationalTrigTensor.pencilEntry TrigTensor.complexBlochEntry
  rw [map_sub, mul_sub]
  congr 1
  · simp only [map_sum,map_mul,RationalTrigTensor.coefficient_toComplex,
      complexMomentum_rationalPhysicalComplexPhase,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold fourierEnergyUnit
      push_cast
      ring
  · by_cases hn : n = m <;> simp [hn]

private theorem RationalTrigTensor.pencilEntry_toComplex_zero_outside
    (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) {n m : Index}
    (hm : m ∉ A.toTrig.outgoing n) : GaussianRat.toComplex (A.pencilEntry q e n m) = 0 := by
  have hn : n ∉ A.toTrig.outgoing m := fun h => hm ((A.toTrig.mem_outgoing_comm m n).mpr h)
  have hnm : n ≠ m := fun h => hn (h ▸ Finset.mem_insert_self _ _)
  have hp : n-m ∉ A.toTrig.frequencies := by
    intro h
    apply hn
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n-m,h,sub_add_cancel _ _⟩)
  have hm' : -(n-m) ∉ A.toTrig.frequencies := by
    intro h
    apply hn
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-(n-m),h,by simp⟩)
  have hc := A.pencilEntry_eq_physical q e n m
  simp only [TrigTensor.complexBlochEntry,
    A.toTrig.coefficient_eq_zero_of_outside (n-m) _ _ (sub_ne_zero.mpr hnm) hp hm',
    mul_zero,zero_mul,Finset.sum_const_zero,ite_eq_right hnm,sub_zero] at hc
  have hunit : (fourierEnergyUnit : ℂ) ≠ 0 := by exact_mod_cast fourierEnergyUnit_pos.ne'
  exact (mul_eq_zero.mp hc.symm).resolve_left hunit

/-- The coefficient vector of a physical graph vector on a finite set. -/
def finiteFourierCoefficients (F : Finset Index) (u : formGraph 0) : F → ℂ :=
  fun n => mFourierCoeff (formGraphValue 0 u) n.1

set_option maxHeartbeats 1200000 in
/-- On finitely supported physical inputs the rational matrix computes
the exact tested complex pencil, up to the common energy unit. -/
theorem RationalTrigTensor.inner_complexFormPencil_rational_matrix (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (e : ℚ) (F : Finset Index) (u : formGraph 0)
    (hu : FourierGraphSupported F u) (n : Index) :
    inner ℂ (fourierGraphMode n)
      (complexFormPencil A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
        (rationalPhysicalComplexPhase q) u) =
    (fourierEnergyUnit : ℂ) * ∑ m ∈ F,
      GaussianRat.toComplex (A.pencilEntry q e n m) * mFourierCoeff (formGraphValue 0 u) m := by
  let c m := mFourierCoeff (formGraphValue 0 u) m
  let E := ((fourierEnergyUnit*(e : ℝ) : ℝ) : ℂ)
  have hn : n ∈ A.toTrig.outgoing n := Finset.mem_insert_self _ _
  have hd : ∑ m ∈ A.toTrig.outgoing n, (if n = m then E else 0)*c m = E*c n := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,hn,ite_true]
  let g m := GaussianRat.toComplex (A.pencilEntry q e n m) * c m
  have hsum : ∑ m ∈ A.toTrig.outgoing n, g m = ∑ m ∈ F, g m := by
    calc
      _ = ∑ m ∈ A.toTrig.outgoing n ∪ F, g m :=
        Finset.sum_subset (show A.toTrig.outgoing n ⊆ A.toTrig.outgoing n ∪ F from Finset.subset_union_left)
          (fun m _ hm => by
          simp only [g,A.pencilEntry_toComplex_zero_outside q e hm,zero_mul])
      _ = _ := (Finset.sum_subset (show F ⊆ A.toTrig.outgoing n ∪ F from Finset.subset_union_right)
        (fun m _ hm => by simp only [g,c,hu m hm,mul_zero])).symm
  rw [A.toTrig.inner_complexFormPencil_fourierRow]
  change (∑ m ∈ A.toTrig.outgoing n, A.toTrig.complexBlochEntry (rationalPhysicalComplexPhase q) n m * c m) -
    E*c n = _
  rw [← hd,← Finset.sum_sub_distrib]
  calc
    _ = ∑ m ∈ A.toTrig.outgoing n, (fourierEnergyUnit : ℂ) * g m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← sub_mul]
      exact (congrArg (fun x : ℂ => x*c m) (A.pencilEntry_eq_physical q e n m)).trans (mul_assoc ..)
    _ = _ := by rw [← Finset.mul_sum,hsum]

/-- Restricted matrix form for the tested rows at any finite output set. -/
theorem RationalTrigTensor.inner_complexFormPencil_mulVec (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (e : ℚ) (S F : Finset Index) (u : formGraph 0)
    (hu : FourierGraphSupported F u) (n : S) :
    inner ℂ (fourierGraphMode n.1)
      (complexFormPencil A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
        (rationalPhysicalComplexPhase q) u) =
    (fourierEnergyUnit : ℂ) * ((GaussianRat.complexMatrix (A.pencilMatrix q e S F)) *ᵥ
      finiteFourierCoefficients F u) n := by
  rw [A.inner_complexFormPencil_rational_matrix q e F u hu n.1]
  congr 1
  exact (F.sum_attach (fun m => GaussianRat.toComplex (A.pencilEntry q e n.1 m) *
    mFourierCoeff (formGraphValue 0 u) m)).symm

/-- The sharp exterior mode weight in dimensionless rational units. -/
def rationalSharpExteriorWeight (a upper h : ℚ) (k b : Fin 3 → ℚ) (n : Index) : ℚ :=
  a * (∑ j, ((n j : ℚ) + k j)^2) - upper * (∑ j, (b j)^2) - h

/-- The physical weight equals the rational weight times the common
energy unit. This accounts for the normalization of the exterior norm. -/
theorem rationalSharpExteriorWeight_eq_physical (a upper h : ℚ) (k b : Fin 3 → ℚ) (n : Index) :
    sharpExteriorFourierWeight (a : ℝ) (physicalPhase (fun j => (k j : ℝ)))
      ((upper : ℝ) * ∑ j, (physicalPhase (fun i => (b i : ℝ)) j)^2)
      (fourierEnergyUnit * (h : ℝ)) n =
      fourierEnergyUnit * (rationalSharpExteriorWeight a upper h k b n : ℝ) := by
  unfold sharpExteriorFourierWeight rationalSharpExteriorWeight modeWeight
  simp only [momentum_physicalPhase,normalizedMomentum,physicalPhase,mul_pow,← Finset.mul_sum,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow,Rat.cast_add,Rat.cast_intCast]
  unfold fourierEnergyUnit
  ring

end

end PeriodicAcoustic
