import PeriodicAcoustic.Class20JointDivision

/-! The pointwise joint divisor gives the exact finite-shift
homological equation on the Fourier lattice. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class20

variable {Γ : Type*} [AddCommGroup Γ]

/-- The action of a Fourier array with a finite set of retained shifts. -/
def finiteShiftApply (support : Finset Γ) (A : Γ → Γ → ℂ) (u : Γ → ℂ) (n : Γ) : ℂ :=
  ∑ g ∈ support, A n g*u (n-g)

/-- Normalized difference along one shift of the diagonal array. -/
def stageDivisor (h : ℝ) (weight : Γ → ℝ) (f : Γ → ℂ) (n g : Γ) : ℂ :=
  (f n-f (n-g))/((h : ℂ)*(weight g : ℂ))

/-- The retained shifts satisfy the source identity
commutator of the diagonal with S/h = -U + diagonal times T. -/
theorem finiteShift_homologicalIdentity (support : Finset Γ) {h : ℝ} (hh : 0 < h)
    (weight : Γ → ℝ) (hWeight : ∀ g ∈ support, 0 < weight g)
    (f : Γ → ℂ) (U S₀ T : Γ → Γ → ℂ)
    (hLocal : ∀ n, ∀ g ∈ support, stageDivisor h weight f n g*S₀ n g =
      -U n g+f n*T n g)
    (u : Γ → ℂ) (n : Γ) :
    f n * finiteShiftApply support (fun j g => (S₀ j g/(weight g : ℂ))/(h : ℂ)) u n -
      finiteShiftApply support (fun j g => (S₀ j g/(weight g : ℂ))/(h : ℂ))
        (fun j => f j*u j) n =
      -finiteShiftApply support U u n + f n*finiteShiftApply support T u n := by
  simp only [finiteShiftApply,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  have hh₀ : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hg₀ : (weight g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hWeight g hg).ne'
  calc
    _ = (stageDivisor h weight f n g*S₀ n g)*u (n-g) := by
      unfold stageDivisor
      field_simp [hh₀,hg₀]
    _ = _ := by rw [hLocal n g hg]; ring

/-- The analytic local division coefficients give the discrete
commutator identity directly when sampled at the Fourier momenta. -/
theorem finiteShift_homologicalIdentity_of_reflections (support : Finset Γ)
    {h : ℝ} (hh : 0 < h) (weight : Γ → ℝ) (hWeight : ∀ g ∈ support, 0 < weight g)
    (f : Γ → ℂ) (U FReflect DReflect : Γ → Γ → ℂ)
    (hDen : ∀ n, ∀ g ∈ support,
      f n*FReflect n g+stageDivisor h weight f n g*DReflect n g ≠ 0)
    (u : Γ → ℂ) (n : Γ) :
    let den := fun j g => f j*FReflect j g+stageDivisor h weight f j g*DReflect j g
    let S := fun j g => (-U j g*DReflect j g/den j g)/(weight g : ℂ)/(h : ℂ)
    let T := fun j g => U j g*FReflect j g/den j g
    f n*finiteShiftApply support S u n-
      finiteShiftApply support S (fun j => f j*u j) n =
        -finiteShiftApply support U u n+f n*finiteShiftApply support T u n := by
  intro den S T
  exact finiteShift_homologicalIdentity support hh weight hWeight f U
    (fun j g => -U j g*DReflect j g/den j g) T
    (fun j g hG => jointDivision_identity _ _ _ _ _ (hDen j g hG)) u n

end PeriodicAcoustic.Class20
