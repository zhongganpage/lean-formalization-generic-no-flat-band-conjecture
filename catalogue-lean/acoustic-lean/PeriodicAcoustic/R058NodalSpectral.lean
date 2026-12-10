import PeriodicAcoustic.R058WindingCharacters
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Equality at the last nodal index would yield an eigenvector in the trial span. -/

noncomputable section

namespace PeriodicAcoustic.NodalWinding

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The constant Rayleigh identity gives zero spectral residual. -/
theorem spectral_residual_of_rayleigh_identity
    (eig : ℕ → ℝ) (E mass : ℝ) (c : ℕ → ℂ)
    (hm : HasSum (fun j => ‖c j‖^2) mass)
    (hq : HasSum (fun j => eig j * ‖c j‖^2) (E * mass)) :
    HasSum (fun j => (eig j - E) * ‖c j‖^2) 0 := by
  simpa only [sub_mul, sub_self] using hq.sub (hm.mul_left E)

/-- The nodal span has dimension `m`, so it contains a nonzero vector with
its first `m - 1` spectral coefficients zero. If the `m`th level did not lie
strictly below `E`, that vector would have to be an eigenvector at `E`.
Eigenvalues are indexed from zero, so the `m`th has index `m - 1`. -/
theorem strict_top_level_of_nodal_span
    (eig : ℕ → ℝ) (heig : Monotone eig) (E : ℝ) (m : ℕ) (hm : 0 < m)
    (T : Submodule ℂ V) [FiniteDimensional ℂ T] (hDim : Module.finrank ℂ T = m)
    (coeff : V →ₗ[ℂ] (ℕ → ℂ))
    (hRay : ∀ v ∈ T, HasSum (fun j => (eig j - E) * ‖coeff v j‖^2) 0)
    (hNoEig : ∀ v ∈ T, (∀ j, eig j ≠ E → coeff v j = 0) → v = 0) :
    eig (m - 1) < E := by
  let low : T →ₗ[ℂ] (Fin (m - 1) → ℂ) :=
    { toFun := fun v j => coeff v j
      map_add' := fun v w => funext fun j => congrFun (map_add coeff (v : V) (w : V)) j
      map_smul' := fun c v => funext fun j => congrFun (map_smul coeff c (v : V)) j }
  have hNI : ¬ Function.Injective low := by
    intro hi
    have hv := LinearMap.finrank_le_finrank_of_injective hi
    have hv' : m ≤ m - 1 := by simpa [hDim, Module.finrank_pi] using hv
    omega
  unfold Function.Injective at hNI
  push Not at hNI
  obtain ⟨v, w, he, hne⟩ := hNI
  let u : T := v - w
  have hu : (u : V) ≠ 0 := by
    intro he0
    apply hne
    exact sub_eq_zero.mp (Subtype.ext he0 : u = 0)
  have hlow : ∀ j < m - 1, coeff (u : V) j = 0 := by
    intro j hj
    have h := congrFun he ⟨j, hj⟩
    change coeff (v : V) j = coeff (w : V) j at h
    change coeff ((v : V) - (w : V)) j = 0
    rw [map_sub, Pi.sub_apply, h, sub_self]
  by_contra! hNot
  have hR := hRay (u : V) u.property
  have hPos (j : ℕ) : 0 ≤ (eig j - E) * ‖coeff (u : V) j‖^2 := by
    by_cases h : j < m - 1
    · simp [hlow j h]
    · exact mul_nonneg (sub_nonneg.mpr (hNot.trans (heig (le_of_not_gt h)))) (sq_nonneg _)
  apply hu (hNoEig (u : V) u.property ?_)
  intro j hj
  have hle := hR.summable.le_tsum j (fun i _ => hPos i)
  rw [hR.tsum_eq] at hle
  have hzero := le_antisymm hle (hPos j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hj)))

/-- Source Class 189 supplies the local physical proportionality and scalar
unique continuation. The new finite character suffices to obtain strictness
without shrinking the phase increment. -/
theorem strict_top_level_of_finite_bloch_character
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (eig : ℕ → ℝ) (heig : Monotone eig) (E : ℝ) (m : ℕ) (hm : 0 < m)
    (T : Submodule ℂ V) [FiniteDimensional ℂ T] (hDim : Module.finrank ℂ T = m)
    (coeff : V →ₗ[ℂ] (ℕ → ℂ)) (hRay : ∀ v ∈ T, HasSum (fun j => (eig j - E) * ‖coeff v j‖^2) 0)
    (shift : (ι → ℤ) → X → X) (base χ : (ι → ℤ) → Circle) (hχ : ∃ n, χ n ≠ 1)
    (f : X → ℂ) (g : V → X → ℂ) (x₀ : X) (hf₀ : f x₀ ≠ 0)
    (hBase : ∀ n x, f (shift n x) = (base n : ℂ) * f x)
    (hNew : ∀ v n x, g v (shift n x) = ((base n * χ n : Circle) : ℂ) * g v x)
    (hLocal : ∀ v ∈ T, v ≠ 0 → ∃ (U : Set X) (c : ℂ), IsOpen U ∧ U.Nonempty ∧ c ≠ 0 ∧
      ∀ x ∈ U, g v x = c * f x)
    (hUC : ∀ v ∈ T, (∀ j, eig j ≠ E → coeff v j = 0) →
      ∀ (U : Set X), IsOpen U → U.Nonempty → ∀ c : ℂ, (∀ x ∈ U, g v x = c * f x) →
        ∀ x, g v x = c * f x) : eig (m - 1) < E := by
  apply strict_top_level_of_nodal_span eig heig E m hm T hDim coeff hRay
  intro u hu hSupport
  by_contra hne
  obtain ⟨U, c, hOpen, hneU, hc, hLoc⟩ := hLocal u hu hne
  exact bloch_character_incompatible_with_nonzero_multiple shift base χ f (g u) c hc x₀ hf₀
    hBase (hNew u) hχ (hUC u hu hSupport U hOpen hneU c hLoc)

end PeriodicAcoustic.NodalWinding
