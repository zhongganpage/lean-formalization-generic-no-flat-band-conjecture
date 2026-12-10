import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The finite-dimensional correction and infinitesimal Bloch mismatch in the nodal Hessian test. -/

noncomputable section

open scoped ComplexConjugate
open Filter Topology

namespace PeriodicAcoustic.NodalWinding

/-- When the simple state is the only Rayleigh-equality state after lower
projection, the kernel is the one-dimensional all-ones line. -/
theorem simple_nodal_lower_kernel_rank_one
    {C L : Type*} [AddCommGroup C] [Module ℝ C]
    [AddCommGroup L] [Module ℝ L] (F₀ : C →ₗ[ℝ] L) (ones : C) (hOne : ones ≠ 0)
    (hZero : F₀ ones = 0) (hSimple : ∀ c, F₀ c = 0 → ∃ a : ℝ, a • ones = c) :
    Module.finrank ℝ (LinearMap.ker F₀) = 1 := by
  have h : LinearMap.ker F₀ = Submodule.span ℝ {ones} := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨hSimple c, ?_⟩
    rintro ⟨a, rfl⟩
    rw [map_smul, hZero, smul_zero]
  rw [h, finrank_span_singleton hOne]

/-- The real cokernel of the lower spectral map has dimension `n - m`.
Its derivative obstruction leaves a subspace of the claimed dimension, and
each retained direction has a first-order nodal coefficient correction. -/
theorem nodal_deficiency_correction
    {C L W : Type*} [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (n m : ℕ) (hC : Module.finrank ℝ C = m) (hL : Module.finrank ℝ L = n - 1)
    (F₀ : C →ₗ[ℝ] L) (hKer : Module.finrank ℝ (LinearMap.ker F₀) = 1)
    (derivative : W →ₗ[ℝ] L) :
    Module.finrank ℝ (L ⧸ LinearMap.range F₀) = n - m ∧
    ∃ A : Submodule ℝ W,
      Module.finrank ℝ W - (n - m) ≤ Module.finrank ℝ A ∧
      ∀ w ∈ A, ∃ c, F₀ c = -derivative w := by
  let R := LinearMap.range F₀
  have hRank := F₀.finrank_range_add_finrank_ker
  rw [hKer, hC] at hRank
  have hQuot := R.finrank_quotient_add_finrank (R := ℝ)
  rw [hL] at hQuot
  have hDimQ : Module.finrank ℝ (L ⧸ R) = n - m := by
    change Module.finrank ℝ R + 1 = m at hRank
    omega
  let B := R.mkQ.comp derivative
  let A := LinearMap.ker B
  have hBound : Module.finrank ℝ (LinearMap.range B) ≤ Module.finrank ℝ (L ⧸ R) :=
    Submodule.finrank_le _
  have hSum := B.finrank_range_add_finrank_ker
  refine ⟨hDimQ, A, ?_, ?_⟩
  · change Module.finrank ℝ W - (n - m) ≤ Module.finrank ℝ (LinearMap.ker B)
    omega
  · intro w hw
    have h : derivative w ∈ R := by
      exact (Submodule.Quotient.mk_eq_zero R).mp (LinearMap.mem_ker.mp hw)
    obtain ⟨c, hc⟩ := h
    exact ⟨-c, by rw [map_neg, hc]⟩

/-- Time reversal makes the first coefficient purely imaginary at a real
sign phase. -/
theorem derivative_real_part_zero_of_time_reversal (u : ℝ → ℂ) (d : ℂ)
    (hd : HasDerivAt u d 0) (hRev : ∀ t, u (-t) = conj (u t)) : d.re = 0 := by
  have hConj : HasDerivAt (fun t => conj (u t)) (conj d) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  have hNeg : HasDerivAt (fun t => u (-t)) (-d) 0 := by
    have hh := hd.scomp_of_eq 0 (hasDerivAt_neg' (0 : ℝ)) (by simp)
    rw [neg_smul, one_smul] at hh
    exact hh
  simp_rw [hRev] at hNeg
  have hre := congrArg Complex.re (hNeg.unique hConj)
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-- The derivative of the physical Bloch lift acquires the linearized
character term, so it cannot be a global multiple of the original lift
when the character varies in a nonzero marked direction. -/
theorem derivative_bloch_mismatch {X G : Type*}
    (shift : G → X → X) (base : G → ℂ) (period : G → ℝ)
    (u : ℝ → X → ℂ) (du : X → ℂ) (x₀ : X) (hu : u 0 x₀ ≠ 0)
    (hBase : ∀ n, base n ≠ 0) (hPeriod : ∃ n, period n ≠ 0)
    (hDer : ∀ x, HasDerivAt (fun s => u s x) (du x) 0)
    (hBloch : ∀ s n x, u s (shift n x) =
      base n * Complex.exp (Complex.I * ((s * period n : ℝ) : ℂ)) * u s x) :
    ¬ ∃ c : ℂ, ∀ x, du x = c * u 0 x := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := hPeriod
  let g (s : ℝ) := Complex.exp (Complex.I * ((s * period n : ℝ) : ℂ))
  have hg : HasDerivAt g (Complex.I * (period n : ℂ)) 0 := by
    have hp : HasDerivAt (fun s : ℝ => s * period n) (period n) 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (period n)
    simpa only [g, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
      (hp.ofReal_comp.const_mul Complex.I).cexp
  have hprod := (hg.const_mul (base n)).mul (hDer x₀)
  have hd := hDer (shift n x₀)
  simp_rw [hBloch _ n x₀] at hd
  change HasDerivAt (fun s => (base n * g s) * u s x₀) (du (shift n x₀)) 0 at hd
  have he := hd.unique hprod
  rw [hc, hc, hBloch 0] at he
  simp only [g, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at he
  have hz : base n * (Complex.I * (period n : ℂ)) * u 0 x₀ = 0 := by
    linear_combination -he
  exact (mul_ne_zero (mul_ne_zero (hBase n)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hn))) hu) hz

/-- The second-order Rayleigh identity makes the branch curvature
nonpositive. In the equality case the scaled higher-state contribution
converges to zero. -/
theorem curvature_nonpositive_of_nodal_rayleigh {X : Type*} (l : Filter X) [NeBot l]
    (curv coefficient lower higher : X → ℝ) (second : ℝ)
    (hCurv : Tendsto curv l (𝓝 second)) (hCoeff : Tendsto coefficient l (𝓝 1))
    (hLower : Tendsto lower l (𝓝 0)) (hHigher : ∀ᶠ x in l, 0 ≤ higher x)
    (hRayleigh : ∀ᶠ x in l, curv x * coefficient x + higher x = lower x) :
    second ≤ 0 ∧ (second = 0 → Tendsto higher l (𝓝 0)) := by
  have hp : Tendsto (fun x => curv x * coefficient x) l (𝓝 second) := by
    simpa only [mul_one] using hCurv.mul hCoeff
  have hle : ∀ᶠ x in l, curv x * coefficient x ≤ lower x := by
    filter_upwards [hHigher, hRayleigh] with x hx he
    linarith only [hx, he]
  refine ⟨le_of_tendsto_of_tendsto hp hLower hle, fun hZero => ?_⟩
  rw [hZero] at hp
  have hs : Tendsto (fun x => lower x - curv x * coefficient x) l (𝓝 0) := by
    simpa only [sub_self] using hLower.sub hp
  apply hs.congr'
  filter_upwards [hRayleigh] with x he
  linarith only [he]

end PeriodicAcoustic.NodalWinding
