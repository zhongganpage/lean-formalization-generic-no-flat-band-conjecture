import PeriodicAcoustic.Class46FlatEnergyCompactness
import PeriodicAcoustic.R053DirectionalTranslationDerivative
import Mathlib.Analysis.Real.Cardinality

/-! Finite low-mode tests in a uniformly elliptic family with a common
high-energy omission bound and a weak-* flat-energy limit theorem. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped Topology BigOperators

namespace PeriodicAcoustic.Class178

open Remark053

attribute [local instance] circleHaarMeasureSpace

abbrev Axis := Fin 3

def latticeLength (n : Index) : ℕ := ∑ j, (n j).natAbs

def Nonstationary (axes : Finset Axis) (n : Index) : Prop :=
  ∃ j ∈ axes, n j ≠ 0

def axisDirection (j : Axis) (i : Axis) : ℝ := if i = j then 1 else 0

theorem axisDirection_frequency (j : Axis) (n : Index) :
    directionFrequency (axisDirection j) n = 2 * Real.pi * (n j : ℝ) := by
  classical
  simp [directionFrequency, axisDirection, mul_ite]

theorem axisStationary_of_nonstationary_coefficients_zero (axes : Finset Axis)
    (f : TorusL2 Axis)
    (hZero : ∀ n, Nonstationary axes n → mFourierCoeff f n = 0)
    (j : Axis) (hj : j ∈ axes) (s : ℝ) :
    translate (flowPoint (axisDirection j) s) f = f := by
  apply mFourierBasis.repr.injective
  ext n
  rw [mFourierBasis_repr, mFourierBasis_repr, translate_flow_coeff, axisDirection_frequency]
  by_cases hn : n j = 0
  · simp [hn]
  · rw [hZero n ⟨j,hj,hn⟩, mul_zero]

theorem axisStationary_ae_of_nonstationary_coefficients_zero (axes : Finset Axis)
    (f : TorusL2 Axis)
    (hZero : ∀ n, Nonstationary axes n → mFourierCoeff f n = 0)
    (j : Axis) (hj : j ∈ axes) (s : ℝ) :
    ∀ᵐ x ∂(volume : Measure Cell), f (x + flowPoint (axisDirection j) s) = f x := by
  have ha := translate_ae (flowPoint (axisDirection j) s) f
  rw [axisStationary_of_nonstationary_coefficients_zero axes f hZero j hj s] at ha
  exact Filter.Eventually.mono ha (fun _ hx => Eq.symm hx)

def VanishesBelow {ι : Type*} (axes : Finset Axis) (K : ℕ)
    (f : ι → TorusL2 Axis) : Prop :=
  ∀ i n, Nonstationary axes n → latticeLength n ≤ K → mFourierCoeff (f i) n = 0

theorem vanishesEventually_of_growing_cutoff {ι : Type*} (axes : Finset Axis)
    (f : ℕ → ι → TorusL2 Axis) (h : ∀ K, VanishesBelow axes K (f K))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (i : ι) (n : Index) (hn : Nonstationary axes n) :
    (fun m => mFourierCoeff (f (σ m) i) n) =ᶠ[atTop] 0 := by
  filter_upwards [eventually_ge_atTop (latticeLength n)] with m hm
  exact h (σ m) i n hn (hm.trans (hσ.id_le m))

/-- The source compactness argument. The class-specific inputs are weak-*
compactness on the common coefficient class, closure of real flat energies
in a bounded window, and a complex escape for its stationary limits. -/
theorem exists_finite_lowMode_test {X ι : Type*} (axes : Finset Axis)
    (coefficients : X → ι → TorusL2 Axis) (tensor : X → Field)
    (hA : ∀ x, BoundedField (tensor x)) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x, RealElliptic (tensor x) a) {T : ℝ}
    (hHigh : ∀ x, NoFlatOn (tensor x) (Ioi T))
    (WeakLimit : (ℕ → X) → X → Prop)
    (hCompact : ∀ x : ℕ → X, ∃ (y : X) (σ : ℕ → ℕ),
      StrictMono σ ∧ WeakLimit (x ∘ σ) y)
    (hSubseq : ∀ {x y} {σ : ℕ → ℕ}, WeakLimit x y → StrictMono σ → WeakLimit (x ∘ σ) y)
    (hFourier : ∀ {x y}, WeakLimit x y → ∀ i n,
      Tendsto (fun k => mFourierCoeff (coefficients (x k) i) n) atTop
        (𝓝 (mFourierCoeff (coefficients y i) n)))
    (hFlatClosed : ∀ {x y} {E : ℕ → ℝ} {e : ℝ},
      WeakLimit x y → Tendsto E atTop (𝓝 e) → (∀ k, Flat (tensor (x k)) (E k)) →
        Flat (tensor y) e)
    (hStationary : ∀ y,
      (∀ i (j : Axis), j ∈ axes → ∀ s : ℝ,
        translate (flowPoint (axisDirection j) s) (coefficients y i) = coefficients y i) →
      ∀ E, ¬ Flat (tensor y) E) :
    ∃ K : ℕ, ∀ x, VanishesBelow axes K (coefficients x) → ∀ E, ¬ Flat (tensor x) E := by
  by_contra hc
  have hw (K : ℕ) : ∃ x, VanishesBelow axes K (coefficients x) ∧ ∃ E, Flat (tensor x) E := by
    by_contra! hn
    exact hc ⟨K,hn⟩
  choose x hlow E hflat using hw
  obtain ⟨y,σ,hσ,hy⟩ := hCompact x
  obtain ⟨e,_,ρ,hρ,he⟩ := Class46.exists_flatEnergy_tendsto_subseq
    (fun m => tensor (x (σ m))) (fun m => hA (x (σ m))) ha
    (fun m => hell (x (σ m))) (fun m => hHigh (x (σ m)))
    (E ∘ σ) (fun m => hflat (σ m))
  let ψ := σ ∘ ρ
  have hψ : StrictMono ψ := hσ.comp hρ
  have hy' : WeakLimit (x ∘ ψ) y := by
    simpa only [ψ, Function.comp_assoc] using hSubseq hy hρ
  have hf : Flat (tensor y) e := hFlatClosed (E := fun m => E (ψ m)) hy' he
    (fun m => hflat (ψ m))
  have hz (i) (n) (hn : Nonstationary axes n) : mFourierCoeff (coefficients y i) n = 0 := by
    have hlimit := hFourier hy' i n
    have hzero := vanishesEventually_of_growing_cutoff axes (fun k => coefficients (x k))
      hlow hψ i n hn
    have hzero' : Tendsto (fun k => mFourierCoeff (coefficients ((x ∘ ψ) k) i) n)
        atTop (𝓝 0) := tendsto_const_nhds.congr' hzero.symm
    exact tendsto_nhds_unique hlimit hzero'
  exact hStationary y (fun i j hj s => axisStationary_of_nonstationary_coefficients_zero
    axes (coefficients y i) (hz i) j hj s) e hf

theorem nonstationary_additive_iff (n : Index) : Nonstationary {0} n ↔ n 0 ≠ 0 := by
  classical
  simp [Nonstationary]

theorem nonstationary_cyclic_iff (n : Index) :
    Nonstationary {1,2} n ↔ n 1 ≠ 0 ∨ n 2 ≠ 0 := by
  classical
  constructor
  · rintro ⟨j,hj,hn⟩
    fin_cases j <;> simp_all
  · rintro (h | h)
    · exact ⟨1,by simp,h⟩
    · exact ⟨2,by simp,h⟩

theorem additive_mode_momentum_ne_zero (n : ℤ) :
    2 * Real.pi * (n : ℝ) + Real.pi / 2 ≠ 0 := by
  intro h
  have hmul : (↑(4*n+1 : ℤ) : ℝ) * Real.pi = 0 := by
    push_cast
    linear_combination 2*h
  have hcast := (mul_eq_zero.mp hmul).resolve_right Real.pi_ne_zero
  have hinteger : 4*n+1 = 0 := by exact_mod_cast hcast
  omega

theorem exists_phase_avoiding_cyclic_momenta {ι : Type*} [Countable ι]
    (shift : ι → ℝ) :
    ∃ p : ℝ, ∀ i, p + shift i ≠ 0 := by
  by_contra! h
  have hc : (Set.univ : Set ℝ).Countable :=
    (Set.countable_range fun i => -shift i).mono (by
      intro p _
      obtain ⟨i, hi⟩ := h p
      exact ⟨i, by linarith⟩)
  exact Set.not_countable_univ hc

/-- A coercive coefficient in the imaginary pairing excludes a kernel
vector in every separated label at nonzero shifted real momentum. -/
theorem separated_mode_eq_zero_of_imaginary_pairing {V : Type*} [NormedAddCommGroup V]
    {τ p a q : ℝ} (hτ : τ ≠ 0) (hp : p ≠ 0) (ha : 0 < a) {u : V}
    (hCoercive : a * ‖u‖^2 ≤ q) (hPair : 2 * τ * p * q = 0) : u = 0 := by
  have hq : q = 0 :=
    (mul_eq_zero.mp hPair).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hτ) hp)
  by_contra h
  have hu := mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr h))
  linarith

end PeriodicAcoustic.Class178
