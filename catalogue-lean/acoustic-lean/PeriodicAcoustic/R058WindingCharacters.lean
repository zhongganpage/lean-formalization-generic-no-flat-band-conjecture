import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! Finite phase characters and well-defined gauges on nodal domains. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.NodalWinding

variable {ι : Type*} [Fintype ι]

def latticeCast (n : ι → ℤ) : ι → ℝ := fun i => n i

def windingPhase (ω x : ι → ℝ) : Circle := Circle.exp (∑ i, ω i * x i)

def windingCharacter (ω : ι → ℝ) (n : ι → ℤ) : Circle := windingPhase ω (latticeCast n)

theorem windingPhase_add (ω x y : ι → ℝ) :
    windingPhase ω (x + y) = windingPhase ω x * windingPhase ω y := by
  simp only [windingPhase, Pi.add_apply, mul_add, Finset.sum_add_distrib, Circle.exp_add]

theorem windingCharacter_add (ω : ι → ℝ) (n m : ι → ℤ) :
    windingCharacter ω (n + m) = windingCharacter ω n * windingCharacter ω m := by
  rw [windingCharacter, show latticeCast (n + m) = latticeCast n + latticeCast m by
    funext i; simp [latticeCast]]
  exact windingPhase_add ω _ _

/-- Every reciprocal-lattice representative gives the same Bloch character. -/
theorem windingCharacter_reciprocal_shift (ω : ι → ℝ) (r n : ι → ℤ) :
    windingCharacter (ω + (2 * Real.pi) • latticeCast r) n = windingCharacter ω n := by
  have h : (∑ i, (ω i + 2 * Real.pi * (r i : ℝ)) * (n i : ℝ)) =
      (∑ i, ω i * (n i : ℝ)) + 2 * Real.pi * ((∑ i, r i * n i : ℤ) : ℝ) := by
    simp only [add_mul, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
  simp only [windingCharacter, windingPhase, latticeCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h,
    Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

/-- The physical lift cancels the primitive phase up to a single constant
on each lifted nodal chart. -/
theorem nodal_phase_physical_lift (ω x x₀ : ι → ℝ) :
    (windingPhase ω (x - x₀))⁻¹ * windingPhase ω x = windingPhase ω x₀ := by
  have h := windingPhase_add ω (x - x₀) x₀
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The annihilator is defined by the characters of all periods. Triviality
on the generating loop periods is equivalent to triviality on their span. -/
theorem character_annihilates_generated_periods_iff (ω : ι → ℝ) (periods : Set (ι → ℤ)) :
    (∀ n ∈ AddSubgroup.closure periods, windingCharacter ω n = 1) ↔
      ∀ n ∈ periods, windingCharacter ω n = 1 := by
  refine ⟨fun h n hn => h n (AddSubgroup.subset_closure hn), ?_⟩
  intro h
  let K : AddSubgroup (ι → ℤ) :=
    { carrier := {n | windingCharacter ω n = 1}
      zero_mem' := by simp [windingCharacter, windingPhase, latticeCast]
      add_mem' := fun hm hn => by
        change windingCharacter ω _ = 1 at hm hn ⊢
        rw [windingCharacter_add, hm, hn, one_mul]
      neg_mem' := fun {n} hn => by
        change windingCharacter ω n = 1 at hn
        change windingCharacter ω (-n) = 1
        have hz : windingCharacter ω (0 : ι → ℤ) = 1 := by
          simp [windingCharacter, windingPhase, latticeCast]
        simpa only [add_neg_cancel, hz, hn, one_mul] using (windingCharacter_add ω n (-n)).symm }
  have hle : AddSubgroup.closure periods ≤ K := (AddSubgroup.closure_le K).mpr h
  exact fun n hn => hle hn

/-- The local exponential primitive descends whenever the differences between
two lifted paths ending at the same point are periods killed by the character. -/
theorem exists_nodal_phase_of_character {P S : Type*}
    (ω x₀ : ι → ℝ) (K : AddSubgroup (ι → ℤ)) (hχ : ∀ n ∈ K, windingCharacter ω n = 1)
    (endpoint : P → S) (liftedEndpoint : P → ι → ℝ)
    (hLoop : ∀ p q, endpoint p = endpoint q →
      ∃ n ∈ K, liftedEndpoint p = liftedEndpoint q + latticeCast n) :
    ∃ gauge : Set.range endpoint → Circle,
      ∀ p, gauge ⟨endpoint p, ⟨p, rfl⟩⟩ = (windingPhase ω (liftedEndpoint p - x₀))⁻¹ := by
  classical
  have hSame (p q : P) (h : endpoint p = endpoint q) :
      windingPhase ω (liftedEndpoint p - x₀) = windingPhase ω (liftedEndpoint q - x₀) := by
    obtain ⟨n, hn, he⟩ := hLoop p q h
    rw [he, add_sub_right_comm, windingPhase_add, show windingPhase ω (latticeCast n) = 1 from hχ n hn,
      mul_one]
  let pick (x : Set.range endpoint) : P := x.property.choose
  refine ⟨fun x => (windingPhase ω (liftedEndpoint (pick x) - x₀))⁻¹, fun p => ?_⟩
  exact congrArg Inv.inv (hSame _ _ (⟨endpoint p, ⟨p, rfl⟩⟩ : Set.range endpoint).property.choose_spec)

/-- The doubled lattice spans the entire rational marked space, yet its
annihilator contains a nontrivial finite Bloch character. -/
theorem full_rank_doubled_lattice_has_nontrivial_character [Nonempty ι] :
    ∃ K : AddSubgroup (ι → ℤ),
      Submodule.span ℚ (Set.range fun n : K => fun i => ((n.val i : ℤ) : ℚ)) = ⊤ ∧
        ∃ ω : ι → ℝ, (∀ n ∈ K, windingCharacter ω n = 1) ∧ ∃ n, windingCharacter ω n ≠ 1 := by
  classical
  let dbl : (ι → ℤ) →+ (ι → ℤ) :=
    { toFun := fun n => (2 : ℤ) • n
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  let K := dbl.range
  refine ⟨K, ?_, ?_⟩
  · apply top_unique
    intro v _
    let V := Submodule.span ℚ (Set.range fun n : K => fun i => ((n.val i : ℤ) : ℚ))
    have hb (i : ι) : Pi.single i (1 : ℚ) ∈ V := by
      let e : ι → ℤ := Pi.single i 1
      have hMem : dbl e ∈ K := ⟨e, rfl⟩
      have hv : (fun j => ((dbl e j : ℤ) : ℚ)) ∈ V :=
        Submodule.subset_span ⟨⟨dbl e, hMem⟩, rfl⟩
      have hRep : Pi.single i (1 : ℚ) = (1 / 2 : ℚ) • (fun j => ((dbl e j : ℤ) : ℚ)) := by
        funext j
        by_cases h : j = i
        · subst j; norm_num [dbl, e]
        · simp [Pi.single_eq_of_ne h, dbl, e]
      rw [hRep]
      exact V.smul_mem _ hv
    have hExpand : v = ∑ i, v i • Pi.single i (1 : ℚ) := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, eq_comm (a := j)]
    rw [hExpand]
    exact V.sum_mem fun i _ => V.smul_mem _ (hb i)
  · let i₀ : ι := Classical.choice inferInstance
    let ω : ι → ℝ := Pi.single i₀ Real.pi
    have hdot (n : ι → ℤ) : ∑ i, ω i * latticeCast n i = Real.pi * n i₀ := by
      simp [ω, latticeCast, Pi.single_apply]
    refine ⟨ω, ?_, Pi.single i₀ 1, ?_⟩
    · rintro _ ⟨n, rfl⟩
      rw [windingCharacter, windingPhase, hdot]
      have hh : Real.pi * ((dbl n i₀ : ℤ) : ℝ) = 2 * Real.pi * (n i₀ : ℝ) := by
        simp only [dbl, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Int.cast_mul, Int.cast_ofNat]
        ring
      rw [hh, Circle.exp_two_pi_mul_int]
    · rw [windingCharacter, windingPhase, hdot]
      simp only [Pi.single_eq_same, Int.cast_one, mul_one]
      intro h
      have hc := congrArg (fun c : Circle => (c : ℂ)) h
      simp only [Circle.coe_exp, Circle.coe_one, Complex.exp_pi_mul_I] at hc
      norm_num at hc

omit [Fintype ι] in
/-- In the physical lift, a nonzero initial Bloch wave and its constant
multiple cannot carry a nontrivially incremented character. -/
theorem bloch_character_incompatible_with_nonzero_multiple
    {X : Type*} (shift : (ι → ℤ) → X → X) (base χ : (ι → ℤ) → Circle)
    (f g : X → ℂ) (c : ℂ) (hc : c ≠ 0) (x₀ : X) (hf₀ : f x₀ ≠ 0)
    (hBase : ∀ n x, f (shift n x) = (base n : ℂ) * f x)
    (hNew : ∀ n x, g (shift n x) = ((base n * χ n : Circle) : ℂ) * g x)
    (hχ : ∃ n, χ n ≠ 1) (he : ∀ x, g x = c * f x) : False := by
  obtain ⟨n, hn⟩ := hχ
  have h := hNew n x₀
  rw [he, hBase, he, Circle.coe_mul] at h
  have hb : (base n : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hx : (base n : ℂ) * (c * f x₀) ≠ 0 := mul_ne_zero hb (mul_ne_zero hc hf₀)
  have h' : ((base n : ℂ) * (c * f x₀)) * (1 : ℂ) = ((base n : ℂ) * (c * f x₀)) * (χ n : ℂ) := by
    linear_combination h
  exact hn (Subtype.ext ((mul_left_cancel₀ hx h').symm.trans Circle.coe_one.symm))

end PeriodicAcoustic.NodalWinding
