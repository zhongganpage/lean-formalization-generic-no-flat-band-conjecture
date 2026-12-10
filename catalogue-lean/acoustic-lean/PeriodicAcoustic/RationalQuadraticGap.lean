import PeriodicAcoustic.CompactSpectralSeparation

/-! A modular all-energy gap for a rational stiffness in the constant Fourier basis. -/

noncomputable section
open Set
namespace PeriodicAcoustic

/-- A denominator p in a single normalized phase coordinate distinguishes
the integer quadratic values modulo p. This produces an all-energy bound,
including for singular or indefinite integer matrices. -/
private def integerQuadratic (M : Fin 3→Fin 3→ℤ) (n : Index) : ℤ :=
  ∑ i,∑ j,M i j*(n i*n j)

private def shiftedIntegerIndex (p : ℕ) (n : Index) (i : Fin 3) : ℤ :=
  (p:ℤ)*n i + if i=0 then 1 else 0

private theorem integerQuadratic_residue (M : Fin 3→Fin 3→ℤ) (p : ℕ) (m n : Index)
    (hp : ¬ (p:ℤ) ∣ M 0 0) :
    1 ≤ |(p:ℤ)^2 * integerQuadratic M m - integerQuadratic M (shiftedIntegerIndex p n)| := by
  let L : ℤ := ∑ j, (M 0 j + M j 0)*n j
  have hs : integerQuadratic M (shiftedIntegerIndex p n) =
      (p:ℤ)^2*integerQuadratic M n + (p:ℤ)*L + M 0 0 := by
    simp [integerQuadratic,shiftedIntegerIndex,L,Fin.sum_univ_three]; ring
  have hz : (p:ℤ)^2*integerQuadratic M m - integerQuadratic M (shiftedIntegerIndex p n) ≠ 0 := by
    intro h
    apply hp
    refine ⟨(p:ℤ)*(integerQuadratic M m - integerQuadratic M n)-L,?_⟩
    rw [hs] at h; linear_combination -h
  exact Int.add_one_le_iff.mpr (abs_pos.mpr hz)

def rationalComparisonPhase (p : ℕ) : Phase := fun i => if i=0 then 2*Real.pi/(p:ℝ) else 0

private theorem integerQuadratic_physical (M : Fin 3→Fin 3→ℤ) (c : ℝ)
    (n h : Index) (k : Phase) (s : ℝ) (hcoord : ∀ i, momentum k n i = s*(h i:ℝ)) :
    constantModeEnergy (fun i j=>c*(M i j:ℝ)) k n = c*s^2*(integerQuadratic M h:ℝ) := by
  simp only [constantModeEnergy,integerQuadratic,hcoord,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem rationalMatrix_phase_distance (M : Fin 3→Fin 3→ℤ) (c : ℝ) (p : ℕ) (hpos : 0<p)
    (hp : ¬ (p:ℤ) ∣ M 0 0) (m n : Index) :
    |c| * (2*Real.pi/(p:ℝ))^2 ≤
      |constantModeEnergy (fun i j=>c*(M i j:ℝ)) 0 m -
        constantModeEnergy (fun i j=>c*(M i j:ℝ)) (rationalComparisonPhase p) n| := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  let s := 2*Real.pi/(p:ℝ)
  have hzero i : momentum 0 m i = (2*Real.pi)*(m i:ℝ) := by simp [momentum]
  have hfrac i : momentum (rationalComparisonPhase p) n i = s*(shiftedIntegerIndex p n i:ℝ) := by
    by_cases h : i=0 <;> simp [momentum,rationalComparisonPhase,shiftedIntegerIndex,h,s] <;> field_simp
  rw [integerQuadratic_physical M c m m 0 _ hzero,
    integerQuadratic_physical M c n (shiftedIntegerIndex p n) _ s hfrac]
  have he : c*(2*Real.pi)^2*(integerQuadratic M m:ℝ) -
      c*s^2*(integerQuadratic M (shiftedIntegerIndex p n):ℝ) =
    c*s^2*((((p:ℤ)^2*integerQuadratic M m-integerQuadratic M (shiftedIntegerIndex p n)):ℤ):ℝ) := by
    dsimp [s]; push_cast; field_simp
  rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s)]
  have hd : (1:ℝ) ≤ |((((p:ℤ)^2*integerQuadratic M m-integerQuadratic M (shiftedIntegerIndex p n)):ℤ):ℝ)| := by
    exact_mod_cast integerQuadratic_residue M p m n hp
  exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg c) (sq_nonneg s)) hd

/-- With p=1+|M₁₁| the gap is explicit and strictly positive for c≠0.
Every rational matrix has a common rational scaling of an integer matrix. -/
theorem rationalMatrix_all_energy_gap (M : Fin 3→Fin 3→ℤ) (hm : M 0 0≠0) (c : ℝ) (hc : c≠0) :
    let p := (M 0 0).natAbs+1
    let B := fun i j => c*(M i j:ℝ)
    0 < |c| * (2*Real.pi/(p:ℝ))^2/2 ∧ ∀ E,
      eitherSpectralGap (range (constantModeEnergy B 0)) (range (constantModeEnergy B (rationalComparisonPhase p)))
        E (|c| * (2*Real.pi/(p:ℝ))^2/2) := by
  let p := (M 0 0).natAbs+1
  have hp : 0<p := Nat.succ_pos _
  have hdiv : ¬ (p:ℤ) ∣ M 0 0 := by
    intro hd
    have h := Int.natAbs_le_of_dvd_ne_zero hd hm
    change p ≤ (M 0 0).natAbs at h
    exact (Nat.not_succ_le_self _) h
  have hδ : 0 < |c| * (2*Real.pi/(p:ℝ))^2/2 := by positivity
  refine ⟨hδ,fun E => ?_⟩
  by_contra! h
  change ¬ (_ ∨ _) at h
  push Not at h
  obtain ⟨⟨x,⟨m,rfl⟩,hmE⟩,⟨y,⟨n,rfl⟩,hnE⟩⟩ := h
  have hd := rationalMatrix_phase_distance M c p hp hdiv m n
  have ht := abs_sub_le (constantModeEnergy (fun i j => c*(M i j:ℝ)) 0 m) E
    (constantModeEnergy (fun i j => c*(M i j:ℝ)) (rationalComparisonPhase p) n)
  rw [abs_sub_comm E] at ht
  linarith only [hd,ht,hmE,hnE]

/-- The literal rational-entry array version, with an automatically
chosen rational phase and a single positive gap on the whole real axis. -/
theorem rationalEntryMatrix_global_gap (B : Fin 3→Fin 3→ℚ) (hB : B 0 0 ≠ 0) :
    ∃ p : ℕ, 0<p ∧ ∃ δ>0, ∀ E, eitherSpectralGap
      (range (constantModeEnergy (fun i j => (B i j:ℝ)) 0))
      (range (constantModeEnergy (fun i j => (B i j:ℝ)) (rationalComparisonPhase p))) E δ := by
  let D := ∏ i, ∏ j,(B i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (B i j).den_pos
  have hd (i j : Fin 3) : (B i j).den ∣ D :=
    (Finset.dvd_prod_of_mem (fun j => (B i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j,(B i j).den) (Finset.mem_univ i))
  choose L hL using hd
  let M := fun i j => (B i j).num * (L i j:ℤ)
  have hd' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  have he (i j : Fin 3) : (B i j:ℝ) = (D:ℝ)⁻¹*(M i j:ℝ) := by
    have hdj : ((B i j).den:ℝ) ≠ 0 := by exact_mod_cast (B i j).den_pos.ne'
    have hreal : (D:ℝ) = ((B i j).den:ℝ)*(L i j:ℝ) := by exact_mod_cast hL i j
    simp only [Rat.cast_def,M,Int.cast_mul,Int.cast_natCast]
    field_simp
    linear_combination (((B i j).num:ℝ))*hreal
  have hM : M 0 0≠0 := by
    intro hz; have h := he 0 0
    rw [hz,Int.cast_zero,mul_zero] at h
    exact hB (by exact_mod_cast h)
  let p := (M 0 0).natAbs+1
  have hh := rationalMatrix_all_energy_gap M hM _ (inv_ne_zero hd')
  refine ⟨p,Nat.succ_pos _,_,hh.1,?_⟩
  simpa only [he] using hh.2

end PeriodicAcoustic
