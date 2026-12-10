import PeriodicAcoustic.Class60SignedPhysicalEntry
import PeriodicAcoustic.Class60FiniteShell
import PeriodicAcoustic.Class60MaterialConvolution

/-! The central physical signed matrix has bounded entries, and the part
of the central slab on the transverse shell is finite. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

private theorem stationaryShifts_neg_mem (A : TrigTensor) {g : Index}
    (hg : g ∈ stationaryShifts A) : -g ∈ stationaryShifts A := by
  simp only [stationaryShifts, Finset.mem_insert, Finset.mem_union] at hg ⊢
  rcases hg with rfl | hg | hg
  · exact Or.inl (neg_zero)
  · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ hg))
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hg
    exact Or.inr (Or.inl (by simpa only [neg_neg] using hr))

theorem stationarySignedFourierEntry_norm_le_center (A : TrigTensor) (a θ R : ℝ)
    (hθ : 0 < θ) (n g : Index) (hg : g ∈ stationaryShifts A)
    (hn : |(n 0 : ℝ)| ≤ R) (hm : |((n - g) 0 : ℝ)| ≤ R) :
    ‖stationarySignedFourierEntry A a θ n (n - g)‖ ≤ stationaryCentralRowCap A a θ R / θ := by
  rw [stationarySignedFourierEntry_eq_pair A a θ hθ.ne', norm_div]
  let K := stationaryCentralRowCap A a θ R
  have hs (r : ℤ) : ‖(axialMomentumSign a r : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, axialMomentumSign]
    split <;> norm_num
  have hd : ‖(2 : ℂ) * Complex.I * (θ : ℂ)‖ = 2 * θ := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ]
  have hn' := stationaryAxialEntry_norm_le_centralRowCap A a θ R n g hn hg
  have hm' := stationaryAxialEntry_norm_le_centralRowCap A a θ R (n - g) (-g) hm
    (stationaryShifts_neg_mem A hg)
  rw [sub_neg_eq_add, sub_add_cancel] at hm'
  rw [hd]
  calc
    _ ≤ (K + K) / (2 * θ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (norm_sub_le _ _).trans ?_
      simpa only [norm_mul, Complex.norm_conj, hs, one_mul] using add_le_add hn' hm'
    _ = _ := by dsimp only [K]; field_simp; ring

/-- The centered Fourier modes on the anisotropic transverse shell can
be represented by a finite set of full three-dimensional mode labels. -/
theorem exists_centralShellModes (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (β : Fin 2 → ℝ) (e L R : ℝ) :
    ∃ F : Finset Index, ∀ n : Index, n ∈ F ↔ |(n 0 : ℝ)| ≤ R ∧ anisotropicShell C β e L (Fin.tail n) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let T : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
  let U : Set TransverseLattice := {m | anisotropicShell C β e L m}
  let _ : Fintype T := (Set.finite_Icc _ _).fintype
  let _ : Fintype U := (anisotropicShell_finite C hC hpos β e L).fintype
  let lift : T × U → Index := fun x => Fin.cons x.1.val x.2.val
  have hfin : {n : Index | |(n 0 : ℝ)| ≤ R ∧ anisotropicShell C β e L (Fin.tail n)}.Finite := by
    refine (Set.finite_range lift).subset ?_
    intro n hn
    have hn' : |(n 0 : ℝ)| ≤ R ∧ anisotropicShell C β e L (Fin.tail n) := hn
    have hnr : |(n 0 : ℝ)| ≤ (N : ℝ) := hn'.1.trans hN.le
    have hni : |n 0| ≤ (N : ℤ) := by exact_mod_cast hnr
    exact ⟨(⟨n 0, abs_le.mp hni⟩, ⟨Fin.tail n, hn'.2⟩), Fin.cons_self_tail n⟩
  exact ⟨hfin.toFinset, fun n => hfin.mem_toFinset⟩

/-- On finitely supported sequences the full signed Fourier form is
exactly the finite matrix form used in the shell test. -/
theorem stationarySignedFourierForm_eq_finite_of_support (A : TrigTensor) (a θ : ℝ)
    (F : Finset Index) (f : Index → ℂ) (hf : ∀ n ∉ F, f n = 0) :
    stationarySignedFourierForm A a θ f = stationarySignedFiniteForm A a θ F f := by
  classical
  let q (n m : Index) := (conj (f n) * stationarySignedFourierEntry A a θ n m * f m).re
  change (∑ g ∈ stationaryShifts A, ∑' n : Index, q n (n - g)) = ∑ n ∈ F, ∑ m ∈ F, q n m
  have hzero (n m : Index) (h : m ∉ A.outgoing n) : q n m = 0 := by
    have hg : n - m ∉ stationaryShifts A := by
      intro hg
      apply h
      rw [← stationaryShifts_image]
      exact Finset.mem_image.mpr ⟨n - m, hg, sub_sub_cancel _ _⟩
    simp only [q, stationarySignedFourierEntry, stationaryCoefficient_eq_zero_outside A _ hg,
      mul_zero, zero_mul, Complex.zero_re]
  calc
    _ = ∑ g ∈ stationaryShifts A, ∑ n ∈ F, q n (n - g) := by
      apply Finset.sum_congr rfl
      intro g _
      apply tsum_eq_sum
      intro n hn
      simp only [q, hf n hn, map_zero, zero_mul, Complex.zero_re]
    _ = ∑ n ∈ F, ∑ g ∈ stationaryShifts A, q n (n - g) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have h₀ : (∑ g ∈ stationaryShifts A, q n (n - g)) = ∑ m ∈ A.outgoing n, q n m := by
        rw [← stationaryShifts_image, Finset.sum_image (fun _ _ _ _ h => sub_right_inj.mp h)]
      have h₁ : (∑ m ∈ A.outgoing n ∩ F, q n m) = ∑ m ∈ A.outgoing n, q n m := by
        apply Finset.sum_subset Finset.inter_subset_left
        intro m hm hmf
        have hm' : m ∉ F := fun he => hmf (Finset.mem_inter.mpr ⟨hm, he⟩)
        simp only [q, hf m hm', mul_zero, Complex.zero_re]
      have h₂ : (∑ m ∈ A.outgoing n ∩ F, q n m) = ∑ m ∈ F, q n m :=
        Finset.sum_subset Finset.inter_subset_right (fun m hm hmf =>
          hzero n m (fun ha => hmf (Finset.mem_inter.mpr ⟨ha, hm⟩)))
      exact h₀.trans (h₁.symm.trans h₂)

end PeriodicAcoustic.Class60
