import PeriodicAcoustic.Class60AnisotropicShell

/-! A positive definite constant transverse matrix gives a finite
lattice shell for every fixed real phase and finite energy window. -/

noncomputable section

namespace PeriodicAcoustic.Class60

theorem transverseTrace_pos (C : Fin 2 → Fin 2 → ℝ)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x) :
    0 < C 0 0 + C 1 1 := by
  have hx : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 2)
    norm_num at hh
  have hy : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have hh := congrFun h (1 : Fin 2)
    norm_num at hh
  have h₁ : 0 < C 0 0 := by simpa [transverseBilinear] using hpos _ hx
  have h₂ : 0 < C 1 1 := by simpa [transverseBilinear] using hpos _ hy
  exact add_pos h₁ h₂

/-- An explicit Euclidean coercivity constant, obtained by completing
the square once with each pivot. -/
theorem transverseRadius_le_bilinear (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (x : Fin 2 → ℝ) :
    transverseMatrixDet C * (x 0 ^ 2 + x 1 ^ 2) ≤
      (C 0 0 + C 1 1) * transverseBilinear C x x := by
  have h₀ : C 0 0 * transverseBilinear C x x =
      (C 0 0 * x 0 + C 0 1 * x 1) ^ 2 + transverseMatrixDet C * x 1 ^ 2 := by
    simp only [transverseBilinear, transverseMatrixDet, hC 1 0]
    ring
  have h₁ : C 1 1 * transverseBilinear C x x =
      (C 1 1 * x 1 + C 0 1 * x 0) ^ 2 + transverseMatrixDet C * x 0 ^ 2 := by
    simp only [transverseBilinear, transverseMatrixDet, hC 1 0]
    ring
  nlinarith only [h₀, h₁, sq_nonneg (C 0 0 * x 0 + C 0 1 * x 1),
    sq_nonneg (C 1 1 * x 1 + C 0 1 * x 0)]

theorem anisotropicShell_finite (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (β : Fin 2 → ℝ) (e L : ℝ) : {m | anisotropicShell C β e L m}.Finite := by
  let K := (C 0 0 + C 1 1) * (|e| + |L|) / transverseMatrixDet C
  have hd := transverseMatrixDet_pos C hC hpos
  have ht := transverseTrace_pos C hpos
  have hK : 0 ≤ K := by
    unfold K
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt K + (|β 0| + |β 1|))
  let T : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
  let _ : Fintype T := (Set.finite_Icc _ _).fintype
  let lift : (Fin 2 → T) → TransverseLattice := fun x i => (x i).val
  refine (Set.finite_range lift).subset ?_
  intro m hm
  let x := stationaryTransverseMomentum β m
  have hE : stationaryTransverseEnergy C β m ≤ |e| + |L| := by
    have hm' : |stationaryTransverseEnergy C β m - e| ≤ L := hm
    have he := (abs_le.mp hm').2
    linarith only [he, le_abs_self e, le_abs_self L]
  have hrad : x 0 ^ 2 + x 1 ^ 2 ≤ K := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm (x 0 ^ 2 + x 1 ^ 2)]
    exact (transverseRadius_le_bilinear C hC x).trans
      (mul_le_mul_of_nonneg_left ((stationaryTransverseEnergy_eq_bilinear C β m).symm ▸ hE) ht.le)
  have hcoord (i : Fin 2) : |x i| ≤ Real.sqrt K := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hK]
    fin_cases i
    · change x 0 ^ 2 ≤ K
      linarith only [hrad, sq_nonneg (x 1)]
    · change x 1 ^ 2 ≤ K
      linarith only [hrad, sq_nonneg (x 0)]
  have hβ (i : Fin 2) : |β i| ≤ |β 0| + |β 1| := by
    fin_cases i
    · change |β 0| ≤ _
      linarith only [abs_nonneg (β 1)]
    · change |β 1| ≤ _
      linarith only [abs_nonneg (β 0)]
  have hb (i : Fin 2) : |m i| ≤ (N : ℤ) := by
    have h : |(m i : ℝ)| ≤ |x i| + |β i| := by
      simpa only [x, stationaryTransverseMomentum, add_neg_cancel_right, abs_neg]
        using abs_add_le (x i) (-(β i))
    have h' := (h.trans (add_le_add (hcoord i) (hβ i))).trans hN.le
    exact_mod_cast h'
  exact ⟨fun i => ⟨m i, abs_le.mp (hb i)⟩, rfl⟩

end PeriodicAcoustic.Class60
