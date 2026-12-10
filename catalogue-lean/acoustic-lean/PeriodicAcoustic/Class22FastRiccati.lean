import PeriodicAcoustic.Class22FastGauge

/-! The scalar Riccati equation and its axial average commute with
integer repetition. The resulting angular gauge allowances fit into
any fixed positive widths for sufficiently large winding. -/

noncomputable section

open MeasureTheory Set

namespace PeriodicAcoustic.Class22

def fastRiccatiRoot (R : ℝ → ℂ → (Fin 2 → ℂ) → ℂ) (N : ℕ)
    (h : ℝ) (z : ℂ) (ξ : Fin 2 → ℂ) : ℂ :=
  R ((N : ℝ)*h) ((N : ℂ)*z) ξ

theorem fastRiccatiRoot_equation
    (R : ℝ → ℂ → (Fin 2 → ℂ) → ℂ) (V : ℂ → (Fin 2 → ℂ) → ℂ)
    (N : ℕ) (h : ℝ) (z : ℂ) (ξ : Fin 2 → ℂ) (d : ℂ)
    (hD : HasDerivAt (fun w => R ((N : ℝ)*h) w ξ) d ((N : ℂ)*z))
    (hEq : (((N : ℝ)*h : ℝ) : ℂ)*d = R ((N : ℝ)*h) ((N : ℂ)*z) ξ ^ 2-V ((N : ℂ)*z) ξ) :
    HasDerivAt (fun w => fastRiccatiRoot R N h w ξ) (d*(N : ℂ)) z ∧
      (h : ℂ)*(d*(N : ℂ)) = fastRiccatiRoot R N h z ξ ^ 2-V ((N : ℂ)*z) ξ := by
  have hScale : HasDerivAt (fun w : ℂ => (N : ℂ)*w) (N : ℂ) z := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id z).const_mul (N : ℂ)
  constructor
  · simpa only [fastRiccatiRoot,Function.comp_def] using! hD.comp z hScale
  · simp only [fastRiccatiRoot] at *
    rw [← hEq,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring

theorem fastRiccatiRoot_average
    (R : ℝ → ℂ → (Fin 2 → ℂ) → ℂ) {N : ℕ} (hN : 0 < N) (h : ℝ)
    (ξ : Fin 2 → ℂ)
    (hC : Continuous (fun t : ℝ => R ((N : ℝ)*h) t ξ))
    (hP : Function.Periodic (fun t : ℝ => R ((N : ℝ)*h) t ξ) 1) :
    (∫ t in (0 : ℝ)..1, fastRiccatiRoot R N h t ξ) =
      ∫ t in (0 : ℝ)..1, R ((N : ℝ)*h) t ξ := by
  simpa only [fastRiccatiRoot,Complex.ofReal_mul,Complex.ofReal_natCast] using
    fastPeriodicAverage (fun t : ℝ => R ((N : ℝ)*h) t ξ) hC hP hN

theorem exists_fastGauge_width_margin (K ρ : Fin 2 → ℝ) (hρ : ∀ j, 0 < ρ j) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ j, K j/(N : ℝ) < ρ j/2 := by
  let M := max (2*K 0/ρ 0) (2*K 1/ρ 1)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 0 M)
  have hN₀R : (0 : ℝ) < N₀ := (le_max_left _ _).trans_lt hN₀
  have hN₀N : 0 < N₀ := by exact_mod_cast hN₀R
  refine ⟨N₀,hN₀N,fun N hN j => ?_⟩
  have hNN : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hNR : (0 : ℝ) < N := hN₀R.trans_le hNN
  have hK : 2*K j/ρ j ≤ M := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h := (div_lt_iff₀ (hρ j)).mp
    (hK.trans_lt ((le_max_right _ _).trans_lt (hN₀.trans_le hNN)))
  apply (div_lt_iff₀ hNR).mpr
  nlinarith only [h]

end PeriodicAcoustic.Class22

