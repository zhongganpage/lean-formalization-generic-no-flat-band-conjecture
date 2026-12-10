import PeriodicAcoustic.RationalSchurGramExtraction
import PeriodicAcoustic.WeightedComplexSchurInterval

/-! A strict mass-weighted Schur comparison leaves rational slack for
nearby residuals, for the effective lower bound at a nearby midpoint,
and for the effective difference between any two nearby points. -/

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

theorem exists_normalized_schur_margin_neighborhood {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (l r : P → ℝ) (Γ : P → V →L[ℂ] V) (p : P) {C m : ℝ}
    (hC : 0 < C) (hl₀ : 0 ≤ l p) (hr₀ : 0 ≤ r p)
    (hl : Continuous l) (hr : Continuous r) (hΓ : Continuous Γ)
    (hLower : ∀ v, m*‖v‖ ≤ ‖Γ p v‖) (hMargin : l p*r p < m) :
    ∃ L R G D : ℚ, 0 < L ∧ 0 < R ∧ 0 < G ∧ 0 < D ∧ L*R < G-D ∧
      ∃ U ∈ 𝓝 p,
        (∀ x ∈ U, l x ≤ Real.sqrt C*(L : ℝ) ∧ r x ≤ Real.sqrt C*(R : ℝ) ∧
          ∀ v, (C*(G : ℝ))*‖v‖ ≤ ‖Γ x v‖) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖Γ x-Γ y‖ ≤ C*(D : ℝ) := by
  let s := Real.sqrt C
  have hs : 0 < s := Real.sqrt_pos.mpr hC
  have hss : s*s = C := by rw [← pow_two]; exact Real.sq_sqrt hC.le
  have hm : (l p/s)*(r p/s) < m/C := by
    rw [div_mul_div_comm, hss]
    exact div_lt_div_of_pos_right hMargin hC
  obtain ⟨L,R,G,hL,hR,hG,hLR⟩ :=
    RationalTrigTensor.exists_rational_product_margin (div_nonneg hl₀ hs.le) (div_nonneg hr₀ hs.le) hm
  have hL₀ : 0 < L := by exact_mod_cast (div_nonneg hl₀ hs.le).trans_lt hL
  have hR₀ : 0 < R := by exact_mod_cast (div_nonneg hr₀ hs.le).trans_lt hR
  have hG₀ : 0 < G := (mul_pos hL₀ hR₀).trans hLR
  let D : ℚ := (G-L*R)/2
  have hD₀ : 0 < D := div_pos (sub_pos.mpr hLR) (by norm_num)
  have hD : L*R < G-D := by dsimp [D]; linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD₀
  have hlp : l p < s*(L : ℝ) := by simpa [mul_comm s] using (div_lt_iff₀ hs).mp hL
  have hrp : r p < s*(R : ℝ) := by simpa [mul_comm s] using (div_lt_iff₀ hs).mp hR
  have hGp : C*(G : ℝ) < m := by simpa [mul_comm C] using (lt_div_iff₀ hC).mp hG
  let d := min (m-C*(G : ℝ)) (C*(D : ℝ)/2)
  have hd : 0 < d := lt_min (sub_pos.mpr hGp) (div_pos (mul_pos hC hDr) (by norm_num))
  let U := {x | l x < s*(L : ℝ)} ∩ {x | r x < s*(R : ℝ)} ∩ {x | ‖Γ x-Γ p‖ < d}
  have hU : U ∈ 𝓝 p := by
    refine inter_mem (inter_mem ((isOpen_lt hl continuous_const).mem_nhds hlp)
      ((isOpen_lt hr continuous_const).mem_nhds hrp)) ?_
    apply (isOpen_lt (hΓ.sub continuous_const).norm continuous_const).mem_nhds
    simpa using hd
  refine ⟨L,R,G,D,hL₀,hR₀,hG₀,hD₀,hD,U,hU,?_,?_⟩
  · intro x hx
    have hx' : (l x < s*(L : ℝ) ∧ r x < s*(R : ℝ)) ∧ ‖Γ x-Γ p‖ < d := hx
    refine ⟨hx'.1.1.le,hx'.1.2.le,fun v => ?_⟩
    have hdG : C*(G : ℝ) ≤ m-d := by
      have := min_le_left (m-C*(G : ℝ)) (C*(D : ℝ)/2)
      linarith
    exact (mul_le_mul_of_nonneg_right hdG (norm_nonneg v)).trans
      (ComplexResidual.lower_bound_of_operator_error (Γ p) (Γ x) hLower hx'.2.le v)
  · intro x hx y hy
    have hx' : ‖Γ x-Γ p‖ < d := hx.2
    have hy' : ‖Γ y-Γ p‖ < d := hy.2
    have hdD : d ≤ C*(D : ℝ)/2 := min_le_right _ _
    calc
      ‖Γ x-Γ y‖ ≤ ‖Γ x-Γ p‖ + ‖Γ p-Γ y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C*(D : ℝ) := by rw [norm_sub_rev (Γ p) (Γ y)]; linarith

end PeriodicAcoustic
