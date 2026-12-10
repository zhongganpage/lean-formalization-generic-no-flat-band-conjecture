import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Separation of the periodic and antiperiodic energies of a scalar weighted
Sturm–Liouville equation by its conserved complex Wronskian. -/

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace PeriodicAcoustic

abbrev AxialState := ℂ × ℂ

/-- In the physical state `(u,p)` with `p=b u'`, the equations are
`u'=p/b` and `p'=-E ρ u`. Here `a=1/b`. -/
def axialProfileRhs (a q : ℝ → ℂ) (t : ℝ) (v : AxialState) : AxialState :=
  (a t * v.2, q t * v.1)

/-- The state rotates by `z` over one cell. This imposes the same boundary
condition on the value and on the flux. -/
def AxialProfileMode (a q : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ u : ℝ → AxialState, (∃ t ∈ Icc (0 : ℝ) 1, u t ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (axialProfileRhs a q t (u t)) (Icc 0 1) t) ∧
    u 1 = z • u 0

private theorem axialProfile_rhs_lipschitz {a q : ℝ → ℂ} {C : ℝ≥0} (t : ℝ)
    (ha : ‖a t‖ ≤ C) (hq : ‖q t‖ ≤ C) : LipschitzWith C (axialProfileRhs a q t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  change max ‖a t * x.2 - a t * y.2‖ ‖q t * x.1 - q t * y.1‖ ≤
    (C : ℝ) * max ‖x.1 - y.1‖ ‖x.2 - y.2‖
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, max_le_iff]
  exact ⟨mul_le_mul ha (le_max_right _ _) (norm_nonneg _) C.2,
    mul_le_mul hq (le_max_left _ _) (norm_nonneg _) C.2⟩

private theorem axialProfile_unique {a q : ℝ → ℂ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    {u v : ℝ → AxialState}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (axialProfileRhs a q t (u t)) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (axialProfileRhs a q t (v t)) (Icc 0 1) t)
    (he : u 0 = v 0) : EqOn u v (Icc 0 1) := by
  obtain ⟨C, hCa⟩ := (isCompact_Icc.image_of_continuousOn ha.norm).bddAbove
  obtain ⟨D, hDq⟩ := (isCompact_Icc.image_of_continuousOn hq.norm).bddAbove
  let K : ℝ≥0 := ⟨max (max C D) 0, le_max_right _ _⟩
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := K) (v := axialProfileRhs a q)
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    exact (axialProfile_rhs_lipschitz t
      ((hCa ⟨t,ht',rfl⟩).trans ((le_max_left C D).trans (le_max_left _ _)))
      ((hDq ⟨t,ht',rfl⟩).trans ((le_max_right C D).trans (le_max_left _ _)))).lipschitzOnWith
  · exact fun t ht => (hu t ht).continuousWithinAt
  · intro t ht
    apply ((hu t (Ico_subset_Icc_self ht)).mono (inter_subset_left : Icc (0 : ℝ) 1 ∩ Ici t ⊆ _)).congr_set
    filter_upwards [gt_mem_nhds ht.2] with s hs
    exact propext ⟨fun h => h.2, fun h => ⟨⟨ht.1.trans h, hs.le⟩,h⟩⟩
  · exact fun _ _ => trivial
  · exact fun t ht => (hv t ht).continuousWithinAt
  · intro t ht
    apply ((hv t (Ico_subset_Icc_self ht)).mono (inter_subset_left : Icc (0 : ℝ) 1 ∩ Ici t ⊆ _)).congr_set
    filter_upwards [gt_mem_nhds ht.2] with s hs
    exact propext ⟨fun h => h.2, fun h => ⟨⟨ht.1.trans h, hs.le⟩,h⟩⟩
  · exact fun _ _ => trivial
  · exact he

private theorem axialProfile_nonzero_initial {a q : ℝ → ℂ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    {u : ℝ → AxialState}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (axialProfileRhs a q t (u t)) (Icc 0 1) t)
    (hn : ∃ t ∈ Icc (0 : ℝ) 1, u t ≠ 0) : u 0 ≠ 0 := by
  intro h₀
  obtain ⟨t,ht,hn⟩ := hn
  exact hn (axialProfile_unique ha hq (v := fun _ => 0) hu
    (fun t _ => by
      have hz : axialProfileRhs a q t 0 = 0 := by
        apply Prod.ext <;> simp [axialProfileRhs]
      rw [hz]
      exact hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : AxialState)) h₀ ht)

private def axialWronskian (u v : ℝ → AxialState) (t : ℝ) : ℂ :=
  (u t).1 * (v t).2 - (v t).1 * (u t).2

private theorem axialWronskian_eq {a q : ℝ → ℂ} {u v : ℝ → AxialState}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (axialProfileRhs a q t (u t)) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (axialProfileRhs a q t (v t)) (Icc 0 1) t) :
    axialWronskian u v 1 = axialWronskian u v 0 := by
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (axialWronskian u v) 0 (Icc 0 1) t := by
    have hfst {f : ℝ → AxialState} {d : AxialState} (h : HasDerivWithinAt f d (Icc 0 1) t) :
        HasDerivWithinAt (fun s => (f s).1) d.1 (Icc 0 1) t :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t h
    have hsnd {f : ℝ → AxialState} {d : AxialState} (h : HasDerivWithinAt f d (Icc 0 1) t) :
        HasDerivWithinAt (fun s => (f s).2) d.2 (Icc 0 1) t :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t h
    have h := ((hfst (hu t ht)).mul (hsnd (hv t ht))).sub ((hfst (hv t ht)).mul (hsnd (hu t ht)))
    convert h using 1 <;> first | rfl | (simp only [axialProfileRhs]; ring)
  have hc : ContinuousOn (axialWronskian u v) (Icc (0 : ℝ) 1) := fun t ht => (hW t ht).continuousWithinAt
  have hW' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (axialWronskian u v) 0 (Ioi t) t :=
    ((hW t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hc hW'
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 1)
  exact sub_eq_zero.mp (by simpa using h.symm)

private theorem axialProfile_scalar_multiple {x y : AxialState} (hx : x ≠ 0)
    (hW : x.1 * y.2 - y.1 * x.2 = 0) : ∃ c : ℂ, c • x = y := by
  have he := sub_eq_zero.mp hW
  by_cases h : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun z => hx (Prod.ext h z)
    have hy : y.1 = 0 := by simpa [h,h₂] using he.symm
    refine ⟨y.2 / x.2, Prod.ext ?_ ?_⟩
    · simp [h,hy]
    · simpa using div_mul_cancel₀ y.2 h₂
  · refine ⟨y.1 / x.1, Prod.ext ?_ ?_⟩
    · simpa using div_mul_cancel₀ y.1 h
    · change (y.1 / x.1) * x.2 = y.2
      calc
        (y.1 / x.1) * x.2 = (y.1 * x.2) / x.1 := by ring
        _ = y.2 := (div_eq_iff h).mpr (he.symm.trans (mul_comm _ _))

/-- A determinant-one two-dimensional evolution cannot have two Bloch
multipliers whose product differs from one. In particular `1` and `-1`
cannot occur at the same energy. -/
theorem axialProfile_not_modes_of_mul_ne_one {a q : ℝ → ℂ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    {z w : ℂ} (hzw : z * w ≠ 1) (hne : z ≠ w) :
    ¬ (AxialProfileMode a q z ∧ AxialProfileMode a q w) := by
  rintro ⟨⟨u, hun, hu, hu1⟩, ⟨v, hvn, hv, hv1⟩⟩
  have hW := axialWronskian_eq hu hv
  have hM : axialWronskian u v 1 = (z*w) * axialWronskian u v 0 := by
    simp only [axialWronskian, hu1, hv1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hZ : axialWronskian u v 0 = 0 := by
    have h := hM.symm.trans hW
    have h' : (z*w-1) * axialWronskian u v 0 = 0 := by rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hzw)
  obtain ⟨c,hc⟩ := axialProfile_scalar_multiple (axialProfile_nonzero_initial ha hq hu hun) hZ
  have hcu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => c • u s) (axialProfileRhs a q t (c • u t)) (Icc 0 1) t := by
    have h : c • axialProfileRhs a q t (u t) = axialProfileRhs a q t (c • u t) := by
      apply Prod.ext <;> simp only [axialProfileRhs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    exact h ▸ (hu t ht).const_smul c
  have hV : c • u 1 = v 1 := axialProfile_unique ha hq hcu hv hc (by simp)
  have he : z • v 0 = w • v 0 := by simpa [hu1, hv1, smul_comm c z, hc] using hV
  exact hne (smul_left_injective ℂ (axialProfile_nonzero_initial ha hq hv hvn) he)

/-- The periodic and antiperiodic fibres of `-(b u')'=E ρ u` are disjoint
for every positive continuous stiffness and continuous density. -/
theorem axialProfile_periodic_antiperiodic_disjoint (b ρ : ℝ → ℝ) (E : ℝ)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < b t)
    (hρ : ContinuousOn ρ (Icc (0 : ℝ) 1)) :
    ¬ (AxialProfileMode (fun t => (b t : ℂ)⁻¹) (fun t => -(E : ℂ) * (ρ t : ℂ)) 1 ∧
      AxialProfileMode (fun t => (b t : ℂ)⁻¹) (fun t => -(E : ℂ) * (ρ t : ℂ)) (-1)) := by
  apply axialProfile_not_modes_of_mul_ne_one
  · exact (Complex.continuous_ofReal.comp_continuousOn hb).inv₀
      (fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht).ne')
  · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hρ)
  · norm_num
  · norm_num

end PeriodicAcoustic
