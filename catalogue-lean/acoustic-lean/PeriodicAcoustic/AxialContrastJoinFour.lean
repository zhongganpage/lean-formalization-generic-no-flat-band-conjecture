import PeriodicAcoustic.AxialHalfShell
import PeriodicAcoustic.FreeShellMaterialSaturation
import PeriodicAcoustic.FieldAERepresentative
import PeriodicAcoustic.ConstantTensor

/-! The endpoint join at ellipticity contrast four in Remark 043. At
each axial half-period phase, upper saturation fixes one material column.
Together the three columns force a scalar tensor almost everywhere. -/

noncomputable section

open Set MeasureTheory UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The axial lowest-shell gradient identifies one column of the material
at its saturation value. -/
theorem ae_material_column_of_axialHalfLowestShell {A : Field} {b : ℝ}
    (j : Fin 3) (u : FormVector (axialComparisonPhase j)) (hu : u.val ≠ 0)
    (hs : ∀ n ∉ axialHalfLowestShell j, mFourierCoeff u.val n = 0)
    (hmat : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, (A x i l : ℂ) * u.grad l x) = (b : ℂ) * u.grad i x) :
    ∀ᵐ x ∂(volume : Measure Cell), ∀ i, A x i j = if i = j then b else 0 := by
  filter_upwards [ae_axialHalfLowestShell_grad j u hu hs,hmat] with x hx hmx
  intro i
  have hi := hmx i
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hi
  · apply Complex.ofReal_injective
    apply mul_right_cancel₀ hx.1
    by_cases he : i = j
    · subst i
      simpa only [ite_true] using hi
    · simpa only [he,ite_false,Complex.ofReal_zero,zero_mul,hx.2 i he,mul_zero] using hi
  · intro l _ hlj
    rw [hx.2 l hlj,mul_zero]

/-- A field with upper saturation at all three axial phases must be a
scalar tensor almost everywhere. -/
theorem ae_scalar_of_axialHalfLowestShell_material {A : Field} {b : ℝ}
    (h : ∀ j, ∃ u : FormVector (axialComparisonPhase j), u.val ≠ 0 ∧
      (∀ n ∉ axialHalfLowestShell j, mFourierCoeff u.val n = 0) ∧
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ l, (A x i l : ℂ) * u.grad l x) = (b : ℂ) * u.grad i x) :
    A =ᵐ[volume] fun _ i j => if i = j then b else 0 := by
  have hc (j : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell), ∀ i, A x i j = if i = j then b else 0 := by
    obtain ⟨u,hu,hs,hm⟩ := h j
    exact ae_material_column_of_axialHalfLowestShell j u hu hs hm
  filter_upwards [ae_all_iff.mpr hc] with x hx
  exact funext (fun i => funext (fun j => hx j i))

private theorem constant_scalar_omits_one_quarter_first_periodic {b : ℝ} (hb : 0 < b)
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (hdiag : ∀ i j, B i j = if i = j then b else 0) :
    ¬ Present (constantTensor B hB).field 0 (b*Real.pi^2) := by
  intro hp
  obtain ⟨n,hn⟩ := (constantTensor_present_iff B hB 0 _).mp hp
  have hm : constantModeEnergy B 0 n = b * modeWeight 0 n := by
    rw [constantModeEnergy,modeWeight,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hdiag,pow_two]
    · intro j _ hj
      simp [hdiag,Ne.symm hj]
  rw [hm,periodic_weight_shell] at hn
  have hpa : b*Real.pi^2 ≠ 0 := mul_ne_zero hb.ne' (pow_ne_zero 2 Real.pi_ne_zero)
  have hn' : (b*Real.pi^2)*(4*(ResidualPilot.shell n : ℝ)) = (b*Real.pi^2)*1 := by
    linear_combination hn
  have hz : 4 * ResidualPilot.shell n = 1 := by
    exact_mod_cast mul_left_cancel₀ hpa hn'
  omega

/-- The joining energy at contrast four cannot be flat. The conclusion
requires only bounded coefficients with the stated pointwise material bounds. -/
theorem not_flat_fourfold_contrast_join (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ (4*a) * ∑ i, z i^2) :
    ¬ Flat A (4*a*Real.pi^2) := by
  intro hflat
  have hb : 0 < 4*a := by positivity
  have hlt : (4*a)*Real.pi^2 < a*(5*Real.pi^2) := by
    nlinarith only [mul_pos ha (sq_pos_of_pos Real.pi_pos)]
  have hscalar : A =ᵐ[volume] fun _ i j => if i = j then 4*a else 0 := by
    apply ae_scalar_of_axialHalfLowestShell_material
    intro j
    have h := saturation_between_free_shells_material_eigenvector A hA hsym ha hb hell hupper
      (axialComparisonPhase j) (axialHalfLowestShell j) (Real.pi^2) (5*Real.pi^2)
      (fun _ hn => (axialHalfLowestShell_modeWeight j hn).le)
      (fun _ hn => axialHalfLowestShell_exterior_modeWeight j hn)
      le_rfl hlt.le (hflat (axialComparisonPhase j))
    obtain ⟨_,u,hu,hs,hm⟩ := h.1 hlt
    refine ⟨u,hu,fun n hn => ?_,hm⟩
    by_contra hne
    exact hn (hs n hne).1
  let B (i j : Fin 3) : ℝ := if i = j then 4*a else 0
  have hB (i j : Fin 3) : B i j = B j i := by simp [B,eq_comm]
  have hAB : A =ᵐ[volume] (constantTensor B hB).field := by
    filter_upwards [hscalar] with x hx
    rw [hx]
    funext i j
    exact (constantTensor_field B hB x i j).symm
  have hperiodic := (present_congr_ae hAB 0 _).mp (hflat 0)
  exact constant_scalar_omits_one_quarter_first_periodic hb B hB (fun _ _ => rfl) hperiodic

/-- At ellipticity contrast at most four, the connected low-energy
exclusion window reaches the fifth free unit, including the joining energy. -/
theorem noFlatOn_lowEnergy_fourfoldContrast (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ (4*a) * ∑ i, z i^2) :
    NoFlatOn A (Ico 0 (5*a*Real.pi^2)) := by
  intro E hE
  by_cases hl : E < 4*a*Real.pi^2
  · exact low_energy_noFlatOn A a ha hA hell E ⟨hE.1,by linarith⟩
  · by_cases he : E = 4*a*Real.pi^2
    · subst E
      classical
      simpa only [Flat,not_forall] using not_flat_fourfold_contrast_join A hA hsym ha hell hupper
    · have htop : E < a*(5*Real.pi^2) := by linarith [hE.2]
      exact ⟨axialComparisonPhase 0,omitted_between_free_shells A hA hsym ha.le
        (by positivity) hell hupper (axialComparisonPhase 0) (axialHalfLowestShell 0)
        (Real.pi^2) (5*Real.pi^2)
        (fun _ hn => (axialHalfLowestShell_modeWeight 0 hn).le)
        (fun _ hn => axialHalfLowestShell_exterior_modeWeight 0 hn)
        (lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm he)) htop⟩

end PeriodicAcoustic
