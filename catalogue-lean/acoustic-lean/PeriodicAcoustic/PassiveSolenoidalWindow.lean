import PeriodicAcoustic.PassiveSolenoidalReduction

/-! An explicit spectral window from a positive uniform passive form floor.
The passive Poincaré estimate uses unit-period Fourier labels. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem passiveMeanGraph_eq_zero_iff_value_eq_zero (P : Finset (Fin 3)) (k : Phase)
    (u : formGraph k) : passiveMeanGraph P k u = 0 ↔ passiveMeanL2 P (formGraphValue k u) = 0 := by
  rw [← passiveMeanGraph_value]
  exact ⟨fun h => h ▸ map_zero _,formGraph_zero_of_value_zero k _⟩

/-- The Poincaré constant of the unit passive torus is `4π²`, independently
of how many passive coordinates are present. -/
theorem passiveMean_poincare {P : Finset (Fin 3)} {k : Phase} (hk : ∀ i ∈ P, k i = 0)
    (u : FormVector k) (hu : passiveMeanL2 P u.val = 0) :
    (2*Real.pi)^2 * ‖u.val‖^2 ≤ ∑ j ∈ P, ‖u.grad j‖^2 := by
  have hnorm (j : Fin 3) : ∫ x, ‖u.grad j x‖^2 = ‖u.grad j‖^2 :=
    (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  have hsum : HasSum (fun n => ∑ j ∈ P, ‖mFourierCoeff (u.grad j) n‖^2)
      (∑ j ∈ P, ‖u.grad j‖^2) := by
    simp only [← hnorm]
    exact hasSum_sum fun j _ => hasSum_sq_mFourierCoeff (u.grad j)
  rw [← mass_eq_norm,← hsum.tsum_eq]
  unfold mass
  rw [← tsum_mul_left]
  apply ((hasSum_sq_mFourierCoeff u.val).summable.mul_left ((2*Real.pi)^2)).tsum_le_tsum _ hsum.summable
  intro n
  by_cases hn : PassiveMeanMode P n
  · have hzero := (passiveMeanL2_eq_zero_iff P _).mp hu n hn
    simp only [hzero,norm_zero,zero_pow two_ne_zero,mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hex : ∃ j ∈ P, n j ≠ 0 := by
      by_contra! h
      exact hn h
    obtain ⟨j,hj,hnj⟩ := hex
    have hnj' : (1 : ℝ) ≤ |(n j : ℝ)| := by
      have h : (1 : ℤ) ≤ |n j| := (Int.add_one_le_iff.mpr (abs_pos.mpr hnj))
      exact_mod_cast h
    have hp : (2*Real.pi) ≤ |momentum k n j| := by
      simp only [momentum,hk j hj,add_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hnj' (by positivity : 0 ≤ 2*Real.pi)
    calc
      _ ≤ ‖mFourierCoeff (u.grad j) n‖^2 := by
        simp only [u.grad_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
        simpa only [mul_pow] using mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hp 2) (sq_nonneg ‖mFourierCoeff u.val n‖)
      _ ≤ _ := Finset.single_le_sum (fun i _ => sq_nonneg ‖mFourierCoeff (u.grad i) n‖) hj

/-- A pointwise form bound involving the passive coordinates integrates into
the corresponding lower bound on the physical Bloch energy. -/
theorem weakForm_passive_floor {A : Field} (hA : BoundedField A) (P : Finset (Fin 3)) {a : ℝ}
    (hfloor : ∀ x z, a * ∑ j ∈ P, ‖z j‖^2 ≤ (pairing A x z z).re)
    {k : Phase} (u : FormVector k) : a * ∑ j ∈ P, ‖u.grad j‖^2 ≤ (weakForm A u u).re := by
  obtain ⟨b,hb⟩ := hA.bound
  have hterm (i j : Fin 3) : Integrable (fun x =>
      (A x i j : ℂ) * inner ℂ (u.grad i x) (u.grad j x)) :=
    (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)) (by simpa using hb i j)
  have hpair : Integrable (fun x => pairing A x (fun i => u.grad i x) (fun j => u.grad j x)) := by
    unfold pairing
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  have hint (j : Fin 3) : Integrable (fun x => ‖u.grad j x‖^2) :=
    (Lp.memLp (u.grad j)).integrable_norm_pow (by decide : 2 ≠ 0)
  have hnorm (j : Fin 3) : ‖u.grad j‖^2 = ∫ x, ‖u.grad j x‖^2 :=
    (mass_eq_norm _).symm.trans (mass_fourierCoeff _)
  change _ ≤ RCLike.re (∫ x, pairing A x (fun i => u.grad i x) (fun j => u.grad j x))
  simp_rw [hnorm]
  rw [← integral_re hpair,← integral_finsetSum _ (fun j _ => hint j),← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ (fun j _ => hint j)).const_mul a)
    hpair.re fun x => hfloor x _

/-- Uniform constant-floor version of the passive exclusion window, with a
possibly signed bounded energy-dependent zero-order term. -/
theorem TrigTensor.presentWithPotentialAndMass_iff_passiveMean_of_floor
    {A : TrigTensor} {P : Finset (Fin 3)} (hA : A.PassiveSolenoidalData P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 P (W f) = W (passiveMeanL2 P f))
    (hM : ∀ f, passiveMeanL2 P (M f) = M (passiveMeanL2 P f))
    {a d : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ x z, a * ∑ j ∈ P, ‖z j‖^2 ≤ (pairing A.field x z z).re)
    (hzero : ∀ f, d*‖f‖^2 ≤ (inner ℂ f (W f) - (E : ℂ)*inner ℂ f (M f)).re)
    (hstrict : 0 < a*(2*Real.pi)^2+d) :
    PresentWithPotentialAndMass A.field W M k E ↔ PresentOnPassiveMean A.field W M P k E := by
  apply A.presentWithPotentialAndMass_iff_presentOnPassiveMean hA hk W M E hW hM
  intro u hu hne
  let v := fibreChart k u
  have hv : passiveMeanL2 P v.val = 0 := by
    rw [chart_value]
    exact (passiveMeanGraph_eq_zero_iff_value_eq_zero P 0 u).mp hu
  have hval : formGraphValue 0 u ≠ 0 := fun hz => hne (formGraph_zero_of_value_zero 0 u hz)
  have hp := (mul_le_mul_of_nonneg_left (passiveMean_poincare hk v hv) ha).trans
    (weakForm_passive_floor A.boundedField P hfloor v)
  rw [chart_value,← mul_assoc] at hp
  have hsum := add_le_add hp (hzero (formGraphValue 0 u))
  rw [← add_mul,← Complex.add_re] at hsum
  have hpos := (mul_pos hstrict (sq_pos_of_pos (norm_pos_iff.mpr hval))).trans_le hsum
  simpa only [add_sub_assoc] using hpos

end PeriodicAcoustic
