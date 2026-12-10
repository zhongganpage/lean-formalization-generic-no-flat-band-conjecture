import PeriodicAcoustic.EtaCorner
import PeriodicAcoustic.FormGraphShift

/-! At the angular corner, a nonreciprocal axial phase omits the exceptional
plane-wave energy. The proof leaves the trace-free modulation in the form. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

def etaAngularCornerPhase (t : ℝ) : Phase := ![t,Real.pi,Real.pi]

private theorem weighted_gap_at_angularCorner (η t : ℝ) (hη : |η| ≤ 1)
    (j : Fin 3) (hj : j ≠ 0) (u : FormVector (etaAngularCornerPhase t)) :
    Real.pi^2 * (∫ x, (1+η*Class49.cosine (Class49.g 1 0 0) x)*‖u.val x‖^2) ≤
      ∫ x, (1+η*Class49.cosine (Class49.g 1 0 0) x)*‖u.grad j x‖^2 := by
  let k := etaAngularCornerPhase t
  let v := formGraphEquiv corner (formGraphShift k corner ((formGraphEquiv k).symm u))
  have hv : v.val = u.val := by
    change formGraphValue corner (formGraphShift k corner ((formGraphEquiv k).symm u)) = u.val
    rw [formGraphValue_shift]
    rfl
  have hp : k j = corner j := by
    fin_cases j
    · exact (hj rfl).elim
    · rfl
    · rfl
  have hg : v.grad j = u.grad j := by
    change formGraphGrad corner j (formGraphShift k corner ((formGraphEquiv k).symm u)) = _
    rw [formGraphGrad_shift, hp, sub_self, Complex.ofReal_zero, zero_smul, add_zero]
    rfl
  have hr : Class49.g 1 0 0 j = 0 := by
    fin_cases j
    · exact (hj rfl).elim
    · rfl
    · rfl
  simpa only [hv,hg] using weighted_corner_gap η hη (Class49.g 1 0 0) j hr v

private theorem etaEntry_mul_norm_sq_integrable (η : ℝ) (j : Fin 3) (f : CellL2) :
    Integrable (fun x => etaField η x j j * ‖f x‖^2) := by
  obtain ⟨B,hB⟩ := (etaField_bounded η).bound
  exact ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul
    ((etaField_bounded η).measurable j j) (hB j j)

theorem etaField_angularCorner_floor (η t : ℝ) (hη : |η| ≤ 1)
    (u : FormVector (etaAngularCornerPhase t)) :
    2*Real.pi^2*‖u.val‖^2 + (1/50 : ℝ)*‖u.grad 0‖^2 ≤ (weakForm (etaField η) u u).re := by
  let r := Class49.g 1 0 0
  let w (s : ℝ) (f : CellL2) := fun x => (1+s*Class49.cosine r x)*‖f x‖^2
  have hp := weighted_gap_at_angularCorner η t hη 1 (by decide) u
  have hn := weighted_gap_at_angularCorner (-η) t (by simpa using hη) 2 (by decide) u
  change Real.pi^2 * (∫ x, w η u.val x) ≤ ∫ x, w η (u.grad 1) x at hp
  change Real.pi^2 * (∫ x, w (-η) u.val x) ≤ ∫ x, w (-η) (u.grad 2) x at hn
  have hwi (f : CellL2) : Integrable (w η f) ∧ Integrable (w (-η) f) := by
    exact ⟨by simpa [w,r,etaField] using etaEntry_mul_norm_sq_integrable η 1 f,
      by simpa [w,r,etaField,sub_eq_add_neg,neg_mul] using etaEntry_mul_norm_sq_integrable η 2 f⟩
  have hnorm (f : CellL2) : (∫ x, ‖f x‖^2) = ‖f‖^2 :=
    (mass_fourierCoeff f).symm.trans (mass_eq_norm f)
  have hmass : (∫ x, w η u.val x) + (∫ x, w (-η) u.val x) = 2*‖u.val‖^2 := by
    rw [← integral_add (hwi _).1 (hwi _).2, ← hnorm, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [w]; ring
  have ha := etaEntry_mul_norm_sq_integrable η 0 (u.grad 0)
  have hm : ∀ x : Cell, (1/50 : ℝ) ≤ etaField η x 0 0 := by
    intro x
    have h := etaField_elliptic 0 x (![1,0,0] : Phase)
    rw [show min (1/50 : ℝ) (1-|0|) = 1/50 by norm_num] at h
    simpa [Fin.sum_univ_three, etaField] using h
  have hax : (1/50 : ℝ)*‖u.grad 0‖^2 ≤ ∫ x, etaField η x 0 0 * ‖u.grad 0 x‖^2 := by
    rw [← hnorm, ← integral_const_mul]
    apply integral_mono (((Lp.memLp (u.grad 0)).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _) ha
    intro x
    exact mul_le_mul_of_nonneg_right (hm x) (sq_nonneg _)
  have hpair (x : Cell) : (pairing (etaField η) x (fun i => u.grad i x) (fun i => u.grad i x)).re =
      etaField η x 0 0 * ‖u.grad 0 x‖^2 + w η (u.grad 1) x + w (-η) (u.grad 2) x := by
    have hterm (a : ℝ) (v : ℂ) : ((a : ℂ) * inner ℂ v v).re = a*‖v‖^2 := by
      simp [Complex.mul_re, ← Complex.ofReal_pow]
    simp only [pairing, Fin.sum_univ_three, Complex.add_re, hterm]
    norm_num [w, r, etaField, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    ring_nf
    simp
  obtain ⟨B,hB⟩ := (etaField_bounded η).bound
  have hpI : Integrable (fun x => pairing (etaField η) x (fun i => u.grad i x) (fun i => u.grad i x)) := by
    apply integrable_finsetSum _; intro i _
    apply integrable_finsetSum _; intro j _
    exact (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable ((etaField_bounded η).measurable i j))
      (by simpa using hB i j)
  unfold weakForm
  rw [← RCLike.re_eq_complex_re, ← integral_re hpI]
  simp only [RCLike.re_eq_complex_re]
  simp_rw [hpair]
  rw [integral_add (f := fun x => etaField η x 0 0 * ‖u.grad 0 x‖^2 + w η (u.grad 1) x)
      (g := w (-η) (u.grad 2)) (ha.add (hwi _).1) (hwi _).2,
    integral_add (f := fun x => etaField η x 0 0 * ‖u.grad 0 x‖^2)
      (g := w η (u.grad 1)) ha (hwi _).1]
  nlinarith only [hp,hn,hmass,hax]

/-- The exceptional energy shared by the removed angular-corner modes is
omitted at every axial phase outside the reciprocal lattice. -/
theorem etaField_omits_angularCorner_planeEnergy (η t : ℝ) (hη : |η| ≤ 1)
    (ht : ∀ n : ℤ, 2 * Real.pi * (n : ℝ) + t ≠ 0) :
    ¬ Present (etaField η) (etaAngularCornerPhase t) (2*Real.pi^2) := by
  rintro ⟨u,hu,hw⟩
  have he := etaField_angularCorner_floor η t hη u
  have hi : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hi] at he
  have hg : u.grad 0 = 0 := norm_eq_zero.mp (by nlinarith only [he, norm_nonneg (u.grad 0)])
  apply hu
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  rw [mFourierBasis_repr]
  have h := u.grad_coeff 0 n
  rw [← coefficientCLM_apply, hg, map_zero] at h
  change mFourierCoeff u.val n = 0
  have hh : (momentum (etaAngularCornerPhase t) n 0 : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ht (n 0))
  exact (mul_eq_zero.mp h.symm).resolve_left hh

#print axioms etaField_omits_angularCorner_planeEnergy

end PeriodicAcoustic.Inertia.R159
