import PeriodicAcoustic.PassiveSliceWindow

/-! The passive polynomial Rayleigh infimum has a phase-independent trial
space. Active characters are absorbed into the polynomial coefficients. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Polynomial data used to induce a finite test on a passive slice. -/
abbrev PassiveSliceTrialData := Finset Index × (Index → ℂ)

def passiveTrialValue (P : Finset (Fin 3)) (s : PassiveSliceTrialData) (y : PassiveCell P) : ℂ :=
  classicalFourierPolynomial s.1 s.2 ((passiveSliceChart P).symm (y,0))

def passiveTrialGradient (P : Finset (Fin 3)) (s : PassiveSliceTrialData) (y : PassiveCell P) :
    Fin 3 → ℂ := classicalFourierGradient 0 s.1 s.2 ((passiveSliceChart P).symm (y,0))

def passiveTrialMass (P : Finset (Fin 3)) (s : PassiveSliceTrialData) : ℝ :=
  ∫ y, ‖passiveTrialValue P s y‖^2

def PassiveRayleighTrial (P : Finset (Fin 3)) :=
  {s : PassiveSliceTrialData // (∫ y, passiveTrialValue P s y) = 0 ∧ 0 < passiveTrialMass P s}

def passiveRayleighQuotient (P : Finset (Fin 3)) (C : Field) (s : PassiveRayleighTrial P)
    (t : ActiveCell P) : ℝ :=
  (∫ y, (pairing C ((passiveSliceChart P).symm (y,t))
    (passiveTrialGradient P s.1 y) (passiveTrialGradient P s.1 y)).re) / passiveTrialMass P s.1

/-- Lowest mean-zero Rayleigh quotient over the passive Fourier polynomials. -/
def passiveRayleighFloor (P : Finset (Fin 3)) (C : Field) (t : ActiveCell P) : ℝ :=
  sInf (range fun s : PassiveRayleighTrial P => passiveRayleighQuotient P C s t)

private theorem passive_mFourier_anchor (P : Finset (Fin 3)) (n : Index)
    (t : ActiveCell P) (y : PassiveCell P) :
    mFourier n ((passiveSliceChart P).symm (y,t)) =
      mFourier (fun i : {i : Fin 3 // i ∉ P} => n i) t * mFourier n ((passiveSliceChart P).symm (y,0)) := by
  rw [mFourier_passiveSliceChart,mFourier_passiveSliceChart]
  have hzero : mFourier (fun i : {i : Fin 3 // i ∉ P} => n i) (0 : ActiveCell P) = 1 := by
    simp [mFourier]
  rw [hzero,mul_one,mul_comm]

private def passiveAbsorbActive (P : Finset (Fin 3)) (t : ActiveCell P) (c : Index → ℂ) : Index → ℂ :=
  fun n => c n*mFourier (fun i : {i : Fin 3 // i ∉ P} => n i) t

private theorem passiveTrialValue_absorb (P : Finset (Fin 3)) (S : Finset Index) (c : Index → ℂ)
    (t : ActiveCell P) (y : PassiveCell P) :
    classicalFourierPolynomial S c ((passiveSliceChart P).symm (y,t)) =
      passiveTrialValue P (S,passiveAbsorbActive P t c) y := by
  unfold classicalFourierPolynomial passiveTrialValue
  apply Finset.sum_congr rfl
  intro n _
  rw [passive_mFourier_anchor]
  simp only [passiveAbsorbActive,mul_assoc]

private theorem passiveTrialGradient_absorb {P : Finset (Fin 3)} {k : Phase}
    (hk : ∀ i ∈ P, k i = 0) (S : Finset Index) (c : Index → ℂ)
    (t : ActiveCell P) (y : PassiveCell P) {i : Fin 3} (hi : i ∈ P) :
    classicalFourierGradient k S c ((passiveSliceChart P).symm (y,t)) i =
      passiveTrialGradient P (S,passiveAbsorbActive P t c) y i := by
  unfold classicalFourierGradient passiveTrialGradient classicalFourierPolynomial
  apply Finset.sum_congr rfl
  intro n _
  rw [passive_mFourier_anchor]
  simp only [passiveAbsorbActive,momentum,hk i hi,Pi.zero_apply,add_zero,mul_assoc]

private theorem passiveRayleighQuotient_nonneg {P : Finset (Fin 3)} {C : Field}
    (hpos : ∀ x z, 0 ≤ (pairing C x z z).re) (s : PassiveRayleighTrial P) (t : ActiveCell P) :
    0 ≤ passiveRayleighQuotient P C s t :=
  div_nonneg (integral_nonneg fun _ => hpos _ _) s.2.2.le

private theorem passiveRayleighQuotient_bddBelow {P : Finset (Fin 3)} {C : Field}
    (hpos : ∀ x z, 0 ≤ (pairing C x z z).re) (t : ActiveCell P) :
    BddBelow (range fun s : PassiveRayleighTrial P => passiveRayleighQuotient P C s t) := by
  refine ⟨0,?_⟩
  intro x hx
  obtain ⟨s,hs⟩ := hx
  rw [← hs]
  exact passiveRayleighQuotient_nonneg hpos s t

/-- The passive Rayleigh infimum gives the full finite-section Poincaré
inequality at any phase with zero passive components. -/
theorem passiveSlicePoincare_passiveRayleighFloor {P : Finset (Fin 3)} {C : Field}
    (hpos : ∀ x z, 0 ≤ (pairing C x z z).re)
    (hzero : ∀ x i j, i ∉ P ∨ j ∉ P → C x i j = 0)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) :
    PassiveSlicePoincare P C (passiveRayleighFloor P C) k := by
  apply Eventually.of_forall
  intro t S c hm
  let s : PassiveSliceTrialData := (S,passiveAbsorbActive P t c)
  have hval (y : PassiveCell P) := passiveTrialValue_absorb P S c t y
  have hgrad (y : PassiveCell P) :
      (pairing C ((passiveSliceChart P).symm (y,t))
        (classicalFourierGradient k S c ((passiveSliceChart P).symm (y,t)))
        (classicalFourierGradient k S c ((passiveSliceChart P).symm (y,t)))).re =
      (pairing C ((passiveSliceChart P).symm (y,t))
        (passiveTrialGradient P s y) (passiveTrialGradient P s y)).re := by
    congr 1
    unfold pairing
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i ∈ P
    · by_cases hj : j ∈ P
      · rw [passiveTrialGradient_absorb hk S c t y hi,passiveTrialGradient_absorb hk S c t y hj]
      · rw [hzero _ _ _ (Or.inr hj),Complex.ofReal_zero,zero_mul,zero_mul]
    · rw [hzero _ _ _ (Or.inl hi),Complex.ofReal_zero,zero_mul,zero_mul]
  simp_rw [hval] at hm ⊢
  simp_rw [hgrad]
  change passiveRayleighFloor P C t * passiveTrialMass P s ≤ _
  have hnonneg : 0 ≤ passiveTrialMass P s := integral_nonneg fun _ => sq_nonneg _
  rcases hnonneg.eq_or_lt with hz | hp
  · rw [← hz,mul_zero]
    exact integral_nonneg fun _ => hpos _ _
  · let trial : PassiveRayleighTrial P := ⟨s,hm,hp⟩
    have hf : passiveRayleighFloor P C t ≤ passiveRayleighQuotient P C trial t :=
      csInf_le (passiveRayleighQuotient_bddBelow hpos t) (mem_range_self trial)
    exact (le_div_iff₀ hp).mp hf

private theorem passive_mode_norm (n : Index) (x : Cell) : ‖mFourier n x‖ = 1 := by
  simp [mFourier,fourier_apply,norm_prod,Circle.norm_coe]

theorem passiveRayleighTrial_nonempty {P : Finset (Fin 3)} (hP : P.Nonempty) :
    Nonempty (PassiveRayleighTrial P) := by
  obtain ⟨i,hi⟩ := hP
  let n : Index := Pi.single i 1
  have hn : ¬ PassiveMeanMode P n := by
    intro h
    have hh := h i hi
    simp [n] at hh
  refine ⟨⟨({n},fun _ => 1),?_,?_⟩⟩
  · simpa only [passiveTrialValue,classicalFourierPolynomial,Finset.sum_singleton,one_mul] using
      integral_passive_character_eq_zero hn (0 : ActiveCell P)
  · simp [passiveTrialMass,passiveTrialValue,classicalFourierPolynomial,passive_mode_norm]

private theorem passiveSliceChart_symm_continuous (P : Finset (Fin 3)) :
    Continuous (passiveSliceChart P).symm := by
  exact (Homeomorph.piEquivPiSubtypeProd (· ∈ P) (fun _ : Fin 3 => UnitAddCircle)).symm.continuous

private theorem passiveTrialGradient_continuous (P : Finset (Fin 3)) (s : PassiveSliceTrialData)
    (i : Fin 3) : Continuous fun y => passiveTrialGradient P s y i := by
  exact (classicalFourierPolynomial_continuous _ _).comp
    ((passiveSliceChart_symm_continuous P).comp (continuous_id.prodMk continuous_const))

/-- For a continuous passive field each fixed trial quotient is continuous
in the active point. -/
theorem passiveRayleighQuotient_continuous (P : Finset (Fin 3)) (C : Field)
    (hC : ∀ i j, Continuous fun x => C x i j) (s : PassiveRayleighTrial P) :
    Continuous (passiveRayleighQuotient P C s) := by
  unfold passiveRayleighQuotient
  apply Continuous.div_const
  let F (t : ActiveCell P) (y : PassiveCell P) :=
    (pairing C ((passiveSliceChart P).symm (y,t))
      (passiveTrialGradient P s.1 y) (passiveTrialGradient P s.1 y)).re
  have hC' (i j : Fin 3) : Continuous (fun z : ActiveCell P × PassiveCell P =>
      C ((passiveSliceChart P).symm (z.2,z.1)) i j) :=
    (hC i j).comp ((passiveSliceChart_symm_continuous P).comp continuous_swap)
  have hd (i : Fin 3) : Continuous (fun z : ActiveCell P × PassiveCell P =>
      passiveTrialGradient P s.1 z.2 i) := (passiveTrialGradient_continuous P s.1 i).comp continuous_snd
  have hc : Continuous F.uncurry := by
    apply Complex.continuous_re.comp
    change Continuous (fun z : ActiveCell P × PassiveCell P => pairing C ((passiveSliceChart P).symm (z.2,z.1))
      (passiveTrialGradient P s.1 z.2) (passiveTrialGradient P s.1 z.2))
    simp only [pairing,RCLike.inner_apply]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (Complex.continuous_ofReal.comp (hC' i j)).mul ((hd j).mul (Complex.continuous_conj.comp (hd i)))
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous hc isCompact_univ

/-- All trial quotients have common domain in the active point. Their infimum
is Borel measurable, by the union formula for strict real sublevels. -/
theorem passiveRayleighFloor_measurable {P : Finset (Fin 3)} {C : Field} (hP : P.Nonempty)
    (hC : ∀ i j, Continuous fun x => C x i j) (hpos : ∀ x z, 0 ≤ (pairing C x z z).re) :
    Measurable (passiveRayleighFloor P C) := by
  have := passiveRayleighTrial_nonempty hP
  apply measurable_of_Iio
  intro b
  have he : (passiveRayleighFloor P C) ⁻¹' Iio b =
      ⋃ s : PassiveRayleighTrial P, {t | passiveRayleighQuotient P C s t < b} := by
    ext t
    rw [mem_preimage,mem_Iio,mem_iUnion]
    change sInf (range fun s : PassiveRayleighTrial P => passiveRayleighQuotient P C s t) < b ↔
      ∃ s, passiveRayleighQuotient P C s t < b
    rw [csInf_lt_iff (passiveRayleighQuotient_bddBelow hpos t) (range_nonempty _)]
    constructor
    · rintro ⟨_,⟨s,rfl⟩,hs⟩
      exact ⟨s,hs⟩
    · rintro ⟨s,hs⟩
      exact ⟨_,mem_range_self s,hs⟩
  rw [he]
  exact (isOpen_iUnion fun s => isOpen_lt (passiveRayleighQuotient_continuous P C hC s) continuous_const).measurableSet

/-- For a continuous positive semidefinite passive field the canonical
finite-trial threshold is a bounded real multiplier on the full unit cell. -/
theorem passiveRayleighFloor_boundedPotential {P : Finset (Fin 3)} {C : Field} (hP : P.Nonempty)
    (hC : ∀ i j, Continuous fun x => C x i j) (hpos : ∀ x z, 0 ≤ (pairing C x z z).re) :
    BoundedPotential (passiveSliceLift P (passiveRayleighFloor P C)) := by
  have := passiveRayleighTrial_nonempty hP
  constructor
  · exact ((passiveRayleighFloor_measurable hP hC hpos).comp
      (measurable_snd.comp (passiveSliceChart P).measurable)).aestronglyMeasurable
  · let s : PassiveRayleighTrial P := Classical.choice inferInstance
    obtain ⟨b,hb⟩ := (isCompact_range (passiveRayleighQuotient_continuous P C hC s)).bddAbove
    refine ⟨b,Eventually.of_forall fun x => ?_⟩
    let t := (passiveSliceChart P x).2
    have hlow : 0 ≤ passiveRayleighFloor P C t := le_csInf (range_nonempty _) fun q ⟨v,hv⟩ =>
      hv ▸ passiveRayleighQuotient_nonneg hpos v t
    change |passiveRayleighFloor P C t| ≤ b
    rw [abs_of_nonneg hlow]
    exact (csInf_le (passiveRayleighQuotient_bddBelow hpos t) (mem_range_self s)).trans (hb (mem_range_self t))

end PeriodicAcoustic
