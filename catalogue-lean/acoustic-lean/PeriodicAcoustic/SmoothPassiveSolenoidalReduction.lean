import PeriodicAcoustic.PassiveSliceSpectral
import PeriodicAcoustic.InertiaBracket

/-! Exact passive-mean reduction for smooth periodic solenoidal tensors.
Plane-wave matrix elements and unconditional Fourier expansions allow
arbitrary Fourier support. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The physical Fourier coefficient of a tensor entry. -/
def fieldFourierCoeff (A : Field) (g : Index) (i j : Fin 3) : ℂ :=
  mFourierCoeff (fun x => (A x i j : ℂ)) g

/-- Exact Fourier conditions for invariance of the passive-mean component.
The mixed condition is the Fourier form of zero passive divergence. -/
structure PassiveFourierSolenoidalData (A : Field) (P : Finset (Fin 3)) : Prop where
  activeBlock : ∀ g, ¬ PassiveMeanMode P g → ∀ i j, i ∉ P → j ∉ P → fieldFourierCoeff A g i j = 0
  mixedDivergence : ∀ g j, j ∉ P → ∑ i ∈ P, (g i : ℂ)*fieldFourierCoeff A g i j = 0

private theorem smoothReduction_modeVector_grad_ae (k : Phase) (n : Index) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell), (modeVector k n).grad j x = (momentum k n j : ℂ)*mFourier n x := by
  have hb : ∀ᵐ x ∂(volume : Measure Cell), mFourierBasis (d := Fin 3) n x = mFourier n x := by
    filter_upwards [coeFn_mFourierLp 2 n] with x hx
    simpa only [coe_mFourierBasis] using hx
  filter_upwards [Lp.coeFn_smul (momentum k n j : ℂ) (mFourierBasis (d := Fin 3) n),hb] with x hx hy
  change ((momentum k n j : ℂ) • mFourierBasis (d := Fin 3) n : CellL2) x = _
  simpa only [Pi.smul_apply,smul_eq_mul,hy] using hx

/-- The plane-wave matrix element remains exact for bounded measurable
fields with arbitrary Fourier support. -/
theorem weakForm_matrix_element_bounded (A : Field) (hA : BoundedField A) (k : Phase) (m n : Index) :
    weakForm A (modeVector k m) (modeVector k n) =
      ∑ i, ∑ j, (momentum k m i : ℂ)*fieldFourierCoeff A (m-n) i j*(momentum k n j : ℂ) := by
  let p (i j : Fin 3) : ℂ := (momentum k m i : ℂ)*(momentum k n j : ℂ)
  let F (i j : Fin 3) (x : Cell) := p i j*(mFourier (-(m-n)) x*(A x i j : ℂ))
  obtain ⟨b,hb⟩ := hA.bound
  have hF (i j : Fin 3) : Integrable (F i j) := by
    have hm : Integrable (fun x : Cell => mFourier (-(m-n)) x) :=
      (mFourier (-(m-n))).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmul : Integrable (fun x : Cell => (A x i j : ℂ)*mFourier (-(m-n)) x) := hm.bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)) (by simpa using hb i j)
    simpa only [F,mul_comm (mFourier (-(m-n)) _)] using hmul.const_mul (p i j)
  have hchar : -(m-n) = -m+n := by abel
  calc
    _ = ∫ x, ∑ i, ∑ j, F i j x := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (smoothReduction_modeVector_grad_ae k m),
        ae_all_iff.mpr (smoothReduction_modeVector_grad_ae k n)] with x hm hn
      unfold pairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [hm,hn,F,p,hchar,mFourier_add,mFourier_neg,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
      ring
    _ = ∑ i, ∑ j, ∫ x, F i j x := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hF i j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [F,p,integral_const_mul,fieldFourierCoeff,mFourierCoeff,smul_eq_mul]
      ring

theorem PassiveFourierSolenoidalData.mode_pairing_zero_from_passiveMean {A : Field} (hA : BoundedField A)
    {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) {m n : Index}
    (hm : ¬ PassiveMeanMode P m) (hn : PassiveMeanMode P n) :
    weakForm A (modeVector k m) (modeVector k n) = 0 := by
  have hdiff : ¬ PassiveMeanMode P (m-n) := by
    intro h
    apply hm
    intro i hi
    simpa only [Pi.sub_apply,hn i hi,sub_zero] using h i hi
  rw [weakForm_matrix_element_bounded A hA,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ P
  · simp [momentum,hk j hj,hn j hj]
  · rw [← Finset.sum_mul]
    have hcol : (∑ i, (momentum k m i : ℂ)*fieldFourierCoeff A (m-n) i j) = 0 := by
      have hpass (i : Fin 3) (hi : i ∈ P) :
          (momentum k m i : ℂ) = ((2*Real.pi : ℝ) : ℂ)*((m-n) i : ℂ) := by
        simp [momentum,hk i hi,hn i hi,Pi.sub_apply]
      calc
        _ = ∑ i ∈ P, (momentum k m i : ℂ)*fieldFourierCoeff A (m-n) i j :=
          (Finset.sum_subset (Finset.subset_univ P) fun i _ hi => by
            rw [hsol.activeBlock _ hdiff i j hi hj,mul_zero]).symm
        _ = ((2*Real.pi : ℝ) : ℂ)*∑ i ∈ P, ((m-n) i : ℂ)*fieldFourierCoeff A (m-n) i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [hpass i hi,mul_assoc]
        _ = 0 := by rw [hsol.mixedDivergence _ _ hj,mul_zero]
    rw [hcol,zero_mul]

theorem PassiveFourierSolenoidalData.mode_pairing_zero_to_passiveMean {A : Field} (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) {m n : Index}
    (hm : PassiveMeanMode P m) (hn : ¬ PassiveMeanMode P n) :
    weakForm A (modeVector k m) (modeVector k n) = 0 := by
  rw [← Inertia.weakForm_conjugate hs,hsol.mode_pairing_zero_from_passiveMean hA hk hn hm,map_zero]

private theorem PassiveFourierSolenoidalData.passiveMean_mode_test {A : Field} (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (u : formGraph 0) (n : Index) :
    weakForm A (fibreChart k (passiveMeanGraph P 0 u)) (modeVector k n) =
      if PassiveMeanMode P n then weakForm A (fibreChart k u) (modeVector k n) else 0 := by
  rw [← (weakForm_mode_hasSum hA (fibreChart k (passiveMeanGraph P 0 u)) (modeVector k n)).tsum_eq]
  simp only [chart_value,passiveMeanGraph_value,passiveMeanL2_coeff]
  by_cases hn : PassiveMeanMode P n
  · rw [ite_eq_left hn,← (weakForm_mode_hasSum hA (fibreChart k u) (modeVector k n)).tsum_eq]
    simp only [chart_value]
    apply tsum_congr
    intro m
    by_cases hm : PassiveMeanMode P m
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm,hsol.mode_pairing_zero_from_passiveMean hA hk hm hn,mul_zero,mul_zero]
  · rw [ite_eq_right hn]
    have hz (m : Index) : conj (if PassiveMeanMode P m then mFourierCoeff (formGraphValue 0 u) m else 0) *
        weakForm A (modeVector k m) (modeVector k n) = 0 := by
      by_cases hm : PassiveMeanMode P m
      · rw [ite_eq_left hm,hsol.mode_pairing_zero_to_passiveMean hA hs hk hm hn,mul_zero]
      · rw [ite_eq_right hm,map_zero,zero_mul]
    simp only [hz,tsum_zero]

theorem PassiveFourierSolenoidalData.mode_test_passiveMean {A : Field} (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (u : formGraph 0) (n : Index) :
    weakForm A (modeVector k n) (fibreChart k (passiveMeanGraph P 0 u)) =
      if PassiveMeanMode P n then weakForm A (modeVector k n) (fibreChart k u) else 0 := by
  rw [← Inertia.weakForm_conjugate hs (modeVector k n),hsol.passiveMean_mode_test hA hs hk]
  by_cases hn : PassiveMeanMode P n <;> simp [hn,Inertia.weakForm_conjugate hs]

/-- The passive-mean projection reduces the physical weak form for any
bounded symmetric field satisfying the Fourier solenoidal identities. -/
theorem PassiveFourierSolenoidalData.weakForm_passiveMean_reduce {A : Field} (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (v u : formGraph 0) :
    weakForm A (fibreChart k (passiveMeanGraph P 0 v)) (fibreChart k u) =
      weakForm A (fibreChart k v) (fibreChart k (passiveMeanGraph P 0 u)) := by
  rw [← (weakForm_mode_hasSum hA (fibreChart k (passiveMeanGraph P 0 v)) (fibreChart k u)).tsum_eq,
    ← (weakForm_mode_hasSum hA (fibreChart k v) (fibreChart k (passiveMeanGraph P 0 u))).tsum_eq]
  apply tsum_congr
  intro n
  rw [hsol.mode_test_passiveMean hA hs hk,chart_value,chart_value,passiveMeanGraph_value,passiveMeanL2_coeff]
  by_cases hn : PassiveMeanMode P n <;> simp [hn]

theorem PassiveFourierSolenoidalData.formPencil_passiveMean_reduce {A : Field} (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (E : ℝ) (u : formGraph 0) :
    formPencil A hA E k (passiveMeanGraph P 0 u) = passiveMeanGraph P 0 (formPencil A hA E k u) := by
  apply ext_inner_left ℂ
  intro v
  rw [← passiveMeanGraph_inner,inner_formPencil_physical,inner_formPencil_physical]
  simp only [← chart_apply,passiveMeanGraph_value,passiveMeanL2_inner,hsol.weakForm_passiveMean_reduce hA hs hk]

/-- The generalized pencil reduces for every commuting bounded potential
and mass operator. -/
theorem PassiveFourierSolenoidalData.weightedPencil_passiveMean_reduce {A : Field} (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 P (W f) = W (passiveMeanL2 P f))
    (hM : ∀ f, passiveMeanL2 P (M f) = M (passiveMeanL2 P f)) (u : formGraph 0) :
    complexPencilWithPotential A hA 0 (W-(E : ℂ) • M) (fun j => (k j : ℂ)) (passiveMeanGraph P 0 u) =
      passiveMeanGraph P 0 (complexPencilWithPotential A hA 0 (W-(E : ℂ) • M) (fun j => (k j : ℂ)) u) := by
  have hcomm (f : CellL2) : passiveMeanL2 P ((W-(E : ℂ) • M) f) = (W-(E : ℂ) • M) (passiveMeanL2 P f) := by
    simp only [sub_apply,smul_apply,map_sub,map_smul,hW,hM]
  apply ext_inner_left ℂ
  intro v
  rw [← passiveMeanGraph_inner,inner_complexPencilWithPotential,inner_complexPencilWithPotential,
    ← formPencil_eq_complexFormPencil,hsol.formPencil_passiveMean_reduce hA hs hk,
    ← passiveMeanGraph_inner,passiveMeanGraph_value,passiveMeanGraph_value,passiveMeanL2_inner,hcomm]

/-- Literal smooth Class 211 hypotheses in torus coordinates. The active
block is invariant by every passive translation. The mixed equations are the
ordinary coordinate divergence equations in each active column. -/
structure SmoothPassiveSolenoidalData (A : Field) (P : Finset (Fin 3)) : Prop where
  smooth : ∀ i j, SmoothPeriodicScalar (fun x => (A x i j : ℂ))
  activeInvariant : ∀ i j, i ∉ P → j ∉ P → ∀ l ∈ P, ∀ (x : Cell) (t : ℝ),
    A (x+coordinateShift l t) i j = A x i j
  mixedDivergence : ∀ j, j ∉ P → ∀ x, ∑ i ∈ P, coordinateDeriv i (fun y => (A y i j : ℂ)) x = 0

theorem SmoothPassiveSolenoidalData.entry_continuous {A : Field} {P : Finset (Fin 3)}
    (hsol : SmoothPassiveSolenoidalData A P) (i j : Fin 3) : Continuous (fun x => A x i j) :=
  Complex.continuous_re.comp (hsol.smooth i j).continuous

/-- Build the smooth hypotheses directly from real smooth lifts, a block
depending only on the active coordinates and real passive divergence. -/
theorem SmoothPassiveSolenoidalData.of_real_blocks {A : Field} {P : Finset (Fin 3)}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun y : Phase => A (torusProjection y) i j))
    (hactive : ∀ i j, i ∉ P → j ∉ P → ∃ b : ActiveCell P → ℝ, ∀ x, A x i j = b ((passiveSliceChart P x).2))
    (hdiv : ∀ j, j ∉ P → ∀ x, ∑ i ∈ P, realCoordinateDeriv i (fun y => A y i j) x = 0) :
    SmoothPassiveSolenoidalData A P := by
  have hs (i j : Fin 3) : SmoothPeriodicScalar (fun x => (A x i j : ℂ)) := Complex.ofRealCLM.contDiff.comp (hA i j)
  refine ⟨hs,?_,?_⟩
  · intro i j hi hj l hl x t
    obtain ⟨b,hb⟩ := hactive i j hi hj
    rw [hb,hb]
    congr 1
    funext p
    change x p + (coordinateShift l t) p = x p
    have hne : (p : Fin 3) ≠ l := by
      intro h
      exact p.property (h.symm ▸ hl)
    rw [coordinateShift,Pi.single_eq_of_ne hne,add_zero]
  · intro j hj x
    simp_rw [coordinateDeriv_ofReal _ (hs _ j)]
    rw [← Complex.ofReal_sum,hdiv j hj x,Complex.ofReal_zero]

private theorem mFourierCoeff_finset_sum_continuous {ι : Type*} (S : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) (g : Index) :
    mFourierCoeff (fun x => ∑ i ∈ S, f i x) g = ∑ i ∈ S, mFourierCoeff (f i) g := by
  unfold mFourierCoeff
  simp_rw [Finset.smul_sum,smul_eq_mul]
  exact integral_finsetSum _ fun i hi => ((mFourier (-g)).continuous.mul (hf i hi)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Smooth physical solenoidal conditions imply the exact Fourier identities
by differentiation of the periodic functions. -/
theorem SmoothPassiveSolenoidalData.toFourier {A : Field} {P : Finset (Fin 3)}
    (hsol : SmoothPassiveSolenoidalData A P) : PassiveFourierSolenoidalData A P := by
  constructor
  · intro g hg i j hi hj
    have hsome : ∃ l ∈ P, g l ≠ 0 := by
      by_contra! h
      exact hg h
    obtain ⟨l,hl,hgn⟩ := hsome
    have hzero (x : Cell) : coordinateDeriv l (fun y => (A y i j : ℂ)) x = 0 := by
      have hconst : (fun t : ℝ => (A (x+coordinateShift l t) i j : ℂ)) = fun _ => (A x i j : ℂ) :=
        funext fun t => congrArg Complex.ofReal (hsol.activeInvariant i j hi hj l hl x t)
      simp only [coordinateDeriv,hconst,deriv_const]
    have hder := (hsol.smooth i j).fourier_coordinateDeriv l g
    have hd0 : mFourierCoeff (coordinateDeriv l (fun y => (A y i j : ℂ))) g = 0 := by
      simp only [mFourierCoeff,hzero,smul_zero,integral_zero]
    rw [hd0] at hder
    have hm : (((2*Real.pi*(g l : ℝ) : ℝ) : ℂ)*Complex.I) ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      apply Complex.ofReal_ne_zero.mpr
      exact mul_ne_zero (by positivity) (by exact_mod_cast hgn)
    exact (mul_eq_zero.mp hder.symm).resolve_left hm
  · intro g j hj
    let f (i : Fin 3) := coordinateDeriv i (fun x => (A x i j : ℂ))
    have hsum : ∑ i ∈ P, mFourierCoeff (f i) g = 0 := by
      rw [← mFourierCoeff_finset_sum_continuous P f (fun i _ => ((hsol.smooth i j).coordinateDerivative i).continuous)]
      simp only [mFourierCoeff,f,hsol.mixedDivergence j hj,smul_zero,integral_zero]
    have hfactor : (((2*Real.pi : ℝ) : ℂ)*Complex.I)*(∑ i ∈ P, (g i : ℂ)*fieldFourierCoeff A g i j) = 0 := by
      rw [Finset.mul_sum,← hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show mFourierCoeff (f i) g = _ from (hsol.smooth i j).fourier_coordinateDeriv i g]
      simp only [fieldFourierCoeff,Complex.ofReal_mul,Complex.ofReal_intCast]
      ring
    exact (mul_eq_zero.mp hfactor).resolve_left
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)

/-- A strict form gap on the passive-mean-zero complement gives exact
spectral reduction for a bounded Fourier-solenoidal field. -/
theorem PassiveFourierSolenoidalData.presentWithPotentialAndMass_iff_passiveMean
    {A : Field} (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    {P : Finset (Fin 3)} (hsol : PassiveFourierSolenoidalData A P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 P (W f) = W (passiveMeanL2 P f))
    (hM : ∀ f, passiveMeanL2 P (M f) = M (passiveMeanL2 P f))
    (hgap : ∀ u : formGraph 0, passiveMeanGraph P 0 u = 0 → u ≠ 0 →
      0 < (weakForm A (fibreChart k u) (fibreChart k u) + inner ℂ (formGraphValue 0 u) (W (formGraphValue 0 u)) -
        (E : ℂ)*inner ℂ (formGraphValue 0 u) (M (formGraphValue 0 u))).re) :
    PresentWithPotentialAndMass A W M k E ↔ PresentOnPassiveMean A W M P k E := by
  let Q := passiveMeanGraph P 0
  let L := complexPencilWithPotential A hA 0 (W-(E : ℂ) • M) (fun j => (k j : ℂ))
  have hcomm (u : formGraph 0) : L (Q u) = Q (L u) := hsol.weightedPencil_passiveMean_reduce hA hs hk W M E hW hM u
  have hpair (v u : formGraph 0) := inner_weightedPencil_realPhase A hA W M k E v u
  rw [presentWithPotentialAndMass_iff,presentWithPotential_iff_real_pencil _ hA]
  change (∃ u, u ≠ 0 ∧ L u = 0) ↔ PresentOnPassiveMean A W M P k E
  constructor
  · rintro ⟨u,hu,hLu⟩
    have hfixed : Q u = u := by
      by_contra h
      have hzero : Q (u-Q u) = 0 := by
        rw [map_sub,show Q (Q u) = Q u from passiveMeanGraph_idempotent P 0 u,sub_self]
      have hne : u-Q u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hLu' : L (u-Q u) = 0 := by rw [map_sub,hcomm,hLu,map_zero,sub_self]
      have hpos := hgap (u-Q u) hzero hne
      rw [← hpair] at hpos
      change 0 < (inner ℂ (u-Q u) (L (u-Q u))).re at hpos
      rw [hLu',inner_zero_right,Complex.zero_re] at hpos
      exact (lt_irrefl 0) hpos
    refine ⟨u,hu,hfixed,fun v _ => sub_eq_zero.mp ?_⟩
    rw [← hpair]
    change inner ℂ v (L u) = 0
    rw [hLu,inner_zero_right]
  · rintro ⟨u,hu,hfixed,htest⟩
    have hfixed' : Q u = u := hfixed
    have hLfixed : Q (L u) = L u := by rw [← hcomm,hfixed']
    have ht := sub_eq_zero.mpr (htest (L u) hLfixed)
    rw [← hpair] at ht
    exact ⟨u,hu,inner_self_eq_zero.mp ht⟩

/-- For a fixed passive slice the literal smooth Schur floor is its first
positive periodic weak eigenvalue. -/
theorem SmoothPassiveSolenoidalData.literalPassiveSchurRayleighFloor_isLeast_positive_present
    {A : Field} {P : Finset (Fin 3)} (hsol : SmoothPassiveSolenoidalData A P) (hP : P.Nonempty)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (t : ActiveCell P) :
    IsLeast {E | 0 < E ∧ PassiveSobolevPresent (literalPassiveSchurField A P) t E}
      (literalPassiveSchurRayleighFloor A P t) :=
  passiveRayleighFloor_isLeast_positive_present hP
    (literalPassiveSchurField_continuous A P hsol.entry_continuous hs ha hell)
    (literalPassiveSchurField_symmetric A P hs) (literalPassiveSchurField_zero A P) ha
    (literalPassiveSchurField_floor A P hs ha hell) t

private theorem passiveSlice_weighted_gap_pos {N V ρ : Cell → ℝ} (hN : BoundedPotential N)
    (hV : BoundedPotential V) (hρ : BoundedPotential ρ) {E : ℝ}
    (hbound : ∀ᵐ x ∂(volume : Measure Cell), 0 < N x+V x-E*ρ x) {f : CellL2}
    (hf : f ≠ 0) :
    0 < (inner ℂ f (potentialOperator N hN f)).re+(inner ℂ f (potentialOperator V hV f)).re-
      E*(inner ℂ f (potentialOperator ρ hρ f)).re := by
  obtain ⟨hNi,hNe⟩ := potentialOperator_re_eq_weighted_integral N hN f
  obtain ⟨hVi,hVe⟩ := potentialOperator_re_eq_weighted_integral V hV f
  obtain ⟨hρi,hρe⟩ := potentialOperator_re_eq_weighted_integral ρ hρ f
  let g (x : Cell) := N x*‖f x‖^2+V x*‖f x‖^2-E*(ρ x*‖f x‖^2)
  have hi : Integrable g := (hNi.add hVi).sub (hρi.const_mul E)
  have hg (x : Cell) : g x = (N x+V x-E*ρ x)*‖f x‖^2 := by unfold g; ring
  have hnonneg : 0 ≤ᵐ[(volume : Measure Cell)] g := hbound.mono fun x hx => by
    change 0 ≤ g x
    rw [hg]
    exact mul_nonneg hx.le (sq_nonneg _)
  have hpos : 0 < ∫ x, g x := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnonneg)
    intro he
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp he.symm
    apply hf
    apply Lp.ext
    filter_upwards [hbound,hzero,Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx hy h0
    change g x = 0 at hy
    rw [hg] at hy
    have hn := (mul_eq_zero.mp hy).resolve_left hx.ne'
    have hn' : ‖f x‖ = 0 := by
      rw [pow_two] at hn
      exact (mul_eq_zero.mp hn).elim id id
    exact (norm_eq_zero.mp hn').trans h0.symm
  have hidentity : (∫ x, g x) = (inner ℂ f (potentialOperator N hN f)).re+
      (inner ℂ f (potentialOperator V hV f)).re-E*(inner ℂ f (potentialOperator ρ hρ f)).re := by
    unfold g
    have hsub := integral_sub (hNi.add hVi) (hρi.const_mul E)
    simp only [Pi.add_apply] at hsub
    rw [hsub,integral_add hNi hVi,integral_const_mul,hNe,hVe,hρe]
  rwa [hidentity] at hpos

/-- The physical smooth fibre and its active restriction have exactly the
same presence below an almost-everywhere lower bound for the literal
passive Schur ratio `(ν+V)/ρ`, for a mass that is positive almost everywhere. -/
theorem SmoothPassiveSolenoidalData.presentWithPotentialAndMass_iff_active_of_posMass
    {A : Field} {P : Finset (Fin 3)} (hsol : SmoothPassiveSolenoidalData A P) (hP : P.Nonempty)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {k : Phase} (hk : ∀ j ∈ P, k j = 0)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar P V) (hρi : PassiveInvariantScalar P ρ)
    {r E : ℝ} (hρpos : ∀ᵐ x ∂(volume : Measure Cell), 0 < ρ x)
    (hE : E < r) (hratio : ∀ᵐ x ∂(volume : Measure Cell),
      r ≤ (passiveSliceLift P (literalPassiveSchurRayleighFloor A P) x+V x)/ρ x) :
    PresentWithPotentialAndMass A (potentialOperator V hV) (potentialOperator ρ hρ) k E ↔
      PresentOnPassiveMean A (potentialOperator V hV) (potentialOperator ρ hρ) P k E := by
  let C := literalPassiveSchurField A P
  let ν := literalPassiveSchurRayleighFloor A P
  have hC := literalPassiveSchurField_continuous A P hsol.entry_continuous hs ha hell
  have hpos (x : Cell) (z : Fin 3 → ℂ) : 0 ≤ (pairing C x z z).re :=
    (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (literalPassiveSchurField_floor A P hs ha hell x z)
  have hν : BoundedPotential (passiveSliceLift P ν) := passiveRayleighFloor_boundedPotential hP hC hpos
  have hlocal : PassiveSlicePoincare P C ν k := passiveSlicePoincare_passiveRayleighFloor hpos (literalPassiveSchurField_zero A P) hk
  have hgap : ∀ᵐ x ∂(volume : Measure Cell), 0 < passiveSliceLift P ν x+V x-E*ρ x := by
    filter_upwards [hρpos,hratio] with x hρx hx
    have hr := (le_div_iff₀ hρx).mp hx
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hE hρx).trans_le hr)
  apply hsol.toFourier.presentWithPotentialAndMass_iff_passiveMean (continuous_boundedField hsol.entry_continuous)
    hs hk (potentialOperator V hV) (potentialOperator ρ hρ) E
    (passiveMeanL2_potentialOperator_commute P V hV hVi) (passiveMeanL2_potentialOperator_commute P ρ hρ hρi)
  intro u hu hne
  let w := fibreChart k u
  let f := formGraphValue 0 u
  have hf : f ≠ 0 := fun h => hne (formGraph_zero_of_value_zero 0 u h)
  have hw : w.val = f := chart_value k u
  have hmean : passiveMeanL2 P w.val = 0 := by
    rw [hw]
    exact (passiveMeanGraph_eq_zero_iff_value_eq_zero P 0 u).mp hu
  have hprim := (weakForm_lower_of_passiveSlicePoincare (continuous_boundedField hC) hν hlocal w hmean).trans
    (weakForm_re_le_of_ae_pairing_le (continuous_boundedField hsol.entry_continuous) (continuous_boundedField hC)
      (Eventually.of_forall (literalPassiveSchurField_comparison A P hs ha hell)) w)
  rw [hw] at hprim
  have hp := passiveSlice_weighted_gap_pos hν hV hρ hgap hf
  change 0 < (weakForm A w w + inner ℂ f (potentialOperator V hV f) - (E : ℂ)*inner ℂ f (potentialOperator ρ hρ f)).re
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith

theorem SmoothPassiveSolenoidalData.presentWithPotentialAndMass_iff_active_of_literalSchur_ratio
    {A : Field} {P : Finset (Fin 3)} (hsol : SmoothPassiveSolenoidalData A P) (hP : P.Nonempty)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {k : Phase} (hk : ∀ j ∈ P, k j = 0)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar P V) (hρi : PassiveInvariantScalar P ρ)
    {ρ₀ r E : ℝ} (hρ₀ : 0 < ρ₀) (hρfloor : ∀ᵐ x ∂(volume : Measure Cell), ρ₀ ≤ ρ x)
    (hE : E < r) (hratio : ∀ᵐ x ∂(volume : Measure Cell),
      r ≤ (passiveSliceLift P (literalPassiveSchurRayleighFloor A P) x+V x)/ρ x) :
    PresentWithPotentialAndMass A (potentialOperator V hV) (potentialOperator ρ hρ) k E ↔
      PresentOnPassiveMean A (potentialOperator V hV) (potentialOperator ρ hρ) P k E :=
  hsol.presentWithPotentialAndMass_iff_active_of_posMass hP hs ha hell hk V ρ hV hρ hVi hρi
    (hρfloor.mono fun _ hx => hρ₀.trans_le hx) hE hratio

/-- A smooth weighted solenoidal tensor inherits all active omissions
below the variable passive Schur ratio floor. -/
theorem SmoothPassiveSolenoidalData.noFlatOn_weighted_literalPassiveSchur_of_posMass
    {A : Field} {P : Finset (Fin 3)} (hsol : SmoothPassiveSolenoidalData A P) (hP : P.Nonempty)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar P V) (hρi : PassiveInvariantScalar P ρ)
    {r : ℝ} (hρpos : ∀ᵐ x ∂(volume : Measure Cell), 0 < ρ x)
    (hratio : ∀ᵐ x ∂(volume : Measure Cell), r ≤ (passiveSliceLift P (literalPassiveSchurRayleighFloor A P) x+V x)/ρ x)
    (hactive : ∀ E < r, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentOnPassiveMean A (potentialOperator V hV) (potentialOperator ρ hρ) P k E) :
    ∀ E < r, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentWithPotentialAndMass A (potentialOperator V hV) (potentialOperator ρ hρ) k E := by
  intro E hE
  obtain ⟨k,hk,hnot⟩ := hactive E hE
  exact ⟨k,hk,fun h => hnot ((hsol.presentWithPotentialAndMass_iff_active_of_posMass hP hs ha hell
    hk V ρ hV hρ hVi hρi hρpos hE hratio).mp h)⟩

theorem SmoothPassiveSolenoidalData.noFlatOn_weighted_literalPassiveSchur_window
    {A : Field} {P : Finset (Fin 3)} (hsol : SmoothPassiveSolenoidalData A P) (hP : P.Nonempty)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar P V) (hρi : PassiveInvariantScalar P ρ)
    {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hρfloor : ∀ᵐ x ∂(volume : Measure Cell), ρ₀ ≤ ρ x)
    (hratio : ∀ᵐ x ∂(volume : Measure Cell), r ≤ (passiveSliceLift P (literalPassiveSchurRayleighFloor A P) x+V x)/ρ x)
    (hactive : ∀ E < r, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentOnPassiveMean A (potentialOperator V hV) (potentialOperator ρ hρ) P k E) :
    ∀ E < r, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentWithPotentialAndMass A (potentialOperator V hV) (potentialOperator ρ hρ) k E :=
  hsol.noFlatOn_weighted_literalPassiveSchur_of_posMass hP hs ha hell V ρ hV hρ hVi hρi
    (hρfloor.mono fun _ hx => hρ₀.trans_le hx) hratio hactive

private def smoothScalarActiveField (A : Field) (j : Fin 3) : Field :=
  fun x i l => if i = l then A x j j else 0

private theorem smoothScalarActiveField_fourier {A : Field} {j : Fin 3}
    (hsol : SmoothPassiveSolenoidalData A (passiveExcept j)) :
    PassiveFourierSolenoidalData (smoothScalarActiveField A j) (passiveExcept j) := by
  have he (g : Index) (i l : Fin 3) : fieldFourierCoeff (smoothScalarActiveField A j) g i l =
      if i = l then fieldFourierCoeff A g j j else 0 := by
    by_cases h : i = l <;> simp [fieldFourierCoeff,smoothScalarActiveField,mFourierCoeff,h]
  constructor
  · intro g hg i l hi hl
    rw [he]
    by_cases h : i = l
    · rw [ite_eq_left h]
      exact hsol.toFourier.activeBlock _ hg j j (by simp) (by simp)
    · rw [ite_eq_right h]
  · intro g l hl
    apply Finset.sum_eq_zero
    intro i hi
    have hn : i ≠ l := fun h => hl (h ▸ hi)
    rw [he,ite_eq_right hn,mul_zero]

private theorem smoothScalarActiveField_continuous {A : Field} {j : Fin 3}
    (hsol : SmoothPassiveSolenoidalData A (passiveExcept j)) (i l : Fin 3) :
    Continuous (fun x => smoothScalarActiveField A j x i l) := by
  by_cases h : i = l
  · simpa only [smoothScalarActiveField,ite_eq_left h] using hsol.entry_continuous j j
  · simp only [smoothScalarActiveField,ite_eq_right h]
    exact continuous_const

private theorem weakForm_rankOne_eq_smoothScalar (A : Field) (j : Fin 3) (t : ℝ) {v u : formGraph 0}
    (hv : passiveMeanGraph (passiveExcept j) 0 v = v) (hu : passiveMeanGraph (passiveExcept j) 0 u = u) :
    weakForm A (fibreChart (rankOnePhase j t) v) (fibreChart (rankOnePhase j t) u) =
      weakForm (smoothScalarActiveField A j) (fibreChart (rankOnePhase j t) v) (fibreChart (rankOnePhase j t) u) := by
  have hk := rankOnePhase_passive_zero j t
  rw [weakForm_passiveMean_eq_activeBlock A hk hv hu,
    weakForm_passiveMean_eq_activeBlock (smoothScalarActiveField A j) hk hv hu]
  congr 1
  funext x i l
  by_cases h : i ∈ passiveExcept j ∨ l ∈ passiveExcept j
  · rw [ite_eq_left h,ite_eq_left h]
  · have he : i = j ∧ l = j := by simpa using h
    obtain ⟨rfl,rfl⟩ := he
    simp [smoothScalarActiveField]

private theorem present_smoothScalarActiveField_of_presentOnPassiveMean {A : Field} {j : Fin 3}
    (hsol : SmoothPassiveSolenoidalData A (passiveExcept j)) (t E : ℝ) (W M : CellL2 →L[ℂ] CellL2)
    (hW : ∀ f, passiveMeanL2 (passiveExcept j) (W f) = W (passiveMeanL2 (passiveExcept j) f))
    (hM : ∀ f, passiveMeanL2 (passiveExcept j) (M f) = M (passiveMeanL2 (passiveExcept j) f))
    (h : PresentOnPassiveMean A W M (passiveExcept j) (rankOnePhase j t) E) :
    PresentWithPotentialAndMass (smoothScalarActiveField A j) W M (rankOnePhase j t) E := by
  let P := passiveExcept j
  let k := rankOnePhase j t
  let B := smoothScalarActiveField A j
  let hB := continuous_boundedField (smoothScalarActiveField_continuous hsol)
  let Q := passiveMeanGraph P 0
  let L := complexPencilWithPotential B hB 0 (W-(E : ℂ) • M) (fun i => (k i : ℂ))
  have hs (x : Cell) (i l : Fin 3) : B x i l = B x l i := by
    simp only [B,smoothScalarActiveField,eq_comm (a := i) (b := l)]
  have hcomm (u : formGraph 0) : L (Q u) = Q (L u) :=
    (smoothScalarActiveField_fourier hsol).weightedPencil_passiveMean_reduce hB hs (rankOnePhase_passive_zero j t) W M E hW hM u
  rw [presentWithPotentialAndMass_iff,presentWithPotential_iff_real_pencil _ hB]
  change ∃ u, u ≠ 0 ∧ L u = 0
  obtain ⟨u,hu,hfixed,htest⟩ := h
  have hfixed' : Q u = u := hfixed
  have hLfixed : Q (L u) = L u := by rw [← hcomm,hfixed']
  have ht := htest (L u) hLfixed
  rw [weakForm_rankOne_eq_smoothScalar A j t hLfixed hfixed] at ht
  have hz := sub_eq_zero.mpr ht
  rw [← inner_weightedPencil_realPhase B hB W M k E (L u) u] at hz
  exact ⟨u,hu,inner_self_eq_zero.mp hz⟩

/-- For each fixed energy, at most countably many phases can have an
eigenvector of the smooth rank-one active restriction. -/
theorem SmoothPassiveSolenoidalData.rankOne_active_phase_countable {A : Field} {j : Fin 3}
    (hsol : SmoothPassiveSolenoidalData A (passiveExcept j)) (hpos : ∀ x, 0 < A x j j)
    (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 (passiveExcept j) (W f) = W (passiveMeanL2 (passiveExcept j) f))
    (hM : ∀ f, passiveMeanL2 (passiveExcept j) (M f) = M (passiveMeanL2 (passiveExcept j) f)) :
    {t : ℝ | PresentOnPassiveMean A W M (passiveExcept j) (rankOnePhase j t) E}.Countable := by
  let B := smoothScalarActiveField A j
  let f (x : Cell) := Real.sqrt (A x j j)
  have hLift : ContDiff ℝ ∞ (fun y : Phase => A (torusProjection y) j j) :=
    Complex.reCLM.contDiff.comp (hsol.smooth j j)
  have hf : ContDiff ℝ ∞ (f ∘ torusProjection) := hLift.sqrt (fun y => (hpos (torusProjection y)).ne')
  have hz : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfc : Continuous f := (hsol.entry_continuous j j).sqrt
  have hfpos (x : Cell) : 0 < f x := Real.sqrt_pos.mpr (hpos x)
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hfc.continuousOn
  have hfloor : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hI : BoundedField identityField := continuous_boundedField fun _ _ => continuous_const
  have hisym (x : Cell) (i l : Fin 3) : identityField x i l = identityField x l i := by
    simp only [identityField,eq_comm (a := i) (b := l)]
  have hismooth (i l : Fin 3) : SmoothPeriodicScalar (fun x => (identityField x i l : ℂ)) := by
    unfold SmoothPeriodicScalar
    simp only [Function.comp_def,identityField]
    exact contDiff_const
  have hs (x : Cell) (i l : Fin 3) : B x i l = identityField x i l*f x^2 := by
    by_cases h : i = l <;> simp [B,smoothScalarActiveField,identityField,h,f,Real.sq_sqrt (hpos x).le]
  obtain ⟨Q,hQ⟩ := variableScalar_exists_potential_of_flux B identityField
    (continuous_boundedField (smoothScalarActiveField_continuous hsol)) hI hisym f hz (hfpos x₀) hfloor hs
    (scalarPhysicalFlux identityField f) (smooth_scalarPhysicalFlux identityField f hismooth hz)
    (fun _ => EventuallyEq.rfl) (W-(E : ℂ) • M) 0
  apply (laplacian_potential_rankOnePhase_countable j Q 0).mono
  intro t ht
  have hB := present_smoothScalarActiveField_of_presentOnPassiveMean hsol t E W M hW hM ht
  exact (hQ (rankOnePhase j t)).mp ((presentWithPotentialAndMass_iff B W M _ E).mp hB)

private theorem realElliptic_entry_diag {A : Field} {a : ℝ} (hA : RealElliptic A a) (x : Cell) (j : Fin 3) :
    a ≤ A x j j := by
  let v : Phase := fun i => if i = j then 1 else 0
  simpa [v,ite_mul,mul_ite] using hA x v

/-- The variable passive Schur window is automatic for rank-one active
restrictions of smooth solenoidal tensors. -/
theorem SmoothPassiveSolenoidalData.noFlatOn_rankOne_literalPassiveSchur_of_posMass
    {A : Field} {j : Fin 3} (hsol : SmoothPassiveSolenoidalData A (passiveExcept j))
    (hs : ∀ x i l, A x i l = A x l i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar (passiveExcept j) V) (hρi : PassiveInvariantScalar (passiveExcept j) ρ)
    {r : ℝ} (hρpos : ∀ᵐ x ∂(volume : Measure Cell), 0 < ρ x)
    (hratio : ∀ᵐ x ∂(volume : Measure Cell),
      r ≤ (passiveSliceLift (passiveExcept j) (literalPassiveSchurRayleighFloor A (passiveExcept j)) x+V x)/ρ x) :
    ∀ E < r, ∃ k : Phase, (∀ i ∈ passiveExcept j, k i = 0) ∧
      ¬ PresentWithPotentialAndMass A (potentialOperator V hV) (potentialOperator ρ hρ) k E := by
  have hP : (passiveExcept j).Nonempty := by fin_cases j <;> decide
  apply hsol.noFlatOn_weighted_literalPassiveSchur_of_posMass hP hs ha hell V ρ hV hρ hVi hρi hρpos hratio
  intro E _
  have hc := hsol.rankOne_active_phase_countable (fun x => ha.trans_le (realElliptic_entry_diag hell x j))
    (potentialOperator V hV) (potentialOperator ρ hρ) E
    (passiveMeanL2_potentialOperator_commute _ V hV hVi) (passiveMeanL2_potentialOperator_commute _ ρ hρ hρi)
  obtain ⟨t,_,ht⟩ := dense_iff_inter_open.mp (hc.dense_compl ℝ) univ isOpen_univ univ_nonempty
  exact ⟨rankOnePhase j t,rankOnePhase_passive_zero j t,ht⟩

theorem SmoothPassiveSolenoidalData.noFlatOn_rankOne_literalPassiveSchur_window
    {A : Field} {j : Fin 3} (hsol : SmoothPassiveSolenoidalData A (passiveExcept j))
    (hs : ∀ x i l, A x i l = A x l i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar (passiveExcept j) V) (hρi : PassiveInvariantScalar (passiveExcept j) ρ)
    {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hρfloor : ∀ᵐ x ∂(volume : Measure Cell), ρ₀ ≤ ρ x)
    (hratio : ∀ᵐ x ∂(volume : Measure Cell),
      r ≤ (passiveSliceLift (passiveExcept j) (literalPassiveSchurRayleighFloor A (passiveExcept j)) x+V x)/ρ x) :
    ∀ E < r, ∃ k : Phase, (∀ i ∈ passiveExcept j, k i = 0) ∧
      ¬ PresentWithPotentialAndMass A (potentialOperator V hV) (potentialOperator ρ hρ) k E :=
  hsol.noFlatOn_rankOne_literalPassiveSchur_of_posMass hs ha hell V ρ hV hρ hVi hρi
    (hρfloor.mono fun _ hx => hρ₀.trans_le hx) hratio

private theorem passiveSliceLift_continuous {P : Finset (Fin 3)} {f : ActiveCell P → ℝ}
    (hf : Continuous f) : Continuous (passiveSliceLift P f) :=
  hf.comp (continuous_snd.comp
    ((Homeomorph.piEquivPiSubtypeProd (· ∈ P) (fun _ : Fin 3 => UnitAddCircle)).continuous))

private theorem passiveSliceLift_invariant (P : Finset (Fin 3)) (f : ActiveCell P → ℝ) :
    PassiveInvariantScalar P (passiveSliceLift P f) := by
  intro i hi t
  apply Eventually.of_forall
  intro x
  unfold passiveSliceLift
  congr 1
  funext p
  change x p + (Pi.single i t : Cell) p = x p
  have hn : (p : Fin 3) ≠ i := by
    intro h
    exact p.property (h.symm ▸ hi)
  rw [Pi.single_eq_of_ne hn,add_zero]

/-- For continuous active potential and positive active mass, rank-one
smooth solenoidal tensors have an omitted phase at every real energy below
the exact infimum of `(ν(t)+V(t))/ρ(t)` over the active torus. -/
theorem SmoothPassiveSolenoidalData.noFlatOn_rankOne_below_actualPassiveSchur_cutoff
    {A : Field} {j : Fin 3} (hsol : SmoothPassiveSolenoidalData A (passiveExcept j))
    (hs : ∀ x i l, A x i l = A x l i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {V ρ : ActiveCell (passiveExcept j) → ℝ} (hV : Continuous V) (hρ : Continuous ρ) (hρpos : ∀ t, 0 < ρ t) :
    let P := passiveExcept j
    let Vcell := passiveSliceLift P V
    let ρcell := passiveSliceLift P ρ
    let hVcell := continuous_boundedPotential (passiveSliceLift_continuous hV)
    let hρcell := continuous_boundedPotential (passiveSliceLift_continuous hρ)
    let r := sInf (range fun t => (literalPassiveSchurRayleighFloor A P t+V t)/ρ t)
    ∀ E < r, ∃ k : Phase, (∀ i ∈ P, k i = 0) ∧
      ¬ PresentWithPotentialAndMass A (potentialOperator Vcell hVcell) (potentialOperator ρcell hρcell) k E := by
  intro P Vcell ρcell hVcell hρcell r
  obtain ⟨tρ,_,hρmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set (ActiveCell P)).Nonempty) hρ.continuousOn
  obtain ⟨tV,_,hVmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set (ActiveCell P)).Nonempty) hV.continuousOn
  have hP : P.Nonempty := by change (passiveExcept j).Nonempty; fin_cases j <;> decide
  have hν (t : ActiveCell P) : 0 ≤ literalPassiveSchurRayleighFloor A P t := by
    have hE := hsol.literalPassiveSchurRayleighFloor_isLeast_positive_present hP hs ha hell t
    exact hE.1.1.le
  have hb : BddBelow (range fun t : ActiveCell P => (literalPassiveSchurRayleighFloor A P t+V t)/ρ t) := by
    refine ⟨-|V tV|/ρ tρ,?_⟩
    intro q hq
    obtain ⟨t,ht⟩ := hq
    rw [← ht]
    apply (le_div_iff₀ (hρpos t)).mpr
    calc
      _ ≤ (-|V tV|/ρ tρ)*ρ tρ := mul_le_mul_of_nonpos_left (hρmin (mem_univ t))
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (hρpos tρ).le)
      _ = -|V tV| := div_mul_cancel₀ _ (hρpos tρ).ne'
      _ ≤ _ := (neg_abs_le _).trans ((hVmin (mem_univ t)).trans (le_add_of_nonneg_left (hν t)))
  exact hsol.noFlatOn_rankOne_literalPassiveSchur_window hs ha hell Vcell ρcell hVcell hρcell
    (passiveSliceLift_invariant P V) (passiveSliceLift_invariant P ρ) (hρpos tρ)
    (Eventually.of_forall fun x => hρmin (mem_univ (passiveSliceChart P x).2))
    (Eventually.of_forall fun x => csInf_le hb (mem_range_self (passiveSliceChart P x).2))

end PeriodicAcoustic
