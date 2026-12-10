import PeriodicAcoustic.Class38RootPhaseMargin
import PeriodicAcoustic.Class37SharpFiniteCutoff

/-! At degree two the strict root separation gives an explicit signed
gap on each nonzero axial half, without using a transverse scale. -/

noncomputable section

open MeasureTheory Polynomial Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem twice_sum_root_phase_le_of_relative_separation (roots : List ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (hroots : ∀ r ∈ roots, 1 < ‖r‖)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsep : ∀ r ∈ roots, δ ≤ 1-‖r‖⁻¹) :
    2*(roots.map (fun r => z/(z-r))).sum.re ≤ (roots.length : ℝ)*(1-δ/2) := by
  induction roots with
  | nil => simp
  | cons r roots ih =>
    have hr := twice_root_phase_le_of_relative_separation hz (hroots r List.mem_cons_self)
      hδ (hsep r List.mem_cons_self)
    have ht := ih (fun s hs => hroots s (List.mem_cons_of_mem r hs))
      (fun s hs => hsep s (List.mem_cons_of_mem r hs))
    simp only [List.map_cons,List.sum_cons,Complex.add_re,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hr,ht]

/-- A degree-two outer factor with a uniform relative root separation has
phase loss at most `2π(1-δ/2)` times its squared modulus. -/
theorem circlePolynomial_phaseFlux_le_of_degree_two_separated (roots : List ℂ)
    (hlen : roots.length ≤ 2) (hroots : ∀ r ∈ roots, 1 < ‖r‖)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₂ : δ ≤ 2) (hsep : ∀ r ∈ roots, δ ≤ 1-‖r‖⁻¹)
    (t : UnitAddCircle) :
    let p := linearFactorPolynomial roots
    (conj (circlePolynomialValue p t)*circlePolynomialMomentum p t).re ≤
      (2*Real.pi*(1-δ/2))*‖circlePolynomialValue p t‖^2 := by
  let z := fourier 1 t
  have hz : ‖z‖ = 1 := by dsimp only [z]; rw [fourier_one]; exact Circle.norm_coe _
  have hne (r : ℂ) (hr : r ∈ roots) : z ≠ r := fun he => (hroots r hr).ne' (he ▸ hz)
  have hlen' : (roots.length : ℝ) ≤ 2 := by exact_mod_cast hlen
  have ht := (twice_sum_root_phase_le_of_relative_separation roots z hz hroots hδ hsep).trans
    (mul_le_mul_of_nonneg_right hlen' (by linarith only [hδ₂]))
  dsimp only
  change (conj ((linearFactorPolynomial roots).eval z) *
    (((2*Real.pi : ℝ) : ℂ)*z*(linearFactorPolynomial roots).derivative.eval z)).re ≤ _
  rw [linearFactorPolynomial_phaseFlux_eq roots z hne,linearFactorPolynomial_angular_logDerivative roots z hne,
    Complex.normSq_eq_norm_sq]
  have hπ := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [hπ]

/-- The uniform degree-two same-sign bound on one positive axial slice. -/
theorem axialSlice_polynomial_anticommutator_lower_of_degree_two {α : Cell → ℝ}
    (hα : Continuous α) {a A : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A)
    (hdegree : AxialProfileDegree 2 α) (y : TransverseCell) (u : ℂ[X]) (hu : u.coeff 0 = 0) :
    Real.pi*a*Real.sqrt (a/A)*(∫ t, ‖circlePolynomialValue u t‖^2) ≤
      ∫ t, 2*α (axialCirclePoint t y)*(conj (circlePolynomialValue u t)*circlePolynomialMomentum u t).re := by
  obtain ⟨roots,c,hlen,hc,hroots,hαF⟩ := exists_outer_factor_axial_slice hα
    (fun x => ha.trans_le (hfloor x)) hdegree y
  have haA := (hfloor 0).trans (hcap 0)
  have hA := ha.trans_le haA
  let δ := Real.sqrt (a/A)/2
  let K := 2*Real.pi*(1-δ/2)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδ₂ : δ ≤ 2 := by
    have h := (Real.sqrt_le_sqrt ((div_le_one hA).mpr haA)).trans_eq Real.sqrt_one
    dsimp only [δ]
    linarith
  have hK : K ≤ 2*Real.pi*(((0 : ℕ) : ℝ)+1) := by
    dsimp only [K]
    have h := mul_le_mul_of_nonneg_left (show 1-δ/2 ≤ 1 by linarith only [hδ])
      (show 0 ≤ 2*Real.pi by positivity)
    simpa only [Nat.cast_zero,zero_add,mul_one] using h
  have hsep (r : ℂ) (hr : r ∈ roots) : δ ≤ 1-‖r‖⁻¹ := by
    apply relative_root_separation_of_normalized_degree_two roots hlen hroots ha hA hc _ hr
    intro t
    rw [← hαF]
    exact ⟨hfloor _,hcap _⟩
  have h := axialSlice_polynomial_anticommutator_lower_of_factor hα hfloor hc hK y
    (linearFactorPolynomial roots) hαF
    (circlePolynomial_phaseFlux_le_of_degree_two_separated roots hlen hroots hδ hδ₂ hsep)
    u (fun n hn => by simpa only [Nat.eq_zero_of_le_zero hn] using hu)
  convert h using 1
  dsimp only [K,δ]
  push_cast
  ring

private theorem positive_mode_slice_bound {ι : Type*} (S : Finset ι) (n : ι → ℤ) (g : ι → ℂ)
    {α : Cell → ℝ} (hα : Continuous α) {a A : ℝ} (ha : 0 < a)
    (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A) (hdegree : AxialProfileDegree 2 α)
    (y : TransverseCell) (hn : ∀ i ∈ S, 0 < n i) :
    let U (t : UnitAddCircle) := ∑ i ∈ S, g i*fourier (n i) t
    let DU (t : UnitAddCircle) := ∑ i ∈ S, (axialLabelMomentum (n i) : ℂ)*(g i*fourier (n i) t)
    Real.pi*a*Real.sqrt (a/A)*(∫ t, ‖U t‖^2) ≤
      ∫ t, 2*α (axialCirclePoint t y)*(conj (U t)*DU t).re := by
  obtain ⟨p,hp,hU,hDU⟩ := exists_circlePolynomial_of_positive_modes S n g (N := 0) hn
  simpa only [hU,hDU] using
    axialSlice_polynomial_anticommutator_lower_of_degree_two hα ha hfloor hcap hdegree y p (hp 0 le_rfl)

/-- Degree two gives a strict positive gap on the physical positive axial
half, including the first nonzero mode. -/
theorem axialAnticommutatorValue_lower_positive_of_degree_two
    {α : Cell → ℝ} (hα : Continuous α) {a A : ℝ} (ha : 0 < a)
    (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A) (hdegree : AxialProfileDegree 2 α)
    {u : formGraph 0} (hu : AxialL2SupportedOn (Ioi (0 : ℤ)) (formGraphValue 0 u)) :
    Real.pi*a*Real.sqrt (a/A)*‖formGraphValue 0 u‖^2 ≤
      axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  have h := axialAnticommutatorValue_lower_of_slice α hα (Real.pi*a*Real.sqrt (a/A))
    1 (Ioi (0 : ℤ)) (u := u) (hu := hu) ?_
  · simpa only [one_mul] using h
  intro J z y hJ
  dsimp only
  simp only [classicalFourierPolynomial_on_axial_slice,one_mul,← mul_assoc]
  simpa only [← mul_assoc] using positive_mode_slice_bound J (fun n => n 0)
    (fun n => z n*mFourier (fun j : Fin 2 => n j.succ) y) hα ha hfloor hcap hdegree y hJ

/-- The physical negative axial half has the opposite sign and the same gap. -/
theorem axialAnticommutatorValue_lower_negative_of_degree_two
    {α : Cell → ℝ} (hα : Continuous α) {a A : ℝ} (ha : 0 < a)
    (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A) (hdegree : AxialProfileDegree 2 α)
    {u : formGraph 0} (hu : AxialL2SupportedOn (Iio (0 : ℤ)) (formGraphValue 0 u)) :
    Real.pi*a*Real.sqrt (a/A)*‖formGraphValue 0 u‖^2 ≤
      -axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  have h := axialAnticommutatorValue_lower_of_slice α hα (Real.pi*a*Real.sqrt (a/A))
    (-1) (Iio (0 : ℤ)) (u := u) (hu := hu) ?_
  · simpa only [neg_one_mul] using h
  intro J z y hJ
  let g (n : Index) := z n*mFourier (fun j : Fin 2 => n j.succ) y
  have hn (n : Index) (hm : n ∈ J) : 0 < -(n 0) := neg_pos.mpr (hJ n hm)
  have hp := positive_mode_slice_bound J (fun n => -(n 0)) (fun n => conj (g n))
    hα ha hfloor hcap hdegree y hn
  have hneg := axialSlice_finiteMode_anticommutator_lower_negative_of_conj J (fun n => n 0) g α y _ hp
  dsimp only
  simp only [classicalFourierPolynomial_on_axial_slice,neg_one_mul]
  rw [integral_neg]
  simpa only [g,← mul_assoc] using hneg

/-- The positive half of the physical linked fibre has its signed
imaginary lower bound at every positive imaginary height. -/
theorem stationaryField_linkedPencil_im_lower_positive_of_degree_two
    (α : Cell → ℝ) (hα : Continuous α) {a A : ℝ} (ha : 0 < a)
    (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A) (hdegree : AxialProfileDegree 2 α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {u : formGraph 0}
    (hu : AxialL2SupportedOn (Ioi (0 : ℤ)) (formGraphValue 0 u)) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    τ*(Real.pi*a*Real.sqrt (a/A))*‖formGraphValue 0 u‖^2 ≤ (inner ℂ u (P u)).im := by
  dsimp only
  rw [stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (axialAnticommutatorValue_lower_positive_of_degree_two hα ha hfloor hcap hdegree hu) hτ

/-- The negative half is coercive after reversing the imaginary sign. -/
theorem stationaryField_linkedPencil_im_lower_negative_of_degree_two
    (α : Cell → ℝ) (hα : Continuous α) {a A : ℝ} (ha : 0 < a)
    (hfloor : ∀ x, a ≤ α x) (hcap : ∀ x, α x ≤ A) (hdegree : AxialProfileDegree 2 α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {u : formGraph 0}
    (hu : AxialL2SupportedOn (Iio (0 : ℤ)) (formGraphValue 0 u)) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    τ*(Real.pi*a*Real.sqrt (a/A))*‖formGraphValue 0 u‖^2 ≤ -(inner ℂ u (P u)).im := by
  dsimp only
  rw [stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ, mul_assoc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left
    (axialAnticommutatorValue_lower_negative_of_degree_two hα ha hfloor hcap hdegree hu) hτ

end PeriodicAcoustic.Class37
