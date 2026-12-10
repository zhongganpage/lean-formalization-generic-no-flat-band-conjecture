import PeriodicAcoustic.UniformApproximationCertificate
import PeriodicAcoustic.AffineCollisionContinuation
import PeriodicAcoustic.RationalSchurGramExtraction
import PeriodicAcoustic.RationalSchurTrialDensity
import PeriodicAcoustic.MassWeightedPassingInterval
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform energy and coefficient errors for rational trial certificates.
The trial is built once at a rational reference tensor and energy. -/

noncomputable section

open ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Pointwise entrywise error `δ` loses at most `3δ` in the ellipticity
floor. The loss comes from the dimension-three quadratic estimate. -/
theorem realElliptic_of_pointwise_approximation (A B : Field) {a δ : ℝ} (hδ : 0 ≤ δ)
    (hB : RealElliptic B a) (hAB : ∀ x i j, |A x i j - B x i j| ≤ δ) :
    RealElliptic A (a - 3*δ) := by
  intro x v
  let D : Field := fun x i j => A x i j - B x i j
  have h := (abs_le.mp (quadratic_abs_le_of_entry_bound D δ hδ hAB x v)).1
  have hDiff : (∑ i, ∑ j, D x i j * (v i*v j)) =
      (∑ i, ∑ j, A x i j * (v i*v j)) - (∑ i, ∑ j, B x i j * (v i*v j)) := by
    simp only [D, sub_mul, Finset.sum_sub_distrib]
  rw [hDiff] at h
  linear_combination h + hB x v

/-- A bound on the approximating direction controls displacement from the
reference amplitude. Each affine pencil is compared to just one rational
reference tensor at `t`, including when the actual amplitude `s` is real. -/
theorem entrywiseUniformError_affine_at_different_parameters (A C B D : Field)
    {δA δC M : ℝ} (hA : EntrywiseUniformError A B δA)
    (hC : EntrywiseUniformError C D δC)
    (hD : ∀ i j, ∀ᵐ x : Cell ∂volume, |D x i j| ≤ M) (s t : ℝ) :
    EntrywiseUniformError (affineField A C s) (affineField B D t)
      (δA + |s| * δC + |s-t| * M) := by
  intro i j
  filter_upwards [hA i j, hC i j, hD i j] with x hAx hCx hDx
  have h : affineField A C s x i j - affineField B D t x i j =
      (A x i j - B x i j) + s*(C x i j - D x i j) + (s-t)*D x i j := by
    unfold affineField
    ring
  rw [h]
  calc
    _ ≤ |A x i j - B x i j| + |s*(C x i j-D x i j)| + |(s-t)*D x i j| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (add_le_add hAx (mul_le_mul_of_nonneg_left hCx (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hDx (abs_nonneg _))

private theorem graphValue_opNorm_le_one : ‖formGraphValue 0‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖u.1 none‖ ≤ 1 * ‖u.1‖
  simpa only [one_mul] using PiLp.norm_apply_le u.1 none

set_option maxHeartbeats 1100000 in
/-- Changing only the physical energy costs at most its displacement in
the fixed graph Hilbert space. -/
theorem complexFormPencil_sub_norm_le_energy_error (A : Field) (hA : BoundedField A)
    (z : Fin 3 → ℂ) (E E₀ : ℝ) :
    ‖complexFormPencil A hA E z - complexFormPencil A hA E₀ z‖ ≤ |E-E₀| := by
  let V := formGraphValue (0 : Phase)
  let M : formGraph 0 →L[ℂ] formGraph 0 := V.adjoint.comp V
  have hVadj : ‖V.adjoint‖ = ‖V‖ := LinearIsometryEquiv.norm_map _ _
  have hV : ‖V‖ ≤ 1 := graphValue_opNorm_le_one
  have hV₀ : 0 ≤ ‖V‖ := V.opNorm_nonneg
  have hM : ‖M‖ ≤ 1 := (V.adjoint.opNorm_comp_le V).trans (by
    rw [hVadj]
    simpa only [one_mul] using mul_le_mul hV hV hV₀ zero_le_one)
  have he : complexFormPencil A hA E z - complexFormPencil A hA E₀ z =
      ((E₀ : ℂ)-(E : ℂ)) • M := by
    calc
      _ = (E₀ : ℂ) • M - (E : ℂ) • M := by
        simp only [complexFormPencil, M, V]
        abel
      _ = _ := (sub_smul (E₀ : ℂ) (E : ℂ) M).symm
  rw [he]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm E₀ E]
  exact mul_le_of_le_one_right (abs_nonneg _) hM

set_option maxHeartbeats 1400000 in
/-- Coefficient and energy errors add in the full pencil. The bound has
no dependence on the center of the energy window. -/
theorem complexFormPencil_sub_norm_le_uniform_and_energy_error (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (E E₀ : ℝ) (z : Fin 3 → ℂ)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hAB : EntrywiseUniformError A B δ)
    (hM : 0 ≤ M) (hz : ∀ i, ‖z i‖ ≤ M) :
    ‖complexFormPencil A hA E z - complexFormPencil B hB E₀ z‖ ≤ 9*(1+M)^2*δ + |E-E₀| := by
  let P := complexFormPencil A hA E z
  let Q := complexFormPencil B hB E z
  let R := complexFormPencil B hB E₀ z
  have hleft := complexFormPencil_sub_norm_le_of_uniform_error A B hA hB E z hδ hAB hM hz
  have hright := complexFormPencil_sub_norm_le_energy_error B hB z E E₀
  have h : (P-Q)+(Q-R) = P-R := by abel
  have hn := norm_add_le (P-Q) (Q-R)
  rw [h] at hn
  exact hn.trans (add_le_add hleft hright)

set_option maxHeartbeats 1200000 in
/-- Uniformly approximating the coefficients and rounding the energy
produces a rational reference pencil in any prescribed positive ball.
The rounded energy can remain strictly below a rational exterior cap. -/
theorem exists_rational_pencil_near_of_uniformApproximation
    (A : Field) (hA : BoundedField A) (E : ℝ) (q : Fin 3 → GaussianRat) (cap : ℚ)
    (hCap : E < fourierEnergyUnit*(cap : ℝ))
    (hApprox : ∀ δ > 0, ∃ B : RationalTrigTensor, EntrywiseUniformError B.toTrig.field A δ)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ B : RationalTrigTensor, ∃ e : ℚ, e < cap ∧
      ‖complexFormPencil B.toTrig.field B.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
        (rationalPhysicalComplexPhase q) - complexFormPencil A hA E (rationalPhysicalComplexPhase q)‖ < ρ := by
  let C := fourierEnergyUnit
  let z := rationalPhysicalComplexPhase q
  let M : ℝ := ∑ j, ‖z j‖
  let γ := 9*(1+M)^2
  have hC : 0 < C := fourierEnergyUnit_pos
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hz (j : Fin 3) : ‖z j‖ ≤ M := Finset.single_le_sum (fun i _ => norm_nonneg (z i)) (Finset.mem_univ j)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let δ := ρ/(2*γ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB⟩ := hApprox δ hδ
  let t := E/C
  have ht : t < (cap : ℝ) := (div_lt_iff₀ hC).mpr (by simpa only [mul_comm] using hCap)
  have hCE : C*t = E := by dsimp [t]; rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  let d := min ((cap-t)/2) (ρ/(2*C))
  have h₁ : 0 < ((cap : ℝ)-t)/2 := by positivity
  have h₂ : 0 < ρ/(2*C) := by positivity
  have hd : 0 < d := lt_min h₁ h₂
  obtain ⟨e,hlo,hhi⟩ := exists_rat_btwn (lt_add_of_pos_right t hd)
  have heCap : (e : ℝ) < (cap : ℝ) := by
    have h := min_le_left (((cap : ℝ)-t)/2) (ρ/(2*C))
    linarith only [show d ≤ ((cap : ℝ)-t)/2 from h, hhi, ht]
  have hEn : |C*(e : ℝ)-E| < ρ/2 := by
    rw [← hCE, ← mul_sub, abs_of_pos (mul_pos hC (sub_pos.mpr hlo))]
    have hu : C*((e : ℝ)-t) < C*(ρ/(2*C)) :=
      mul_lt_mul_of_pos_left ((sub_lt_iff_lt_add'.mpr hhi).trans_le (min_le_right _ _)) hC
    have hEq : C*(ρ/(2*C)) = ρ/2 := by field_simp
    exact hu.trans_eq hEq
  have hErr := complexFormPencil_sub_norm_le_uniform_and_energy_error
    B.toTrig.field A B.toTrig.boundedField hA (C*(e : ℝ)) E z hδ.le hB hM hz
  have hδEq : γ*δ = ρ/2 := by dsimp only [δ]; field_simp
  refine ⟨B,e,by exact_mod_cast heCap,hErr.trans_lt ?_⟩
  change γ*δ + |C*(e : ℝ)-E| < ρ
  linarith only [hδEq,hEn]

/-- Bounds on the three physical errors can be checked using only rational
arithmetic. The divisors 6 and 36 are rational lower bounds for the two
Fourier scale factors. -/
theorem physical_margin_of_normalized_rational_margin {L R G errL errR errG : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hErrL : 0 ≤ errL) (hErrR : 0 ≤ errR) (hErrG : 0 ≤ errG)
    (hm : (L+errL/6)*(R+errR/6) < G-errG/36) :
    (Real.sqrt fourierEnergyUnit*L+errL)*(Real.sqrt fourierEnergyUnit*R+errR) <
      fourierEnergyUnit*G-errG := by
  let C := fourierEnergyUnit
  let s := Real.sqrt C
  have hC : 0 < C := fourierEnergyUnit_pos
  have hs : 0 < s := Real.sqrt_pos.mpr hC
  have h36 : (36 : ℝ) ≤ C := by
    unfold C fourierEnergyUnit
    nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
  have h6 : (6 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by norm_num; exact h36)
  have hSL : errL/s ≤ errL/6 := div_le_div_of_nonneg_left hErrL (by norm_num) h6
  have hSR : errR/s ≤ errR/6 := div_le_div_of_nonneg_left hErrR (by norm_num) h6
  have hSG : errG/C ≤ errG/36 := div_le_div_of_nonneg_left hErrG (by norm_num) h36
  have hN : (L+errL/s)*(R+errR/s) < G-errG/C :=
    (mul_le_mul (add_le_add le_rfl hSL) (add_le_add le_rfl hSR)
      (by positivity) (by positivity)).trans_lt (hm.trans_le (sub_le_sub_left hSG _))
  have hss : s*s = C := by rw [← pow_two]; exact Real.sq_sqrt hC.le
  have hMul (x y : ℝ) : s*x+y = s*(x+y/s) := by field_simp
  change (s*L+errL)*(s*R+errR) < C*G-errG
  rw [hMul L errL, hMul R errR]
  calc
    _ = (s*s)*((L+errL/s)*(R+errR/s)) := by ring
    _ = C*((L+errL/s)*(R+errR/s)) := by rw [hss]
    _ < C*(G-errG/C) := mul_lt_mul_of_pos_left hN hC
    _ = _ := by field_simp

end PeriodicAcoustic

namespace PeriodicAcoustic.RationalTrigTensor

open ComplexResidual

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1800000 in
/-- A single passing rational point certificate omits the given phase on
a whole parameter–energy rectangle. The rational Fourier reference and its
three Gram witnesses are used unchanged across the rectangle. -/
theorem not_complexPresent_on_approximate_schurPoint_rectangle
    (B : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper cap e : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (A : ℝ → Field) (hA : ∀ s, BoundedField (A s))
    {α β δ σ M d r l : ℝ}
    (hSym : ∀ s ∈ Set.Icc α β, ∀ x i j, A s x i j = A s x j i)
    (hEll : ∀ s ∈ Set.Icc α β, RealElliptic (A s) (a : ℝ))
    (hUpper : ∀ s ∈ Set.Icc α β, ∀ x (v : Phase),
      ∑ i, ∑ j, A s x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hW : ∀ n ∉ S, W.weight n = fourierEnergyUnit * (rationalSharpExteriorWeight a upper cap
      (fun j => (q j).re) (fun j => (q j).im) n : ℝ))
    (hPass : B.schurPointPasses q a upper cap e X c = true)
    (hδ : 0 ≤ δ) (hAB : ∀ s ∈ Set.Icc α β, EntrywiseUniformError (A s) B.toTrig.field δ)
    (hCap : fourierEnergyUnit * (e : ℝ) + σ ≤ fourierEnergyUnit * (cap : ℝ))
    (hM : 0 ≤ M) (hz : ∀ j, ‖rationalPhysicalComplexPhase q j‖ ≤ M)
    (hd : ‖weightedExteriorPhysicalMap W S‖ ≤ d)
    (hr : ‖rawTrialDifference S (X.rawRight hFS)‖ ≤ r)
    (hl : ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖ ≤ l)
    (hgap : let ρ := 9*(1+M)^2*δ + σ
      (Real.sqrt fourierEnergyUnit*(c.left.bound : ℝ) + d*l*ρ) *
        (Real.sqrt fourierEnergyUnit*(c.right.bound : ℝ) + d*r*ρ) <
          fourierEnergyUnit*(c.effective.bound : ℝ) - l*r*ρ) :
    ∀ s ∈ Set.Icc α β, ∀ E ∈ Set.Icc (fourierEnergyUnit*(e : ℝ)-σ) (fourierEnergyUnit*(e : ℝ)+σ),
      ¬ ComplexPresent (A s) (hA s) E (rationalPhysicalComplexPhase q) := by
  intro s hs E hE
  have hrad : |E-fourierEnergyUnit*(e : ℝ)| ≤ σ := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hP := complexFormPencil_sub_norm_le_uniform_and_energy_error (A s) B.toTrig.field
    (hA s) B.toTrig.boundedField E (fourierEnergyUnit*(e : ℝ)) (rationalPhysicalComplexPhase q)
    hδ (hAB s hs) hM hz
  exact B.not_complexPresent_of_schurPointPasses_pencil_error q a upper cap e X c hFS W (A s) (hA s)
    (hSym s hs) (hEll s hs) (hUpper s hs) hW hPass E (hE.2.trans hCap)
    (hP.trans (add_le_add le_rfl hrad)) hd hr hl hgap

set_option maxHeartbeats 2100000 in
/-- At an omitted energy, an arbitrary bounded elliptic field admits
finite Gaussian-rational trials and a chart with rational sharp weights.
The true field is used to choose the trials before any approximation. -/
theorem exists_rationalTrial_for_omitting_field
    (A : Field) (hA : BoundedField A) (hSym : ∀ x i j, A x i j = A x j i)
    (q : Fin 3 → GaussianRat) (a upper cap : ℚ) (E : ℝ) (ha : 0 < a)
    (hEll : RealElliptic A (a : ℝ))
    (hUpper : ∀ x (v : Phase), ∑ i, ∑ j, A x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hCap : E < fourierEnergyUnit*(cap : ℝ))
    (hO : ¬ ComplexPresent A hA E (rationalPhysicalComplexPhase q)) :
    ∃ (S F : Finset Index) (hFS : Disjoint F S) (W : ComparableFourierWeight) (X : SchurTrial S F) (m : ℝ),
      (∀ n ∉ S, W.weight n = fourierEnergyUnit * (rationalSharpExteriorWeight a upper cap
        (fun j => (q j).re) (fun j => (q j).im) n : ℝ)) ∧
      0 < m ∧ MassWeightedPasses A hA E (rationalPhysicalComplexPhase q) S W
        (weightedRightTrialOfRaw W S (X.rawRight hFS)) (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS)) m := by
  let k := physicalPhase (fun j => ((q j).re : ℝ))
  let b := physicalPhase (fun j => ((q j).im : ℝ))
  let B := (upper : ℝ) * ∑ j, (b j)^2
  let H := fourierEnergyUnit*(cap : ℝ)
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hphase : phaseWithImaginaryPart k b = rationalPhysicalComplexPhase q :=
    (rationalPhysicalComplexPhase_eq_split q).symm
  obtain ⟨K,W,F,R,L,δ,m,hFS,hR,hL,hW,hδ,_,_,hPass,_⟩ :=
    exists_sharp_rawInterval_of_not_complexPresent A hA hSym har hEll k b
      (imaginaryPhaseQuadratic_le_of_upper _ b hUpper) (H := H) hCap (hphase.symm ▸ hO)
  have hcenter : E ∈ Set.Icc (E-δ) (E+δ) := ⟨by linarith,by linarith⟩
  have hAt := massWeightedPasses_of_rawIntervalPasses A hA (phaseWithImaginaryPart k b)
    (modeCube K) W R L hPass hcenter
  rw [hphase] at hAt
  obtain ⟨X,m',hm',hPass'⟩ := exists_rationalTrial_of_massWeightedPasses A hA E
    (rationalPhysicalComplexPhase q) (modeCube K) F hFS W R L hR hL hAt
  refine ⟨modeCube K,F,hFS,W,X,m',fun n hn => (hW n hn).trans ?_,hm',hPass'⟩
  exact rationalSharpExteriorWeight_eq_physical a upper cap _ _ n

private theorem exists_schur_reference_slack {L R G L₀ R₀ m d l r : ℝ}
    (hL : L₀ < L) (hR : R₀ < R) (hG : G < m) (hMargin : L*R < G) :
    ∃ ρ > 0, L₀+d*l*ρ < L ∧ R₀+d*r*ρ < R ∧ G < m-l*r*ρ ∧
      (L+d*l*ρ)*(R+d*r*ρ) < G-l*r*ρ := by
  let U : Set ℝ := {t | L₀+d*l*t < L} ∩ {t | R₀+d*r*t < R} ∩
    {t | G < m-l*r*t} ∩ {t | (L+d*l*t)*(R+d*r*t) < G-l*r*t}
  have hCL : Continuous (fun t : ℝ => L₀+d*l*t) := by fun_prop
  have hCR : Continuous (fun t : ℝ => R₀+d*r*t) := by fun_prop
  have hCM : Continuous (fun t : ℝ => m-l*r*t) := by fun_prop
  have hCG : Continuous (fun t : ℝ => G-l*r*t) := by fun_prop
  have hCP : Continuous (fun t : ℝ => (L+d*l*t)*(R+d*r*t)) := by fun_prop
  have hU : IsOpen U := (((isOpen_lt hCL continuous_const).inter (isOpen_lt hCR continuous_const)).inter
    (isOpen_lt continuous_const hCM)).inter (isOpen_lt hCP hCG)
  have hmem : 0 ∈ U := by
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, mul_zero, add_zero, sub_zero]
    exact ⟨⟨⟨hL,hR⟩,hG⟩,hMargin⟩
  obtain ⟨θ, hθ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hmem)
  have hhalf : θ/2 ∈ Metric.ball (0 : ℝ) θ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < θ/2)]
    linarith
  have h : θ/2 ∈ U := hball hhalf
  exact ⟨θ/2, by positivity, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem map_norm_nonnegative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) : 0 ≤ ‖T‖ := T.opNorm_nonneg

private theorem map_norm_le_add_error {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T P : X →L[ℂ] Y) : ‖T‖ ≤ ‖P‖ + ‖T-P‖ := by
  have h := norm_add_le P (T-P)
  rw [show P + (T-P) = T from by abel] at h
  exact h

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6000 in
/-- Once an actual pencil has fixed rational trials with strict slack,
all rational reference pencils in a small operator-norm ball have the three
exact Gram witnesses. A single positive transfer budget works throughout
that ball. The rational reference tensor need not itself be elliptic. -/
theorem exists_schurPoint_reference_budget_of_massWeightedPasses
    (A : Field) (hA : BoundedField A) (E : ℝ) (q : Fin 3 → GaussianRat)
    (a upper cap : ℚ) (ha : 0 < a)
    {S F : Finset Index} (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (hW : ∀ n ∉ S, W.weight n = fourierEnergyUnit * (rationalSharpExteriorWeight a upper cap
      (fun j => (q j).re) (fun j => (q j).im) n : ℝ))
    {d r l m : ℝ} (hd : ‖weightedExteriorPhysicalMap W S‖ ≤ d)
    (hr : ‖rawTrialDifference S (X.rawRight hFS)‖ ≤ r)
    (hl : ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖ ≤ l)
    (hPass : MassWeightedPasses A hA E (rationalPhysicalComplexPhase q) S W
      (weightedRightTrialOfRaw W S (X.rawRight hFS)) (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS)) m) :
    ∃ ρ > 0, ∀ (B : RationalTrigTensor) (e : ℚ), e ≤ cap →
      ‖complexFormPencil B.toTrig.field B.toTrig.boundedField (fourierEnergyUnit * (e : ℝ))
        (rationalPhysicalComplexPhase q) - complexFormPencil A hA E (rationalPhysicalComplexPhase q)‖ ≤ ρ →
      ∃ c : SchurPointWitness S, B.schurPointPasses q a upper cap e X c = true ∧
        (Real.sqrt fourierEnergyUnit*(c.left.bound : ℝ) + d*l*ρ) *
          (Real.sqrt fourierEnergyUnit*(c.right.bound : ℝ) + d*r*ρ) <
            fourierEnergyUnit*(c.effective.bound : ℝ) - l*r*ρ := by
  let z := rationalPhysicalComplexPhase q
  let R := X.rawRight hFS
  let L := X.rawLeftAdjoint hFS
  let pL := massWeightedLeftResidualOfRaw A hA E z S W L
  let pR := massWeightedRightResidualOfRaw A hA E z S W R
  let pM := massWeightedTrialEffectiveOfRaw A hA E z S W R L
  let C := fourierEnergyUnit
  let s := Real.sqrt C
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hs : 0 < s := Real.sqrt_pos.mpr fourierEnergyUnit_pos
  have hss : s*s = C := by rw [← pow_two]; exact Real.sq_sqrt fourierEnergyUnit_pos.le
  have hpL₀ := @map_norm_nonnegative (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ ne _ _ pL
  have hpR₀ := @map_norm_nonnegative (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pR
  have hm : ‖pL‖*‖pR‖ < m := hPass.2
  have hscaled : (‖pL‖/s)*(‖pR‖/s) < m/C := by
    rw [div_mul_div_comm, hss]
    exact div_lt_div_of_pos_right hm fourierEnergyUnit_pos
  obtain ⟨u,v,w,hUL,hVR,hWM,hmuv⟩ := exists_rational_product_margin
    (div_nonneg hpL₀ hs.le) (div_nonneg hpR₀ hs.le) hscaled
  have hu₀ : (0 : ℝ) < (u : ℝ) := (div_nonneg hpL₀ hs.le).trans_lt hUL
  have hv₀ : (0 : ℝ) < (v : ℝ) := (div_nonneg hpR₀ hs.le).trans_lt hVR
  have hw₀ : 0 < w := (mul_pos (by exact_mod_cast hu₀) (by exact_mod_cast hv₀)).trans hmuv
  have hhL : ‖pL‖ < s*(u : ℝ) := ((div_lt_iff₀ hs).mp hUL).trans_eq (mul_comm _ _)
  have hhR : ‖pR‖ < s*(v : ℝ) := ((div_lt_iff₀ hs).mp hVR).trans_eq (mul_comm _ _)
  have hhM : C*(w : ℝ) < m := by simpa [mul_comm C] using (lt_div_iff₀ fourierEnergyUnit_pos).mp hWM
  have hhProd : (s*(u : ℝ))*(s*(v : ℝ)) < C*(w : ℝ) := calc
    _ = (s*s)*((u : ℝ)*(v : ℝ)) := by ring
    _ = C*((u : ℝ)*(v : ℝ)) := by rw [hss]
    _ < _ := mul_lt_mul_of_pos_left (by exact_mod_cast hmuv) fourierEnergyUnit_pos
  obtain ⟨ρ,hρ,hεL,hεR,hεM,hεProd⟩ := exists_schur_reference_slack
    (d := d) (l := l) (r := r) hhL hhR hhM hhProd
  let weight (n : Index) := rationalSharpExteriorWeight a upper cap (fun j => (q j).re) (fun j => (q j).im) n
  have hweight (n : Index) (hn : n ∉ S) : 0 < weight n := by
    have h := W.weight_pos n
    rw [hW n hn] at h
    exact_mod_cast (pos_of_mul_pos_right h fourierEnergyUnit_pos.le)
  obtain ⟨N,K,hFloor⟩ := exists_rationalExteriorFloorPasses a upper cap _ _ S ha hweight
  refine ⟨ρ,hρ,?_⟩
  intro B e he hP
  let Eb := C*(e : ℝ)
  let qL := B.physicalLeftResidual q e X hFS W
  let qR := B.physicalRightResidual q e X hFS W
  let qM := B.physicalTrialEffective q e X hFS W
  let w' (n : B.schurExteriorRows S F) := weight n.1
  have hw' (n : B.schurExteriorRows S F) : 0 < w' n := hweight n.1 (Finset.mem_sdiff.mp n.2).2
  have hW' (n : B.schurExteriorRows S F) : W.weight n.1 = C*(w' n : ℝ) := hW n.1 (Finset.mem_sdiff.mp n.2).2
  have hd₀ := (@map_norm_nonnegative (exteriorGraph 0 S) (formGraph 0) _ ne _ ng
    (weightedExteriorPhysicalMap W S)).trans hd
  have hr₀ := @map_norm_nonnegative (EuclideanSpace ℂ S) (formGraph 0) _ _ _ ng (rawTrialDifference S R)
  have hl₀ := @map_norm_nonnegative (EuclideanSpace ℂ S) (formGraph 0) _ _ _ ng (rawTrialDifference S L)
  have hp₀ := @map_norm_nonnegative (formGraph 0) (formGraph 0) _ ng _ ng
    (complexFormPencil B.toTrig.field B.toTrig.boundedField Eb z - complexFormPencil A hA E z)
  have hΔL : ‖qL-pL‖ ≤ d*l*ρ :=
    (massWeightedLeftResidual_sub_norm_le_pencil B.toTrig.field A B.toTrig.boundedField hA Eb E z S W L).trans
      (mul_le_mul (mul_le_mul hd hl hl₀ hd₀) hP hp₀ (mul_nonneg hd₀ (hl₀.trans hl)))
  have hΔR : ‖qR-pR‖ ≤ d*r*ρ :=
    (massWeightedRightResidual_sub_norm_le_pencil B.toTrig.field A B.toTrig.boundedField hA Eb E z S W R).trans
      (mul_le_mul (mul_le_mul hd hr hr₀ hd₀) hP hp₀ (mul_nonneg hd₀ (hr₀.trans hr)))
  have hΔM : ‖qM-pM‖ ≤ l*r*ρ :=
    (massWeightedTrialEffective_sub_norm_le_pencil B.toTrig.field A B.toTrig.boundedField hA Eb E z S W R L).trans
      (mul_le_mul (mul_le_mul hl hr hr₀ (hl₀.trans hl)) hP hp₀ (mul_nonneg (hl₀.trans hl) (hr₀.trans hr)))
  have hqL := @map_norm_le_add_error (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ ne _ _ qL pL
  have hqR := @map_norm_le_add_error (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne qR pR
  obtain ⟨gL,hgL,hCheckL⟩ := B.exists_leftResidualGram_of_opNorm_le q e X hFS W w' hw' hW' u
    (by exact_mod_cast hu₀.le) (hqL.trans ((add_le_add le_rfl hΔL).trans hεL.le))
  obtain ⟨gR,hgR,hCheckR⟩ := B.exists_rightResidualGram_of_opNorm_le q e X hFS W w' hw' hW' v
    (by exact_mod_cast hv₀.le) (hqR.trans ((add_le_add le_rfl hΔR).trans hεR.le))
  have hLower : ∀ t, (m-l*r*ρ)*‖t‖ ≤ ‖qM t‖ :=
    @lower_bound_of_operator_error (EuclideanSpace ℂ S) (EuclideanSpace ℂ S) _ _ _ _ pM qM m (l*r*ρ) hPass.1 hΔM
  obtain ⟨gM,hgM,hCheckM⟩ := B.exists_effectiveGram_of_lower_bound q e X hFS W w hw₀.le
    (fun t => (mul_le_mul_of_nonneg_right hεM.le (norm_nonneg t)).trans (hLower t))
  refine ⟨⟨N,K,gR,gL,gM⟩,?_,?_⟩
  · simp only [schurPointPasses, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hFloor,⟨he,by simpa only [hgL,hgR,hgM] using hmuv⟩,hCheckR,hCheckL,hCheckM⟩
  · simpa only [hgL,hgR,hgM] using hεProd

end PeriodicAcoustic.RationalTrigTensor
