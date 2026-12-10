import PeriodicAcoustic.ScalarLimits
import PeriodicAcoustic.ScalarCongruenceLimit

/-! All-energy exclusion under first- and second-derivative approximation
of a positive real scalar multiplier. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter Set
open scoped InnerProductSpace ComplexConjugate Topology BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Physical scalar multiplier and first and contracted second derivatives
obtained as strong limits along the same Fourier polynomial approximation. -/
structure ScalarMultiplierApproximation {ι : Type*} (l : Filter ι)
    (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ) where
  supports : ι → Finset Index
  coeff : ι → Index → ℂ
  value : CellL2 →L[ℂ] CellL2
  derivative : Fin 3 → CellL2 →L[ℂ] CellL2
  hessian : CellL2 →L[ℂ] CellL2
  realValue : ∀ t x, conj (scalarFourierValue (supports t) (coeff t) x) =
    scalarFourierValue (supports t) (coeff t) x
  imaginaryDerivative : ∀ t j x, conj (scalarFourierValue (supports t) (scalarDCoeff (coeff t) j) x) =
    -scalarFourierValue (supports t) (scalarDCoeff (coeff t) j) x
  value_ae : ∀ g, ∀ᵐ x ∂(volume : Measure Cell), value g x = (f x : ℂ) * g x
  value_limit : ∀ g, Tendsto (fun t => fourierScalarL2Mul (supports t) (coeff t) g) l (𝓝 (value g))
  derivative_limit : ∀ j g, Tendsto (fun t => fourierScalarL2Mul (supports t)
    (scalarDCoeff (coeff t) j) g) l (𝓝 (derivative j g))
  hessian_limit : ∀ g, Tendsto (fun t => scalarHessianCorrection B (supports t) (coeff t) g) l
    (𝓝 (hessian g))

theorem physical_scalar_coercive (f : Cell → ℝ) (F : CellL2 →L[ℂ] CellL2)
    (hF : ∀ g, ∀ᵐ x ∂(volume : Measure Cell), F g x = (f x : ℂ) * g x)
    (m : ℝ) (hm : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x) : ComplexCoercive (H := CellL2) F m := by
  intro u
  have hn : ‖u‖^2 = ∫ x, ‖u x‖^2 := (mass_eq_norm u).symm.trans (mass_fourierCoeff u)
  rw [hn, ← integral_const_mul, L2.inner_def]
  change _ ≤ RCLike.re (∫ x, inner ℂ (u x) (F u x))
  rw [← integral_re (L2.integrable_inner u (F u))]
  apply integral_mono_ae (((Lp.memLp u).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul m)
    (L2.integrable_inner u (F u)).re
  filter_upwards [hF u, hm] with x hx hb
  change _ ≤ (inner ℂ (u x) (F u x)).re
  rw [hx]
  change _ ≤ (inner ℂ (u x) ((f x : ℂ) • u x)).re
  rw [inner_smul_right (u x) (u x) (f x : ℂ), inner_self_eq_norm_sq_to_K]
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using mul_le_mul_of_nonneg_right hb (sq_nonneg ‖u x‖)

/-- A bijective graph map carrying the sesquilinear form at one energy to
the target form at zero transports the complete weak fibre equation. -/
theorem potential_present_congr (A C : Field) (k k' : Phase) (E : ℝ)
    (Q W : CellL2 →L[ℂ] CellL2) (G : formGraph k →L[ℂ] formGraph k') (hG : Function.Bijective G)
    (hform : ∀ v u : formGraph k,
      weakForm C (formGraphEquiv k' (G v)) (formGraphEquiv k' (G u)) +
        inner ℂ (formGraphValue k' (G v)) (W (formGraphValue k' (G u))) =
      weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
        inner ℂ (formGraphValue k v) (Q (formGraphValue k u)) -
        (E : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u)) :
    PresentWithPotential A Q k E ↔ PresentWithPotential C W k' 0 := by
  have heval {p} (u : formGraph p) : (formGraphEquiv p u).val = formGraphValue p u := rfl
  have hval {p} (u : formGraph p) : (formGraphEquiv p u).val ≠ 0 ↔ u ≠ 0 := by
    change formGraphValue p u ≠ 0 ↔ u ≠ 0
    exact not_congr ⟨formGraph_zero_of_value_zero p u, fun hz => hz ▸ (formGraphValue p).map_zero⟩
  have hne (u : formGraph k) : G u ≠ 0 ↔ u ≠ 0 :=
    not_congr ⟨fun hz => hG.1 (hz.trans G.map_zero.symm), fun hz => hz ▸ G.map_zero⟩
  constructor
  · rintro ⟨u, hu, heq⟩
    obtain ⟨u, rfl⟩ := (formGraphEquiv k).surjective u
    refine ⟨formGraphEquiv k' (G u), (hval _).2 ((hne _).2 ((hval _).1 hu)), ?_⟩
    intro v
    obtain ⟨v, rfl⟩ := (formGraphEquiv k').surjective v
    obtain ⟨v, rfl⟩ := hG.2 v
    rw [heval, heval, hform]
    simpa only [heval, Complex.ofReal_zero, zero_mul, sub_eq_zero] using heq (formGraphEquiv k v)
  · rintro ⟨u, hu, heq⟩
    obtain ⟨u, rfl⟩ := (formGraphEquiv k').surjective u
    obtain ⟨u, rfl⟩ := hG.2 u
    refine ⟨formGraphEquiv k u, (hval _).2 ((hne _).1 ((hval _).1 hu)), ?_⟩
    intro v
    obtain ⟨v, rfl⟩ := (formGraphEquiv k).surjective v
    apply sub_eq_zero.mp
    simp only [heval]
    rw [← hform]
    simpa [heval] using heq (formGraphEquiv k' (G v))

theorem presentWithPotential_zero (A : Field) (k : Phase) (E : ℝ) :
    PresentWithPotential A 0 k E ↔ Present A k E := by
  simp [PresentWithPotential, Present]

/-- For each energy the same bounded correction applies simultaneously at all real phases. -/
theorem ScalarMultiplierApproximation.exists_constantPotential_with_perturbation
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (m : ℝ) (hm : 0 < m) (hfloor : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = B i j * f x ^ 2)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    ∃ W : CellL2 →L[ℂ] CellL2, ∀ k, PresentWithPotential A Q k E ↔
      PresentWithPotential (constantTensor B hB).field W k 0 := by
  let hco := physical_scalar_coercive f p.value p.value_ae m hfloor
  let J := (hco.equiv hm).symm.toContinuousLinearMap
  have hJ (g : CellL2) : J (p.value g) = g := (hco.equiv hm).symm_apply_apply g
  let W := -(p.hessian.comp J) + J.adjoint.comp (Q.comp J) - (E : ℂ) • J.adjoint.comp J
  refine ⟨W, fun k => ?_⟩
  obtain ⟨G, hG, hGt⟩ := exists_graphMultiplier_of_fourier_approx k p.supports p.coeff
    p.value p.derivative p.value_limit p.derivative_limit
  apply potential_present_congr A (constantTensor B hB).field k k E Q W G (graphMultiplier_bijective hG hm hco)
  intro v u
  rw [scalar_congruence_of_strong_limits B hB p.supports p.coeff p.realValue p.imaginaryDerivative
    f p.value p.hessian p.value_ae p.value_limit p.hessian_limit A hA hs k G hGt,
    hG.value, hG.value]
  simp only [W, sub_apply, neg_apply, smul_apply, add_apply, inner_add_right,
    ContinuousLinearMap.comp_apply, hJ, inner_sub_right,
    inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  ring

theorem ScalarMultiplierApproximation.exists_constantPotential {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (m : ℝ) (hm : 0 < m) (hfloor : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = B i j * f x ^ 2) (E : ℝ) :
    ∃ W : CellL2 →L[ℂ] CellL2, ∀ k, Present A k E ↔
      PresentWithPotential (constantTensor B hB).field W k 0 := by
  simpa only [presentWithPotential_zero] using
    p.exists_constantPotential_with_perturbation hB m hm hfloor A hA hs 0 E

theorem ScalarMultiplierApproximation.perturbed_omitted_in_open {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (m : ℝ) (hm : 0 < m) (hf : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = B i j * f x ^ 2)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential A Q k E := by
  obtain ⟨W, hW⟩ := p.exists_constantPotential_with_perturbation hB m hm hf A hA hs Q E
  obtain ⟨k, hk, hn⟩ := constantTensor_potential_omitted_in_open B hB a ha hell W 0 U ho hne
  exact ⟨k, hk, fun hp => hn ((hW k).mp hp)⟩

theorem ScalarMultiplierApproximation.omitted_in_open {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (m : ℝ) (hm : 0 < m) (hf : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = B i j * f x ^ 2)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E := by
  obtain ⟨W, hW⟩ := p.exists_constantPotential hB m hm hf A hA hs E
  obtain ⟨k, hk, hne⟩ := constantTensor_potential_omitted_in_open B hB a ha hell W 0 U ho hne
  exact ⟨k, hk, fun hp => hne ((hW k).mp hp)⟩

theorem ScalarMultiplierApproximation.noFlatOn_univ {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (m : ℝ) (hm : 0 < m) (hf : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = B i j * f x ^ 2)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a) : NoFlatOn A Set.univ := by
  intro E _
  obtain ⟨k, _, hk⟩ := p.omitted_in_open hB m hm hf A hA hs a ha hell E Set.univ isOpen_univ univ_nonempty
  exact ⟨k, hk⟩

end PeriodicAcoustic
