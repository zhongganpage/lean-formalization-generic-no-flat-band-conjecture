import PeriodicAcoustic.BlochCoreTransport
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Passing from smooth compactly supported test functions to the closed
whole-space form domain in the forward direction of the Bloch transform. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

section FiniteFamilies

variable {X H J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [Fintype J]

private theorem exists_common_ae_subsequence (F : ℕ → J → X → H) (G : J → X → H)
    (h : ∀ j, TendstoInMeasure μ (fun n => F n j) atTop (G j)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, ∀ᵐ x ∂μ, Tendsto (fun n => F (s n) j x) atTop (𝓝 (G j x)) := by
  classical
  have hfin (T : Finset J) : ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ j ∈ T, ∀ᵐ x ∂μ, Tendsto (fun n => F (s n) j x) atTop (𝓝 (G j x)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert j T hj ih =>
      obtain ⟨s, hs, hsT⟩ := ih
      obtain ⟨t, ht, htj⟩ := ((h j).comp hs.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨s ∘ t, hs.comp ht, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact htj
      · exact (hsT i hi').mono fun _ h₀ => h₀.comp ht.tendsto_atTop
  obtain ⟨s, hs, hT⟩ := hfin Finset.univ
  exact ⟨s, hs, fun j => hT j (Finset.mem_univ _)⟩

/-- A pointwise closed constraint defines a closed set of finite Bochner L²
families when the constraint is imposed almost everywhere. -/
theorem isClosed_ae_mem_closed_fibre_family (S : X → Set (J → H)) (hS : ∀ x, IsClosed (S x)) :
    IsClosed {F : J → Lp H 2 μ | ∀ᵐ x ∂μ, (fun j => F j x) ∈ S x} := by
  rw [← closure_subset_iff_isClosed]
  intro G hG
  obtain ⟨F, hF, hlim⟩ := mem_closure_iff_seq_limit.mp hG
  have hL (j : J) : Tendsto (fun n => F n j) atTop (𝓝 (G j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hlim
  obtain ⟨s, _, hs⟩ := exists_common_ae_subsequence (fun n j x => F n j x) (fun j x => G j x)
    (fun j => tendstoInMeasure_of_tendsto_Lp (hL j))
  have hcore (n : ℕ) : ∀ᵐ x ∂μ, (fun j => F (s n) j x) ∈ S x := hF (s n)
  filter_upwards [ae_all_iff.mpr hs, ae_all_iff.mpr hcore] with x hx hcorex
  exact (hS x).mem_of_tendsto (tendsto_pi_nhds.mpr hx) (Eventually.of_forall hcorex)

end FiniteFamilies

abbrev BlochFormIndex := Option (Fin 3)
abbrev WholeSpaceFormData := BlochFormIndex → WholeSpaceL2
abbrev BlochFormData := BlochFormIndex → BlochFieldL2

def wholeSpaceCoreGraphData (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    WholeSpaceFormData := fun j => j.elim (wholeSpaceCore u hu hs) (wholeSpaceCoreMomentum u hu hs)

/-- The closed graph of whole-space form-domain data, defined from smooth
compactly supported functions with their ordinary momenta. -/
def wholeSpaceClosedForm : Set WholeSpaceFormData :=
  closure {F | ∃ (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u), F = wholeSpaceCoreGraphData u hu hs}

def restrictFormGraph (k : Phase) : formGraph k →L[ℂ] (BlochFormIndex → FundamentalCellL2) :=
  ContinuousLinearMap.pi fun j => periodicCellRestriction.toContinuousLinearMap.comp
    (j.elim (formGraphValue k) (formGraphGrad k))

theorem isClosed_range_restrictFormGraph (k : Phase) : IsClosed (range (restrictFormGraph k)) := by
  have hbound (u : formGraph k) : ‖u‖ ≤ 2 * ‖restrictFormGraph k u‖ := by
    have h₀ : ‖formGraphValue k u‖ ≤ ‖restrictFormGraph k u‖ :=
      (periodicCellRestriction.norm_map _).symm.trans_le (norm_le_pi_norm (restrictFormGraph k u) none)
    have h₁ (j : Fin 3) : ‖formGraphGrad k j u‖ ≤ ‖restrictFormGraph k u‖ :=
      (periodicCellRestriction.norm_map _).symm.trans_le (norm_le_pi_norm (restrictFormGraph k u) (some j))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have h₀' := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
    have h₁' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h₁ j) 2)
    rw [formGraph_norm_sq, mul_pow]
    change ‖formGraphValue k u‖ ^ 2 + ∑ j, ‖formGraphGrad k j u‖ ^ 2 ≤ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h₁'
    nlinarith only [h₀', h₁']
  have hAnti : AntilipschitzWith (2 : NNReal) (restrictFormGraph k) :=
    (restrictFormGraph k).antilipschitz_of_bound (fun u => hbound u)
  exact hAnti.isClosed_range (restrictFormGraph k).uniformContinuous

/-- The whole-space closed form embeds into the physical weak fibre graphs
under the actual Bloch unitary, with all four chart coordinates fixed. -/
theorem wholeSpaceClosedForm_ae_fibreGraph (F : WholeSpaceFormData) (hF : F ∈ wholeSpaceClosedForm) :
    ∀ᵐ q : Cell ∂volume, ∃ u : formGraph (blochPhaseLift q),
      (fun j => wholeSpaceBlochEquiv (F j) q) = restrictFormGraph (blochPhaseLift q) u := by
  let S (q : Cell) := range (restrictFormGraph (blochPhaseLift q))
  have hclosed : IsClosed {G : BlochFormData | ∀ᵐ q ∂volume, (fun j => G j q) ∈ S q} :=
    isClosed_ae_mem_closed_fibre_family S (fun q => isClosed_range_restrictFormGraph (blochPhaseLift q))
  let T (G : WholeSpaceFormData) : BlochFormData := fun j => wholeSpaceBlochEquiv (G j)
  have hc : Continuous T := continuous_pi fun j => wholeSpaceBlochEquiv.continuous.comp (continuous_apply j)
  have hclose := hclosed.preimage hc
  have hcore : {G | ∃ (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u),
      G = wholeSpaceCoreGraphData u hu hs} ⊆ T ⁻¹' {G | ∀ᵐ q ∂volume, (fun j => G j q) ∈ S q} := by
    rintro _ ⟨u, hu, hs, rfl⟩
    have h := wholeSpaceBlochCore_graph u hu hs
    filter_upwards [h] with q hq
    obtain ⟨v, hval, hgrad⟩ := hq
    refine ⟨v, funext ?_⟩
    rintro (_ | j)
    · exact hval.symm
    · exact (hgrad j).symm
  have h := hclose.closure_subset_iff.mpr hcore hF
  filter_upwards [h] with q hq
  obtain ⟨u, hu⟩ := hq
  exact ⟨u, hu.symm⟩

theorem wholeSpaceCoreGraphData_ae (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (j : BlochFormIndex) : (wholeSpaceCoreGraphData u hu hs j : Phase → ℂ) =ᵐ[volume]
      j.elim u (fun i => wholeSpaceMomentumValue i u) := by
  cases j with
  | none => exact (hu.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp
  | some j => exact (wholeSpaceMomentumValue_memLp hu hs j).coeFn_toLp

/-- The complex-linear graph of smooth compactly supported Euclidean tests. -/
def wholeSpaceCoreGraphSubmodule : Submodule ℂ WholeSpaceFormData where
  carrier := {F | ∃ (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u), F = wholeSpaceCoreGraphData u hu hs}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, funext (fun j => ?_)⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Phase),
      wholeSpaceCoreGraphData_ae (0 : Phase → ℂ) contDiff_const HasCompactSupport.zero j] with x h0 hx
    change (0 : WholeSpaceL2) x = _
    rw [h0, hx]
    cases j <;> simp [wholeSpaceMomentumValue, Pi.zero_def]
  add_mem' := by
    rintro _ _ ⟨u, hu, hs, rfl⟩ ⟨v, hv, ht, rfl⟩
    refine ⟨u + v, hu.add hv, hs.add ht, funext (fun j => ?_)⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (wholeSpaceCoreGraphData u hu hs j) (wholeSpaceCoreGraphData v hv ht j),
      wholeSpaceCoreGraphData_ae u hu hs j, wholeSpaceCoreGraphData_ae v hv ht j,
      wholeSpaceCoreGraphData_ae (u+v) (hu.add hv) (hs.add ht) j] with x hsum hux hvx hnew
    change (wholeSpaceCoreGraphData u hu hs j + wholeSpaceCoreGraphData v hv ht j) x = _
    rw [hsum, Pi.add_apply, hux, hvx, hnew]
    cases j with
    | none => rfl
    | some i =>
      simp only [Option.elim_some, wholeSpaceMomentumValue]
      rw [fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
      simp only [add_apply, mul_add]
  smul_mem' := by
    rintro c _ ⟨u, hu, hs, rfl⟩
    refine ⟨c • u, hu.const_smul c, hs.smul_left, funext (fun j => ?_)⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (wholeSpaceCoreGraphData u hu hs j),
      wholeSpaceCoreGraphData_ae u hu hs j,
      wholeSpaceCoreGraphData_ae (c • u) (hu.const_smul c) hs.smul_left j] with x hmul hx hnew
    change (c • wholeSpaceCoreGraphData u hu hs j) x = _
    rw [hmul, Pi.smul_apply, hx, hnew]
    cases j with
    | none => rfl
    | some i =>
      simp only [Option.elim_some, wholeSpaceMomentumValue]
      rw [fderiv_const_smul (hu.differentiable (by simp) x) c]
      simp only [smul_apply, smul_eq_mul]
      ring

/-- The (H^1\) graph obtained by closure of the Euclidean test graph. -/
def wholeSpaceFormSubmodule : Submodule ℂ WholeSpaceFormData :=
  wholeSpaceCoreGraphSubmodule.topologicalClosure

theorem wholeSpaceFormSubmodule_carrier : (wholeSpaceFormSubmodule : Set WholeSpaceFormData) = wholeSpaceClosedForm := rfl

end PeriodicAcoustic
