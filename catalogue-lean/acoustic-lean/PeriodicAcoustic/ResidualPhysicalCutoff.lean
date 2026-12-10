import PeriodicAcoustic.PhysicalFibreSpectrumScaling
import PeriodicAcoustic.ResidualLogarithmicCutoff
import PeriodicAcoustic.ResidualNearbyEnergy
import PeriodicAcoustic.ResidualTruncationPhysicalRows

/-! The full operator norm of a finite-section residual at a gapped
physical fibre is small at a cutoff logarithmic in the inverse gap. -/

noncomputable section

open MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The least observation radius for a mass reserve of at least one half
exists at every nonnegative energy cap. -/
theorem exists_least_halfMassRadius {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ K : ℕ, B ≤ a * ((K : ℝ) + 1/2)^2 / 2 ∧
      ∀ k : ℕ, B ≤ a * ((k : ℝ) + 1/2)^2 / 2 → K ≤ k := by
  classical
  let x := Real.sqrt (2*B/a)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx' : x^2 = 2*B/a := Real.sq_sqrt (by positivity)
  have hlarge (k : ℕ) (hk : x ≤ (k : ℝ)) : B ≤ a * ((k : ℝ) + 1/2)^2 / 2 := by
    have h₁ : x ≤ (k : ℝ) + 1/2 := hk.trans (by linarith)
    have h₂ : a * x^2 ≤ a * ((k : ℝ) + 1/2)^2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx (hx.trans h₁)).mpr h₁) ha.le
    rw [hx', mul_div_cancel₀ _ ha.ne'] at h₂
    linarith
  have hex : ∃ k : ℕ, B ≤ a * ((k : ℝ) + 1/2)^2 / 2 :=
    ⟨⌈x⌉₊, hlarge _ (Nat.le_ceil x)⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩

/-- A gap of at least `γ` from every normalized physical fibre eigenvalue
gives a finite trial on all outgoing rows. Here `K` is the smallest
observation radius with the prescribed half-mass reserve. -/
theorem TrigTensor.exists_logarithmic_finiteSectionResidual_of_gap (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ C > 0, ∀ (q : Phase), (∀ j, |q j| ≤ 1/2) → ∀ (s B γ : ℝ), 0 ≤ s → s ≤ B → 0 < γ →
      (∀ e : ℝ, Present A.field (physicalPhase q) (4*Real.pi^2*e) → γ ≤ |e-s|) →
      ∀ K : ℕ, B ≤ a*((K : ℝ)+1/2)^2/2 → (∀ k : ℕ, B ≤ a*((k : ℝ)+1/2)^2/2 → K ≤ k) →
      ∃ J : ℕ, K ≤ J ∧ (J : ℝ) ≤ C*(1+Real.sqrt B+Real.log (2+γ⁻¹)) ∧
        ∃ U : EuclideanSpace ℂ (modeCube K) →L[ℂ] EuclideanSpace ℂ (modeCube J),
          ‖A.finiteSectionResidual q s (modeCube J) (modeCube K) U‖ <
            Real.sqrt (1-B/(a*((K : ℝ)+1/2)^2)) := by
  classical
  obtain ⟨ε, hε, htail⟩ := A.exists_quantitative_residual_of_physical_weak_forcing ha hell
  obtain ⟨C, hC, hcut⟩ := A.exists_logarithmic_commutator_cutoff ha hε
    (show (0 : ℝ) < 1/2 by norm_num)
  refine ⟨C, hC, fun q hq s B γ hs hsB hγ hgap K hK hmin => ?_⟩
  have hB := hs.trans hsB
  have hM := inv_nonneg.mpr hγ.le
  obtain ⟨K₁, J, hK₁J, henergy, hJ, hsmall⟩ := hcut B γ⁻¹ hB hM
  have hKK₁ : K ≤ K₁ := hmin K₁ (by nlinarith only [henergy,hB])
  have hscale : 0 < 4*Real.pi^2 := by positivity
  obtain ⟨T, hT, hsolve⟩ := exists_fibreGapSolution A.field A.boundedField
    A.field_symmetric a ha hell (physicalPhase q) (c := 4*Real.pi^2) hscale hγ hgap
  let Y := modeCube K
  let F := modeCube J
  let Z := A.residualRows Y F
  let Φ := (mFourierBasis (d := Fin 3)).repr
  let S : EuclideanSpace ℂ Y →L[ℂ] CellL2 :=
    Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (fourierObservationInclusion Y)
  let U : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F :=
    (fourierObservationInclusion F).adjoint.comp
      (Φ.toContinuousLinearEquiv.toContinuousLinearMap.comp (T.comp S))
  let L : ℝ := (A.modeCubeCommutatorBound J *
    Real.exp (-ε*((J : ℝ)-A.fourierHopRadiusBound-K₁)))^2 * (2*(1+γ⁻¹))^2
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbound : ‖A.finiteSectionResidual q s F Y U‖ ≤ Real.sqrt L := by
    apply opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro x hx
    let f := S x
    have hf : ‖f‖ = 1 := by
      change ‖Φ.symm (fourierObservationInclusion Y x)‖ = 1
      rw [LinearIsometryEquiv.norm_map, fourierObservationInclusion_norm, hx]
    have hfCoeff (n : Index) :
        mFourierCoeff f n = if hn : n ∈ Y then x ⟨n,hn⟩ else 0 := by
      rw [← mFourierBasis_repr]
      change Φ (Φ.symm (fourierObservationInclusion Y x)) n = _
      rw [Φ.apply_symm_apply, fourierObservationInclusion_apply]
    obtain ⟨u, hu, hweak⟩ := hsolve f
    have hUM : ‖u.val‖ ≤ γ⁻¹ := by
      rw [hu]
      simpa only [hf, mul_one] using T.le_of_opNorm_le hT f
    have hU (n : F) : U x n = mFourierCoeff u.val n.1 := by
      change (fourierObservationInclusion F).adjoint (Φ (T f)) n = _
      rw [fourierObservationInclusion_adjoint_apply, ← hu, mFourierBasis_repr]
    have hsq := htail q hq K K₁ J Z s B γ⁻¹ u f hKK₁ hK₁J hB hsB hM hUM hf.le henergy
      (fun n hn => by rw [hfCoeff, dite_eq_right hn]) hweak
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg L)).mp
    rw [← Finset.sum_coe_sort Z] at hsq
    rw [Real.sq_sqrt hL, EuclideanSpace.norm_sq_eq]
    refine le_trans (le_of_eq ?_) hsq
    apply Finset.sum_congr rfl
    intro m _
    rw [A.finiteSectionResidual_entrywise, hfCoeff]
    simp only [hU, TrigTensor.shiftedEntry]
    rw [← Finset.sum_coe_sort F (fun n =>
      (A.normalizedEntry q m.1 n - (if m.1 = n then (s : ℂ) else 0)) * mFourierCoeff u.val n)]
  refine ⟨J, hKK₁.trans hK₁J, hJ, U, hbound.trans_lt ?_⟩
  have hhalf : (1/2 : ℝ) ≤ 1-B/(a*((K : ℝ)+1/2)^2) := by
    have hpos : 0 < a*((K : ℝ)+1/2)^2 := by positivity
    have hdiv := (div_le_iff₀ hpos).mpr (by nlinarith only [hK] :
      B ≤ (1/2 : ℝ)*(a*((K : ℝ)+1/2)^2))
    linarith
  have hlt : L < 1-B/(a*((K : ℝ)+1/2)^2) :=
    hsmall.trans (lt_of_lt_of_le (by norm_num : (1/2 : ℝ)^2 < 1/2) hhalf)
  exact Real.sqrt_lt_sqrt hL hlt

/-- The logarithmic cutoff at an omitted energy, stated using the actual
distance to the normalized real spectrum of the physical fibre. -/
theorem TrigTensor.exists_logarithmic_finiteSectionResidual_of_omitted (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ C > 0, ∀ (q : Phase), (∀ j, |q j| ≤ 1/2) → ∀ (s B : ℝ), 0 ≤ s → s ≤ B →
      ¬ Present A.field (physicalPhase q) (4*Real.pi^2*s) →
      let γ := Metric.infDist s (realOperatorSpectrum (((4*Real.pi^2 : ℝ) : ℂ)⁻¹ •
        realFibreOperator A.field A.boundedField a ha hell (physicalPhase q)))
      ∀ K : ℕ, B ≤ a*((K : ℝ)+1/2)^2/2 → (∀ k : ℕ, B ≤ a*((k : ℝ)+1/2)^2/2 → K ≤ k) →
      ∃ J : ℕ, K ≤ J ∧ (J : ℝ) ≤ C*(1+Real.sqrt B+Real.log (2+γ⁻¹)) ∧
        ∃ U : EuclideanSpace ℂ (modeCube K) →L[ℂ] EuclideanSpace ℂ (modeCube J),
          ‖A.finiteSectionResidual q s (modeCube J) (modeCube K) U‖ <
            Real.sqrt (1-B/(a*((K : ℝ)+1/2)^2)) := by
  obtain ⟨C,hC,hcut⟩ := A.exists_logarithmic_finiteSectionResidual_of_gap ha hell
  refine ⟨C,hC,fun q hq s B hs hsB hmiss => ?_⟩
  let L := realFibreOperator A.field A.boundedField a ha hell (physicalPhase q)
  let S := normalizedRealOperatorSpectrum L (4*Real.pi^2)
  let γ := Metric.infDist s S
  have hscale : 0 < 4*Real.pi^2 := by positivity
  have hγ : 0 < γ :=
    (normalizedRealFibreSpectrum_infDist_pos_iff_not_present A.field A.boundedField
      A.field_symmetric a ha hell (physicalPhase q) hscale s).mpr hmiss
  have hgap (e : ℝ) (he : Present A.field (physicalPhase q) (4*Real.pi^2*e)) : γ ≤ |e-s| := by
    have hspec : e ∈ S := by
      change 4*Real.pi^2*e ∈ realOperatorSpectrum L
      rw [realFibreOperator_realSpectrum_eq_present A.field A.boundedField
        A.field_symmetric a ha hell (physicalPhase q)]
      exact he
    simpa only [Real.dist_eq, abs_sub_comm s e] using Metric.infDist_le_dist_of_mem hspec (x := s)
  simpa only [γ, S, L, normalizedRealOperatorSpectrum_eq_realOperatorSpectrum_inverse_smul
    _ hscale.ne'] using hcut q hq s B γ hs hsB hγ hgap

end PeriodicAcoustic
