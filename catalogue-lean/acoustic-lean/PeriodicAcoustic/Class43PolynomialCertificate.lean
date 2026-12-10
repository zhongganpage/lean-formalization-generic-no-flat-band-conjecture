import PeriodicAcoustic.Class43UniformNeumannPanel
import PeriodicAcoustic.Class43PolynomialPanel
import PeriodicAcoustic.Class43NeumannGraphIdentification

/-! The common-order Class 43 certificate in the actual coefficient variables. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace
attribute [local instance] graphNormedSpace lowNormedSpace exteriorNormedSpace

/-- The common Neumann panel admits exact polynomial entries in every
affine finite-Fourier family with fixed support, including varying means. -/
theorem exists_affinePolynomials_of_uniformNeumannPanel {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) → TrigTensor) (C : TrigTensor) (B : ι → TrigTensor)
    (hfield : ∀ v, (A v).field = coefficientField C.field (fun i => (B i).field) v)
    (hfreq : ∀ v, (A v).frequencies = (A 0).frequencies) {K : Set ((ι → ℝ) × ℝ)}
    (P : UniformNeumannDeterminantPanel (fun v => (A v).field) (fun v => (A v).boundedField) K) :
    ∃ polynomial : P.phases → MvPolynomial (Option ι) ℂ,
      ∀ (q : P.phases) (v : ι → ℝ) (E : ℝ),
        MvPolynomial.eval (materialEnergyPoint v E) (polynomial q) =
          (approximateGraphSchur (modeCube P.cutoff)
            (formPencil (A v).field (A v).boundedField E (normalizedRationalRealPhase q))
            P.upper P.order).det := by
  let S := modeCube P.cutoff
  let η : ℂ := ((P.upper⁻¹ : ℝ) : ℂ)
  have hpoly (q : P.phases) :=
    affineTensor_exists_neumannDetPolynomial A C B hfield hfreq (normalizedRationalRealPhase q) S η P.order
  choose poly hpoly using hpoly
  refine ⟨poly, ?_⟩
  intro q v E
  obtain ⟨heval, happly⟩ := hpoly q v E
  refine heval.trans (congrArg ContinuousLinearMap.det ?_)
  apply ContinuousLinearMap.ext
  intro u
  rw [happly]
  symm
  exact graphSchurWithInverse_finiteNeumann_eq_neumannSchurApply (A v)
    E (normalizedRationalRealPhase q) S P.upper P.order u

/-- One common-order polynomial test on a compact family, including
families with variable mean matrices. -/
theorem noFlatOn_compactAffinePair_iff_uniformPolynomialPanel {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) → TrigTensor) (C : TrigTensor) (B : ι → TrigTensor)
    (hfield : ∀ v, (A v).field = coefficientField C.field (fun i => (B i).field) v)
    (hfreq : ∀ v, (A v).frequencies = (A 0).frequencies) {K : Set ((ι → ℝ) × ℝ)}
    (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    (hell : ∀ p ∈ K, RealElliptic (A p.1).field a) :
    (∀ p ∈ K, ¬ Flat (A p.1).field p.2) ↔
      ∃ P : UniformNeumannDeterminantPanel (fun v => (A v).field) (fun v => (A v).boundedField) K,
      ∃ polynomial : P.phases → MvPolynomial (Option ι) ℂ,
        ∀ (q : P.phases) (v : ι → ℝ) (E : ℝ),
          MvPolynomial.eval (materialEnergyPoint v E) (polynomial q) =
            (approximateGraphSchur (modeCube P.cutoff)
              (formPencil (A v).field (A v).boundedField E (normalizedRationalRealPhase q))
              P.upper P.order).det := by
  have hc (i j : Fin 3) : Continuous (fun v => fieldEntryCLM (A v).field (A v).boundedField i j) := by
    convert continuous_coefficientField_entry C.field (fun i => (B i).field)
      C.boundedField (fun i => (B i).boundedField) i j using 1
    funext v
    simp only [hfield]
  have hN := noFlatOn_compactPair_iff_uniformNeumannDeterminantPanel (fun v => (A v).field)
    (fun v => (A v).boundedField) hc hK (fun p _ => (A p.1).field_symmetric) ha hell
  constructor
  · intro h
    obtain ⟨P⟩ := hN.mp h
    obtain ⟨poly, hp⟩ := exists_affinePolynomials_of_uniformNeumannPanel A C B hfield hfreq P
    exact ⟨P, poly, hp⟩
  · rintro ⟨P, _, _⟩
    exact hN.mpr ⟨P⟩

end PeriodicAcoustic.Class43

namespace PeriodicAcoustic.FourierArrayFamily

open Class43

attribute [local instance] circleHaarMeasureSpace
attribute [local instance] graphNormedSpace lowNormedSpace exteriorNormedSpace

set_option backward.isDefEq.respectTransparency false

/-- One determinant polynomial per retained phase, with the same cutoff,
exterior scaling, and Neumann order throughout the compact panel. -/
structure UniformPolynomialPanel {ι : Type*} [Fintype ι] (F : FourierArrayFamily ι)
    (K : Set ((ι → ℝ) × ℝ)) where
  neumann : UniformNeumannDeterminantPanel (fun v => (F.tensor v).field)
    (fun v => (F.tensor v).boundedField) K
  determinant : neumann.phases → MvPolynomial (Option ι) ℂ
  eval_determinant : ∀ (q : neumann.phases) (v : ι → ℝ) (E : ℝ),
    MvPolynomial.eval (materialEnergyPoint v E) (determinant q) =
      (approximateGraphSchur (modeCube neumann.cutoff)
        (formPencil (F.tensor v).field (F.tensor v).boundedField E (normalizedRationalRealPhase q))
        neumann.upper neumann.order).det

/-- The polynomial values themselves supply the strict certified margin. -/
theorem UniformPolynomialPanel.polynomialMargin {ι : Type*} [Fintype ι]
    {F : FourierArrayFamily ι} {K : Set ((ι → ℝ) × ℝ)} (P : UniformPolynomialPanel F K) :
    ∀ p ∈ K, ∃ q : P.neumann.phases,
      schurDeterminantError (modeCube P.neumann.cutoff) P.neumann.lower P.neumann.upper
        P.neumann.pencilNorm P.neumann.effectiveNorm P.neumann.order <
      ‖MvPolynomial.eval (materialEnergyPoint p.1 p.2) (P.determinant q)‖ := by
  intro p hp
  obtain ⟨q, hq, hgap⟩ := P.neumann.determinantMargin p hp
  refine ⟨⟨q, hq⟩, ?_⟩
  rw [P.eval_determinant]
  exact hgap

/-- The exact finite path evaluation represents the actual approximating
Schur operator, so it gives its determinant at every real parameter pair. -/
theorem uniformPolynomialPanel_of_neumann {ι : Type*} [Fintype ι]
    (F : FourierArrayFamily ι) {K : Set ((ι → ℝ) × ℝ)}
    (P : UniformNeumannDeterminantPanel (fun v => (F.tensor v).field)
      (fun v => (F.tensor v).boundedField) K) : Nonempty (UniformPolynomialPanel F K) := by
  let C := constantTensor F.background F.backgroundSymmetric
  have hC : C.field = fun _ => F.background := by
    funext x i j
    exact constantTensor_field _ _ _ _ _
  have hfield (v : ι → ℝ) : (F.tensor v).field = coefficientField C.field (fun i => (F.basisTensor i).field) v := by
    rw [F.tensor_field, hC]
  obtain ⟨poly, hpoly⟩ := exists_affinePolynomials_of_uniformNeumannPanel F.tensor C F.basisTensor
    hfield (fun _ => rfl) P
  exact ⟨⟨P, poly, hpoly⟩⟩

/-- The compact no-flat-band condition is equivalent to a common-order
polynomial panel with certified strict determinant margins. -/
theorem compactPair_iff_uniformPolynomialPanel {ι : Type*} [Fintype ι]
    (F : FourierArrayFamily ι) {K : Set ((ι → ℝ) × ℝ)} (hK : IsCompact K)
    {a : ℝ} (ha : 0 < a) (hell : ∀ p ∈ K, RealElliptic (F.tensor p.1).field a) :
    (∀ p ∈ K, ¬ Flat (F.tensor p.1).field p.2) ↔ Nonempty (UniformPolynomialPanel F K) := by
  let A (v : ι → ℝ) := (F.tensor v).field
  let hA (v : ι → ℝ) : BoundedField (A v) := (F.tensor v).boundedField
  have hsym (p : (ι → ℝ) × ℝ) (_ : p ∈ K) := (F.tensor p.1).field_symmetric
  have hN := noFlatOn_compactPair_iff_uniformNeumannDeterminantPanel A hA
    (F.tensor_entry_continuous) hK hsym ha hell
  constructor
  · intro h
    obtain ⟨P⟩ := hN.mp h
    exact uniformPolynomialPanel_of_neumann F P
  · rintro ⟨P⟩
    exact hN.mpr ⟨P.neumann⟩

/-- A panel on the closed bounded window gives an all-energy result when
the same family has a common high-energy exclusion. -/
theorem noFlat_of_uniformPolynomialPanel_and_highEnergy {ι : Type*} [Fintype ι]
    (F : FourierArrayFamily ι) {M : Set (ι → ℝ)} {a Emax : ℝ} (ha : 0 < a)
    (hell : ∀ v ∈ M, RealElliptic (F.tensor v).field a)
    (P : UniformPolynomialPanel F (M ×ˢ Icc 0 Emax))
    (htail : ∀ v ∈ M, ∀ E > Emax, ¬ Flat (F.tensor v).field E) :
    ∀ v ∈ M, ∀ E : ℝ, ¬ Flat (F.tensor v).field E := by
  intro v hv E
  by_cases hneg : E < 0
  · intro hflat
    exact hneg.not_ge (present_nonneg ha.le (F.tensor v).boundedField (hell v hv) (hflat 0))
  by_cases hhigh : Emax < E
  · exact htail v hv E hhigh
  have hsym (p : (ι → ℝ) × ℝ) (_ : p ∈ M ×ˢ Icc 0 Emax) := (F.tensor p.1).field_symmetric
  obtain ⟨q, _, homit⟩ := P.neumann.omits hsym (v, E) ⟨hv, le_of_not_gt hneg, le_of_not_gt hhigh⟩
  exact fun hflat => homit (hflat (normalizedRationalRealPhase q))

end PeriodicAcoustic.FourierArrayFamily
