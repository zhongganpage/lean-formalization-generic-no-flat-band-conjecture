import PeriodicAcoustic.EffectiveCoefficientBoxChecker
import PeriodicAcoustic.UniformApproximationUniformBoxes

/-! Sound and locally complete finite spectral certificates in a real
coordinate space. A presentation supplies a uniform error on each closed
box and arbitrarily small such boxes at each admissible point. -/

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.EffectiveCoefficients

open UniformAffineChecker

variable {n : ℕ}

/-- The code's real phase omits the energy on the whole closed coefficient
and energy box of a passing certificate. -/
theorem coefficientBoxPass_omits_on_closedBox (ex : CoordinateBoxExecutableName n)
    (P : (Fin n → ℝ) → Field)
    (hcont : ∀ v i j, Continuous (fun x => P v x i j))
    (hsym : ∀ v x i j, P v x i j = P v x j i)
    (herr : ∀ (l u q : Fin n → ℚ) (v : Fin n → ℝ), (∀ j, (l j : ℝ) ≤ v j ∧ v j ≤ (u j : ℝ)) →
      EntrywiseUniformError (P v) (ex.reference q).toTrig.field (ex.radius l u q : ℝ))
    (i : ℕ) (hi : coefficientBoxPass ex i = true) (v : Fin n → ℝ)
    (hv : ∀ j, (coefficientBoxLower i j : ℝ) ≤ v j ∧ v j ≤ (coefficientBoxUpper i j : ℝ))
    (e : ℝ) (he : e ∈ Icc ((coefficientBoxEnergy i).1 : ℝ) ((coefficientBoxEnergy i).2 : ℝ)) :
    ¬ Present (P v) (normalizedRationalRealPhase (coefficientBoxSpec i).phase) (fourierEnergyUnit * e) := by
  obtain ⟨S,F,X,c,hcheck⟩ := coefficientBoxPass_exists_typed ex hi
  let l := coefficientBoxLower (n := n) i
  let u := coefficientBoxUpper (n := n) i
  let q := coefficientBoxCenter (n := n) i
  let b := coefficientBoxSpec i
  exact decodedAffineRectangleCheck_sound_of_uniformError (P v) (ex.reference q) b
    (ex.radius l u q) X c (hcont v) (hsym v) (herr l u q v hv) (ex.radius_nonneg l u q) hcheck e he

/-- A passing box excludes flatness throughout its open region. -/
theorem coefficientBoxPass_sound (ex : CoordinateBoxExecutableName n)
    (P : (Fin n → ℝ) → Field)
    (hcont : ∀ v i j, Continuous (fun x => P v x i j))
    (hsym : ∀ v x i j, P v x i j = P v x j i)
    (herr : ∀ (l u q : Fin n → ℚ) (v : Fin n → ℝ), (∀ j, (l j : ℝ) ≤ v j ∧ v j ≤ (u j : ℝ)) →
      EntrywiseUniformError (P v) (ex.reference q).toTrig.field (ex.radius l u q : ℝ))
    (i : ℕ) (hi : coefficientBoxPass ex i = true) (v : Fin n → ℝ)
    (hv : v ∈ openRegion (coefficientBoxRegion n i)) (e : ℝ)
    (he : e ∈ Ioo ((coefficientBoxEnergy i).1 : ℝ) ((coefficientBoxEnergy i).2 : ℝ)) :
    ¬ Flat (P v) (fourierEnergyUnit * e) := by
  have hcoords := (mem_coefficientBoxRegion_iff_of_pass ex hi v).mp hv
  have hO := coefficientBoxPass_omits_on_closedBox ex P hcont hsym herr i hi v
    (fun j => ⟨(hcoords j).1.le,(hcoords j).2.le⟩) e ⟨he.1.le,he.2.le⟩
  exact fun hflat => hO (hflat _)

/-- At every elliptic nonflat coefficient–energy point the algorithm's
enumeration contains a passing box whose interior contains the point. -/
theorem coefficientBoxPass_locallyComplete (ex : CoordinateBoxExecutableName n)
    (P : (Fin n → ℝ) → Field) (v : Fin n → ℝ) (e : ℝ)
    (hcont : ∀ i j, Continuous (fun x => P v x i j))
    (hsym : ∀ x i j, P v x i j = P v x j i)
    (herr : ∀ l u q : Fin n → ℚ, (∀ j, (l j : ℝ) ≤ v j ∧ v j ≤ (u j : ℝ)) →
      EntrywiseUniformError (P v) (ex.reference q).toTrig.field (ex.radius l u q : ℝ))
    (hsmall : ∀ η : ℝ, 0 < η → ∃ l u q : Fin n → ℚ,
      (∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ)) ∧ (ex.radius l u q : ℝ) < η)
    {γ : ℝ} (hγ : 0 < γ) (hEll : RealElliptic (P v) γ) (hO : ¬ Flat (P v) (fourierEnergyUnit * e)) :
    ∃ i, coefficientBoxPass ex i = true ∧ v ∈ openRegion (coefficientBoxRegion n i) ∧
      e ∈ Ioo ((coefficientBoxEnergy i).1 : ℝ) ((coefficientBoxEnergy i).2 : ℝ) := by
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hseq (k : ℕ) : ∃ l u q : Fin n → ℚ,
      (∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ)) ∧ (ex.radius l u q : ℝ) < a k :=
    hsmall (a k) (by unfold a; positivity)
  choose l u q hv hrad using hseq
  let δ (k : ℕ) := ex.radius (l k) (u k) (q k)
  have hδ (k : ℕ) : 0 ≤ δ k := ex.radius_nonneg _ _ _
  have hlim : Tendsto (fun k => (δ k : ℝ)) atTop (𝓝 0) := by
    have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
      (Eventually.of_forall fun k => Rat.cast_nonneg.mpr (hδ k))
      (Eventually.of_forall fun k => (hrad k).le)
  have happrox (k : ℕ) : EntrywiseUniformError (P v) (ex.reference (q k)).toTrig.field (δ k : ℝ) :=
    herr (l k) (u k) (q k) (fun j => ⟨(hv k j).1.le,(hv k j).2.le⟩)
  obtain ⟨b,k,S,F,X,c,he,hpass⟩ := exists_passing_zeroParameter_rectangle_of_uniformApproximations
    (P v) (fun k => ex.reference (q k)) δ hcont hsym hδ hlim happrox e hγ hEll hO
  refine ⟨encodeCoefficientBoxCandidate (l k) (u k) (q k) b X c,?_,?_,?_⟩
  · rwa [coefficientBoxPass_encode]
  · exact (mem_coefficientBoxRegion_iff_encode _ _ _ _ _ _ _).mpr (hv k)
  · rwa [coefficientBoxEnergy_encode]

/-- The checked finite boxes supply the effective enumeration on every
bounded energy window without an external local-certificate premise. -/
theorem hasEffectiveGoodWindows_of_coefficientBoxName (ex : CoordinateBoxExecutableName n)
    (P : (Fin n → ℝ) → Field) (D : Set (Fin n → ℝ))
    (hcont : ∀ v i j, Continuous (fun x => P v x i j))
    (hsym : ∀ v x i j, P v x i j = P v x j i)
    (herr : ∀ (l u q : Fin n → ℚ) (v : Fin n → ℝ), (∀ j, (l j : ℝ) ≤ v j ∧ v j ≤ (u j : ℝ)) →
      EntrywiseUniformError (P v) (ex.reference q).toTrig.field (ex.radius l u q : ℝ))
    (hsmall : ∀ v ∈ D, ∀ η : ℝ, 0 < η → ∃ l u q : Fin n → ℚ,
      (∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ)) ∧ (ex.radius l u q : ℝ) < η)
    (hEll : ∀ v ∈ D, ∃ γ > 0, RealElliptic (P v) γ) : HasEffectiveGoodWindows P D := by
  refine hasEffectiveGoodWindows_of_localCertificates P D (coefficientBoxRegion n) coefficientBoxEnergy
    (coefficientBoxPass ex) (primrec_coefficientBoxRegion n) primrec_encoded_coefficientBoxEnergy
    (computable_coefficientBoxPass ex) (coefficientBoxPass_sound ex P hcont hsym herr) ?_
  intro v hv e hO
  obtain ⟨γ,hγ,hfloor⟩ := hEll v hv
  exact coefficientBoxPass_locallyComplete ex P v e (hcont v) (hsym v)
    (fun l u q => herr l u q v) (hsmall v hv) hγ hfloor hO

end PeriodicAcoustic.EffectiveCoefficients
