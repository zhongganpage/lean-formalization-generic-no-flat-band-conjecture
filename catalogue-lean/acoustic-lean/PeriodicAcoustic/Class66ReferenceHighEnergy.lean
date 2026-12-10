import PeriodicAcoustic.Class66MatchedCentralShell
import PeriodicAcoustic.Class66WeightedMaskMass

/-! A uniform high-energy reference bound with an exterior absolute
momentum reserve for the nearby matched material. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class60

attribute [local instance] circleHaarMeasureSpace

private theorem exists_suitable_matchedAxialCutoff (A : TrigTensor)
    (a c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, let R := (N : ℝ)
      let B := axialFloorSubtract A (c/2)
      1 ≤ R ∧ |a| < R ∧ stationaryAxialBand A + |a| ≤ R ∧
        δ ≤ c*(R-|a|)-(stationaryShifts B).card*
          (stationaryAxialCoefficientCap B * stationaryAxialBand B^2/(4*(R-|a|))) ∧
        (stationaryShifts A).card*fullLocalizationEntryCap A a R ≤ δ/4 := by
  let B := axialFloorSubtract A (c/2)
  let W := stationaryAxialBand A
  let J := (stationaryShifts A).card*fullLocalizationEntryCap A a 1
  let K := (stationaryShifts B).card*(stationaryAxialCoefficientCap B*stationaryAxialBand B^2/4)
  have hW : 0 ≤ W := by unfold W stationaryAxialBand; positivity
  have hJ : 0 ≤ J := by unfold J fullLocalizationEntryCap stationaryAxialCoefficientCap stationaryAxialBand; positivity
  have hK : 0 ≤ K := by unfold K stationaryAxialCoefficientCap stationaryAxialBand; positivity
  have ht₁ : 0 ≤ (δ+K)/c := by positivity
  have ht₂ : 0 ≤ 4*J/δ := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (|a|+W+1+(δ+K)/c+4*J/δ)
  let R : ℝ := N
  have hR : 1 ≤ R := by linarith only [hN,abs_nonneg a,hW,ht₁,ht₂]
  have hRpos := zero_lt_one.trans_le hR
  have hFar : 1 ≤ R-|a| := by linarith only [hN,hW,ht₁,ht₂]
  have hGap := zero_lt_one.trans_le hFar
  have hBand : stationaryAxialBand A+|a| ≤ R := by
    change W+|a| ≤ R
    linarith only [hN,ht₁,ht₂]
  have hBar : K/(R-|a|) ≤ K := (div_le_iff₀ hGap).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hFar hK)
  have hf : (δ+K)/c ≤ R-|a| := by linarith only [hN,hW,ht₂]
  have hf' := (div_le_iff₀ hc).mp hf
  have hi : 4*J/δ ≤ R := by linarith only [hN,abs_nonneg a,hW,ht₁]
  have hi' := (div_le_iff₀ hδ).mp hi
  refine ⟨N,hR,sub_pos.mp hGap,hBand,?_,?_⟩
  · have hb : δ ≤ c*(R-|a|)-K/(R-|a|) := by nlinarith only [hf',hBar]
    convert hb using 1
    dsimp only [K,B,R]
    field_simp [hGap.ne']
  · have he' : (stationaryShifts A).card*fullLocalizationEntryCap A a R = J/R := by
      dsimp only [J,fullLocalizationEntryCap]
      ring
    rw [he']
    apply (div_le_iff₀ hRpos).mpr
    nlinarith only [hi']

/-- After fixing a common central residual constant, the reference
signed form keeps a uniform mass margin and a positive exterior
absolute-momentum reserve at every matched high-energy shell. -/
theorem exists_uniform_matchedReference_graph_lower
    (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ c δ : ℝ) (hθ₀ : 0 < θ₀) (hc : 0 < c) (hδ : 0 < δ)
    (hMat : ∀ x, c ≤ A.field x 0 0)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (f : Index → ℂ), δ*(∑ n ∈ F, ‖f n‖^2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ F f)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (f : Index → ℂ), δ*(∑ n ∈ F, ‖f n‖^2) ≤
        stationarySignedFiniteForm A a θ₀ F f) :
    ∃ N : ℕ, 0 < N ∧ ∀ B : ℝ, ∃ L ≥ 1, ∃ γ₀ > 0, ∃ e₀ > 0,
      ∀ γ ∈ Icc 0 γ₀, ∀ e ≥ e₀, ∀ β : Fin 2 → ℝ, ∀ u : formGraph 0,
        let θ := matchedHeight θ₀ γ e
        let f := mFourierCoeff (formGraphValue 0 u)
        let z := axialFourierMask (axialCutoffHigh N) f
        (∑' n : Index, if |n 0| ≤ (2*(N : ℕ) : ℤ) ∧
          L*(1+θ) < |stationaryTransverseEnergy C β (Fin.tail n)-e| then ‖f n‖^2 else 0) ≤
            (B/L)^2*‖formGraphValue 0 u‖^2 →
        c*weightedFourierAxialMass a z + (δ/2)*‖formGraphValue 0 u‖^2 ≤
          matchedPhysicalSignedAxialForm a θ₀ θ
            (Class43.axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0)) u := by
  obtain ⟨N,hN,hFarN,hBand,hFarGap,hIMS⟩ := exists_suitable_matchedAxialCutoff A a c δ hc hδ
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN
  refine ⟨N,by exact_mod_cast hNpos,?_⟩
  intro B
  let M := matchedCentralWindowLoss A a θ₀ N δ B
  let L := 1+4*|M|/δ
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hCenGap : M/L ≤ δ/4 := by
    have h : 4*|M|/δ ≤ L := le_add_of_nonneg_left zero_le_one
    have h' := (div_le_iff₀ hδ).mp h
    apply (div_le_iff₀ (zero_lt_one.trans_le hL)).mpr
    nlinarith only [h',le_abs_self M]
  obtain ⟨γ₀,hγ₀,e₀,he₀,hCutoff⟩ :=
    exists_uniform_matchedShellCutoff C (stationaryTransverseShifts A) θ₀ L (zero_le_one.trans hL)
  refine ⟨L,hL,γ₀,hγ₀,e₀,he₀,?_⟩
  intro γ hγ e he β u
  dsimp only
  intro hOff
  let θ := matchedHeight θ₀ γ e
  let f := mFourierCoeff (formGraphValue 0 u)
  let y := axialFourierMask (axialCutoffLow N) f
  let z := axialFourierMask (axialCutoffHigh N) f
  let m := ‖formGraphValue 0 u‖^2
  let E := stationaryFourierLocalizationError A a θ₀ N f
  have hθ : θ₀ ≤ θ := matchedHeight_ge hθ₀.le hγ.1 (he₀.le.trans he)
  have hOffR : (∑' n : Index, if |(n 0 : ℝ)| ≤ 2*N ∧
      L*(1+θ) < |stationaryTransverseEnergy C β (Fin.tail n)-e| then ‖f n‖^2 else 0) ≤
      (B/L)^2*m := by
    have hLabel (n : Index) : |(n 0 : ℝ)| ≤ 2*N ↔ |n 0| ≤ (2*(N : ℕ) : ℤ) := by
      exact_mod_cast (Iff.rfl : |n 0| ≤ (2*(N : ℕ) : ℤ) ↔ |n 0| ≤ (2*(N : ℕ) : ℤ))
    simpa only [hLabel] using hOff
  have hCen := matchedReferenceSignedFourierForm_central_lower A C hC hpos a θ₀ θ N hθ₀ hθ hNpos β
    hL hδ.le (hCutoff γ hγ e he).le hline hzero u hOffR
  have hCen' : δ*fourierSquareMass y-(δ/4)*m ≤ matchedReferenceSignedFourierForm A a θ₀ θ y := by
    have h := mul_le_mul_of_nonneg_right hCenGap (sq_nonneg ‖formGraphValue 0 u‖)
    change δ*fourierSquareMass y-(M/L)*m ≤ matchedReferenceSignedFourierForm A a θ₀ θ y at hCen
    linarith only [h,hCen]
  have hFar := matchedReferenceSignedFourierForm_far_weighted_lower A a θ₀ θ N c
    hθ₀ hθ hFarN hBand hc.le hMat u
  have hFar' : c*weightedFourierAxialMass a z + δ*fourierSquareMass z ≤
      matchedReferenceSignedFourierForm A a θ₀ θ z := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hFarGap
      (tsum_nonneg fun _ => sq_nonneg _))).trans hFar
  have hDef := (stationaryFourierLocalizationError_abs_le A a θ₀ N hθ₀ hN hBand u).trans
    (mul_le_mul_of_nonneg_right hIMS (sq_nonneg ‖formGraphValue 0 u‖))
  have hErr : -(δ/4)*m ≤ E := by
    linarith only [(neg_le_abs E).trans hDef]
  have hMass : fourierSquareMass y+fourierSquareMass z = m :=
    (axialFourierMask_cutoff_mass_partition N f (hasSum_sq_mFourierCoeff _).summable).trans
      (fourierSquareMass_coeff _)
  rw [matchedPhysicalSignedAxialForm_eq_referenceFourier A a θ₀ θ hθ₀ hθ u,
    matchedReferenceSignedFourierForm_localization A a θ₀ θ N hθ₀ hθ hNpos hBand u]
  change c*weightedFourierAxialMass a z+(δ/2)*m ≤ matchedReferenceSignedFourierForm A a θ₀ θ y +
    matchedReferenceSignedFourierForm A a θ₀ θ z + E
  linarith only [hCen', hFar', hErr, congrArg (δ * ·) hMass]

end PeriodicAcoustic.Class66
