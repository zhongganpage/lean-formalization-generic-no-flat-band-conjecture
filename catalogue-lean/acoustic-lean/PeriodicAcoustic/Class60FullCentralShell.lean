import PeriodicAcoustic.Class60CentralSupport
import PeriodicAcoustic.Class60AxialMaskMass

/-! The physical signed form on the central cutoff inherits the line-test
gap with a uniform window-width loss. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

def centralSignedWindowLoss (A : TrigTensor) (a θ N δ : ℝ) : ℝ :=
  let B := (stationaryShifts A).card * stationaryCentralRowCap A a θ (2 * N)
  let K := stationaryCentralRowCap A a θ (2 * N) / θ
  δ * B ^ 2 + (stationaryShifts A).card * K * (1 + B ^ 2)

private theorem signedCenter_eq_boundedHop (A : TrigTensor) (a θ R : ℝ) (v : Index → ℂ)
    (hv : ∀ n, ¬ |(n 0 : ℝ)| ≤ R → v n = 0) :
    stationarySignedFourierForm A a θ v =
      finiteHopFourierForm (stationaryShifts A)
        (fun n g => if |(n 0 : ℝ)| ≤ R ∧ |((n - g) 0 : ℝ)| ≤ R then
          stationarySignedFourierEntry A a θ n (n - g) else 0) v v := by
  apply Finset.sum_congr rfl
  intro g _
  apply tsum_congr
  intro n
  by_cases h : |(n 0 : ℝ)| ≤ R ∧ |((n - g) 0 : ℝ)| ≤ R
  · simp only [ite_eq_left h]
  · rcases not_and_or.mp h with hn | hm
    · simp only [hv n hn, map_zero, zero_mul]
    · simp only [hv (n - g) hm, mul_zero]

private theorem finiteHop_split_two (S : Finset Index) (D : Index → Index → ℂ)
    (y s v : Index → ℂ) (hadd : ∀ n, y n = s n + v n)
    (hy : Summable fun n : Index => ‖y n‖ ^ 2)
    (hs : Summable fun n : Index => ‖s n‖ ^ 2)
    (hv : Summable fun n : Index => ‖v n‖ ^ 2) {K : ℝ} (hD : ∀ g ∈ S, ∀ n, ‖D n g‖ ≤ K) :
    finiteHopFourierForm S D y y = finiteHopFourierForm S D s s +
      finiteHopFourierForm S D v y + finiteHopFourierForm S D s v := by
  unfold finiteHopFourierForm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  have hss := (finiteHopFourierTerm_summable_norm D s s hs hs g (hD g hg)).of_norm
  have hvy := (finiteHopFourierTerm_summable_norm D v y hv hy g (hD g hg)).of_norm
  have hsv := (finiteHopFourierTerm_summable_norm D s v hs hv g (hD g hg)).of_norm
  rw [← hss.tsum_add hvy, ← (hss.add hvy).tsum_add hsv]
  apply tsum_congr
  intro n
  have h : conj (y n) * D n g * y (n - g) =
      conj (s n) * D n g * s (n - g) + conj (v n) * D n g * y (n - g) +
        conj (s n) * D n g * v (n - g) := by
    rw [hadd n, hadd (n - g), map_add]
    ring
  rw [h, Complex.add_re, Complex.add_re]

set_option maxHeartbeats 900000 in
/-- Central physical signed coercivity with an explicit `O(1/L)` error
on every weak-kernel vector. -/
theorem stationarySignedFourierForm_central_lower (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ N : ℝ) (hθ : 0 < θ) (hN : 0 < N) (β : Fin 2 → ℝ) {e L δ : ℝ}
    (hL : 1 ≤ L) (hδ : 0 ≤ δ)
    (he : anisotropicShellCutoff C (stationaryTransverseShifts A) L ≤ e)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ F u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm A a θ F u)
    (u : formGraph 0) (hu : complexFormPencil (stationaryTensor A C hC).field
      (stationaryTensor A C hC).boundedField (Class56.physicalScale * e)
        (normalizedStationaryPhase a θ β) u = 0) :
    let y := axialFourierMask (axialCutoffLow N) (mFourierCoeff (formGraphValue 0 u))
    δ * fourierSquareMass y - (centralSignedWindowLoss A a θ N δ / L) *
      ‖formGraphValue 0 u‖ ^ 2 ≤ stationarySignedFourierForm A a θ y := by
  classical
  let f := mFourierCoeff (formGraphValue 0 u)
  let y := axialFourierMask (axialCutoffLow N) f
  let χ (n : Index) := anisotropicShell C β e L (Fin.tail n)
  let s (n : Index) := if χ n then y n else 0
  let v (n : Index) := if χ n then 0 else y n
  let R := 2 * N
  let S := stationaryShifts A
  let B := (S.card : ℝ) * stationaryCentralRowCap A a θ R
  let K := stationaryCentralRowCap A a θ R / θ
  let m := ‖formGraphValue 0 u‖ ^ 2
  let D (n g : Index) := if |(n 0 : ℝ)| ≤ R ∧ |((n - g) 0 : ℝ)| ≤ R then
    stationarySignedFourierEntry A a θ n (n - g) else 0
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hK : 0 ≤ K := div_nonneg (stationaryCentralRowCap_nonneg A a θ hR) hθ.le
  have hD (g : Index) (hg : g ∈ S) (n : Index) : ‖D n g‖ ≤ K := by
    unfold D
    split
    · rename_i hn
      exact stationarySignedFourierEntry_norm_le_center A a θ R hθ n g hg hn.1 hn.2
    · simpa only [norm_zero] using hK
  have hadd (n : Index) : y n = s n + v n := by
    by_cases hn : χ n <;> simp [s, v, hn]
  have hf : Summable fun n : Index => ‖f n‖ ^ 2 := (hasSum_sq_mFourierCoeff _).summable
  have hy : Summable fun n : Index => ‖y n‖ ^ 2 :=
    axialFourierMask_summable_sq (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) hf
  have hsn (n : Index) : ‖s n‖ ^ 2 ≤ ‖y n‖ ^ 2 := by
    by_cases hn : χ n <;> simp [s, hn]
  have hvn (n : Index) : ‖v n‖ ^ 2 ≤ ‖y n‖ ^ 2 := by
    by_cases hn : χ n <;> simp [v, hn]
  have hs : Summable fun n : Index => ‖s n‖ ^ 2 := hy.of_nonneg_of_le (fun _ => sq_nonneg _) hsn
  have hv : Summable fun n : Index => ‖v n‖ ^ 2 := hy.of_nonneg_of_le (fun _ => sq_nonneg _) hvn
  have hmy : fourierSquareMass y ≤ m := by
    change fourierSquareMass y ≤ ‖formGraphValue 0 u‖ ^ 2
    rw [← fourierSquareMass_coeff (formGraphValue 0 u)]
    exact axialFourierMask_mass_le (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) hf
  have hms : fourierSquareMass s ≤ m := (hs.tsum_le_tsum hsn hy).trans hmy
  have hpart : fourierSquareMass y = fourierSquareMass s + fourierSquareMass v := by
    unfold fourierSquareMass
    rw [← hs.tsum_add hv]
    apply tsum_congr
    intro n
    by_cases hn : χ n <;> simp [s, v, hn]
  have hOutside (n : Index) (hn : ¬ |(n 0 : ℝ)| ≤ R) : y n = 0 :=
    axialFourierMask_low_eq_zero_of_outer hN f n (lt_of_not_ge hn).le
  have hOff : fourierSquareMass v ≤ (B / L) ^ 2 * m := by
    let b (n : Index) := if |(n 0 : ℝ)| ≤ R ∧ ¬ χ n then ‖f n‖ ^ 2 else 0
    have hb : Summable b := hf.of_nonneg_of_le (fun n => by unfold b; split <;> positivity)
      (fun n => by unfold b; split <;> simp)
    have hbnd (n : Index) : ‖v n‖ ^ 2 ≤ b n := by
      by_cases hn : χ n
      · simp [v, hn, b]
      by_cases hr : |(n 0 : ℝ)| ≤ R
      · simp only [v, b, hn, hr, not_false_eq_true, and_self, ite_true, ite_false]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (axialFourierMask_norm_le (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) f n) 2
      · simp [v, b, hn, hr, hOutside n hr]
    have hActual := stationaryTensor_central_offShell_mass_le A C hC a θ e β hR hLpos u hu
    change (∑' n : Index, if |(n 0 : ℝ)| ≤ R ∧
      L < |stationaryTransverseEnergy C β (Fin.tail n) - e| then ‖f n‖ ^ 2 else 0) ≤ _ at hActual
    have hB : (∑' n, b n) ≤ (B / L) ^ 2 * m := by
      simpa only [b, χ, anisotropicShell, not_le] using hActual
    exact (hv.tsum_le_tsum hbnd hb).trans hB
  obtain ⟨F, hF⟩ := exists_centralShellModes C hC hpos β e L R
  have hsf : ∀ n ∉ F, s n = 0 := by
    intro n hn
    by_cases hχ : χ n
    · have hr : ¬ |(n 0 : ℝ)| ≤ R := fun h => hn ((hF n).2 ⟨h, hχ⟩)
      simp only [s, ite_eq_left hχ, hOutside n hr]
    · simp only [s, ite_eq_right hχ]
  have hShell : δ * fourierSquareMass s ≤ stationarySignedFourierForm A a θ s := by
    rw [stationarySignedFourierForm_eq_finite_of_support A a θ F s hsf]
    unfold fourierSquareMass
    rw [tsum_eq_sum (s := F) (fun n hn => by simp [hsf n hn])]
    exact stationarySignedFiniteForm_shell_lower A C hC hpos a θ β he hline hzero F
      (fun n hn => ((hF n).1 hn).2) s
  have hSplit : stationarySignedFourierForm A a θ y = stationarySignedFourierForm A a θ s +
      finiteHopFourierForm S D v y + finiteHopFourierForm S D s v := by
    rw [signedCenter_eq_boundedHop A a θ R y hOutside,
      signedCenter_eq_boundedHop A a θ R s (fun n hn => by simp [s, hOutside n hn])]
    exact finiteHop_split_two S D y s v hadd hy hs hv hD
  have hScaled : L * fourierSquareMass v ≤ (B ^ 2 / L) * m := by
    calc
      _ ≤ L * ((B / L) ^ 2 * m) := mul_le_mul_of_nonneg_left hOff hLpos.le
      _ = _ := by field_simp
  have hinv : 0 ≤ 1 / L := div_nonneg zero_le_one hLpos.le
  have hhalf : 0 ≤ K / 2 := div_nonneg hK (by norm_num)
  have hcard : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hCross₁ : |finiteHopFourierForm S D v y| ≤
      (S.card : ℝ) * (K / 2) * ((1 + B ^ 2) / L) * m := by
    have h := finiteHopFourierForm_abs_le S D v y hv hy hK hLpos hD
    refine h.trans ?_
    calc
      _ ≤ (S.card : ℝ) * ((K / 2) * ((B ^ 2 / L) * m + (1 / L) * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add hScaled (mul_le_mul_of_nonneg_left hmy hinv)) hhalf) hcard
      _ = _ := by ring
  have hCross₂ : |finiteHopFourierForm S D s v| ≤
      (S.card : ℝ) * (K / 2) * ((1 + B ^ 2) / L) * m := by
    have h := finiteHopFourierForm_abs_le S D s v hs hv hK (one_div_pos.mpr hLpos) hD
    rw [one_div_one_div] at h
    refine h.trans ?_
    calc
      _ ≤ (S.card : ℝ) * ((K / 2) * ((1 / L) * m + (B ^ 2 / L) * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hms hinv) hScaled) hhalf) hcard
      _ = _ := by ring
  have hδOff : δ * fourierSquareMass v ≤ δ * ((B ^ 2 / L) * m) := by
    apply mul_le_mul_of_nonneg_left _ hδ
    exact (show fourierSquareMass v ≤ L * fourierSquareMass v from by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL
        (show 0 ≤ fourierSquareMass v from tsum_nonneg fun _ => sq_nonneg _)).trans hScaled
  have h₁ := (neg_le_abs (finiteHopFourierForm S D v y)).trans hCross₁
  have h₂ := (neg_le_abs (finiteHopFourierForm S D s v)).trans hCross₂
  have hLoss : (centralSignedWindowLoss A a θ N δ / L) * m =
      δ * ((B ^ 2 / L) * m) + (S.card : ℝ) * K * ((1 + B ^ 2) / L) * m := by
    dsimp only [centralSignedWindowLoss, B, K, S, R]
    ring
  change δ * fourierSquareMass y - (centralSignedWindowLoss A a θ N δ / L) * m ≤
    stationarySignedFourierForm A a θ y
  rw [hLoss, hSplit, hpart]
  linarith only [hShell, h₁, h₂, hδOff]

end PeriodicAcoustic.Class60
