import PeriodicAcoustic.Class66ReferenceFourierGraph
import PeriodicAcoustic.Class66MatchedShellGap
import PeriodicAcoustic.Class60FullCentralShell

/-! The bounded central signed form inherits the matched shell line
gap, with an error linear in the inverse shell-width parameter. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class66

open Class60

attribute [local instance] circleHaarMeasureSpace

def matchedCentralWindowLoss (A : TrigTensor) (a θ₀ N δ B : ℝ) : ℝ :=
  δ*B^2 + (stationaryShifts A).card * (stationaryCentralRowCap A a θ₀ (2*N)/θ₀) * (1+B^2)

private theorem matchedCenter_eq_boundedHop (A : TrigTensor) (a θ₀ θ R : ℝ) (v : Index → ℂ)
    (hv : ∀ n, ¬ |(n 0 : ℝ)| ≤ R → v n = 0) :
    matchedReferenceSignedFourierForm A a θ₀ θ v =
      finiteHopFourierForm (stationaryShifts A)
        (fun n g => if |(n 0 : ℝ)| ≤ R ∧ |((n-g) 0 : ℝ)| ≤ R then
          matchedReferenceSignedEntry A a θ₀ θ n (n-g) else 0) v v := by
  apply Finset.sum_congr rfl
  intro g _
  apply tsum_congr
  intro n
  by_cases h : |(n 0 : ℝ)| ≤ R ∧ |((n-g) 0 : ℝ)| ≤ R
  · simp only [ite_eq_left h,matchedReferenceSignedFourierTerm]
  · rcases not_and_or.mp h with hn | hm
    · simp only [matchedReferenceSignedFourierTerm,hv n hn,map_zero,zero_mul]
    · simp only [matchedReferenceSignedFourierTerm,hv (n-g) hm,mul_zero]

private theorem finiteHop_shell_split (S : Finset Index) (D : Index → Index → ℂ)
    (y s v : Index → ℂ) (hadd : ∀ n, y n = s n+v n)
    (hy : Summable fun n : Index => ‖y n‖^2)
    (hs : Summable fun n : Index => ‖s n‖^2)
    (hv : Summable fun n : Index => ‖v n‖^2) {K : ℝ}
    (hD : ∀ g ∈ S, ∀ n, ‖D n g‖ ≤ K) :
    finiteHopFourierForm S D y y = finiteHopFourierForm S D s s +
      finiteHopFourierForm S D v y + finiteHopFourierForm S D s v := by
  unfold finiteHopFourierForm
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  have hss := (finiteHopFourierTerm_summable_norm D s s hs hs g (hD g hg)).of_norm
  have hvy := (finiteHopFourierTerm_summable_norm D v y hv hy g (hD g hg)).of_norm
  have hsv := (finiteHopFourierTerm_summable_norm D s v hs hv g (hD g hg)).of_norm
  rw [← hss.tsum_add hvy,← (hss.add hvy).tsum_add hsv]
  apply tsum_congr
  intro n
  have h : conj (y n)*D n g*y (n-g) =
      conj (s n)*D n g*s (n-g) + conj (v n)*D n g*y (n-g) + conj (s n)*D n g*v (n-g) := by
    rw [hadd n,hadd (n-g),map_add]
    ring
  rw [h,Complex.add_re,Complex.add_re]

theorem matchedReferenceSignedFourierForm_central_lower (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ θ N : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hN : 0 < N)
    (β : Fin 2 → ℝ) {e width L δ B : ℝ} (hL : 1 ≤ L) (hδ : 0 ≤ δ)
    (he : anisotropicShellCutoff C (stationaryTransverseShifts A) width ≤ e)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (v : Index → ℂ), δ*(∑ n ∈ F, ‖v n‖^2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ F v)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (v : Index → ℂ), δ*(∑ n ∈ F, ‖v n‖^2) ≤
        stationarySignedFiniteForm A a θ₀ F v)
    (u : formGraph 0)
    (hActual : (∑' n : Index, if |(n 0 : ℝ)| ≤ 2*N ∧
        width < |stationaryTransverseEnergy C β (Fin.tail n)-e| then
          ‖mFourierCoeff (formGraphValue 0 u) n‖^2 else 0) ≤ (B/L)^2*‖formGraphValue 0 u‖^2) :
    let y := axialFourierMask (axialCutoffLow N) (mFourierCoeff (formGraphValue 0 u))
    δ*fourierSquareMass y - (matchedCentralWindowLoss A a θ₀ N δ B/L)*‖formGraphValue 0 u‖^2 ≤
      matchedReferenceSignedFourierForm A a θ₀ θ y := by
  classical
  let f := mFourierCoeff (formGraphValue 0 u)
  let y := axialFourierMask (axialCutoffLow N) f
  let χ (n : Index) := anisotropicShell C β e width (Fin.tail n)
  let s (n : Index) := if χ n then y n else 0
  let v (n : Index) := if χ n then 0 else y n
  let R := 2*N
  let S := stationaryShifts A
  let K := stationaryCentralRowCap A a θ₀ R/θ₀
  let m := ‖formGraphValue 0 u‖^2
  let D (n g : Index) := if |(n 0 : ℝ)| ≤ R ∧ |((n-g) 0 : ℝ)| ≤ R then
    matchedReferenceSignedEntry A a θ₀ θ n (n-g) else 0
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hK : 0 ≤ K := div_nonneg (stationaryCentralRowCap_nonneg A a θ₀ hR) hθ₀.le
  have hD (g : Index) (hg : g ∈ S) (n : Index) : ‖D n g‖ ≤ K := by
    unfold D
    split
    · rename_i hn
      have hOrig := stationarySignedFourierEntry_norm_le_center A a θ₀ R hθ₀ n g hg hn.1 hn.2
      rw [matchedReferenceSignedEntry_eq_mul A a θ₀ θ hθ₀.ne' (hθ₀.trans_le hθ).ne',norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hOrig
      split
      · simp
      · rw [← Complex.ofReal_div,Complex.norm_real,Real.norm_of_nonneg
          (div_nonneg hθ₀.le (hθ₀.trans_le hθ).le)]
        exact (div_le_one (hθ₀.trans_le hθ)).mpr hθ
    · simpa only [norm_zero] using hK
  have hadd (n : Index) : y n = s n+v n := by by_cases hn : χ n <;> simp [s,v,hn]
  have hf : Summable fun n : Index => ‖f n‖^2 := (hasSum_sq_mFourierCoeff _).summable
  have hy : Summable fun n : Index => ‖y n‖^2 :=
    axialFourierMask_summable_sq (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) hf
  have hsn (n : Index) : ‖s n‖^2 ≤ ‖y n‖^2 := by by_cases hn : χ n <;> simp [s,hn]
  have hvn (n : Index) : ‖v n‖^2 ≤ ‖y n‖^2 := by by_cases hn : χ n <;> simp [v,hn]
  have hs := hy.of_nonneg_of_le (fun _ => sq_nonneg _) hsn
  have hv := hy.of_nonneg_of_le (fun _ => sq_nonneg _) hvn
  have hmy : fourierSquareMass y ≤ m := by
    change fourierSquareMass y ≤ ‖formGraphValue 0 u‖^2
    rw [← fourierSquareMass_coeff (formGraphValue 0 u)]
    exact axialFourierMask_mass_le (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) hf
  have hms : fourierSquareMass s ≤ m := (hs.tsum_le_tsum hsn hy).trans hmy
  have hpart : fourierSquareMass y = fourierSquareMass s+fourierSquareMass v := by
    unfold fourierSquareMass
    rw [← hs.tsum_add hv]
    apply tsum_congr
    intro n
    by_cases hn : χ n <;> simp [s,v,hn]
  have hOutside (n : Index) (hn : ¬ |(n 0 : ℝ)| ≤ R) : y n = 0 :=
    axialFourierMask_low_eq_zero_of_outer hN f n (lt_of_not_ge hn).le
  have hOff : fourierSquareMass v ≤ (B/L)^2*m := by
    let b (n : Index) := if |(n 0 : ℝ)| ≤ R ∧ ¬ χ n then ‖f n‖^2 else 0
    have hb : Summable b := hf.of_nonneg_of_le (fun n => by unfold b; split <;> positivity)
      (fun n => by unfold b; split <;> simp)
    have hbnd (n : Index) : ‖v n‖^2 ≤ b n := by
      by_cases hn : χ n
      · simp [v,hn,b]
      by_cases hr : |(n 0 : ℝ)| ≤ R
      · simp only [v,b,hn,hr,not_false_eq_true,and_self,ite_true,ite_false]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (axialFourierMask_norm_le (axialCutoffLow N) (fun _ => Real.abs_cos_le_one _) f n) 2
      · simp [v,b,hn,hr,hOutside n hr]
    exact (hv.tsum_le_tsum hbnd hb).trans (by simpa only [b,χ,anisotropicShell,not_le] using hActual)
  obtain ⟨F,hF⟩ := exists_centralShellModes C hC hpos β e width R
  have hsf : ∀ n ∉ F, s n = 0 := by
    intro n hn
    by_cases hχ : χ n
    · have hr : ¬ |(n 0 : ℝ)| ≤ R := fun h => hn ((hF n).2 ⟨h,hχ⟩)
      simp only [s,ite_eq_left hχ,hOutside n hr]
    · simp only [s,ite_eq_right hχ]
  have hShell : δ*fourierSquareMass s ≤ matchedReferenceSignedFourierForm A a θ₀ θ s := by
    rw [matchedReferenceSignedFourierForm_eq_finite_of_support A a θ₀ θ F s hsf]
    unfold fourierSquareMass
    rw [tsum_eq_sum (s := F) (fun n hn => by simp [hsf n hn])]
    exact matchedReferenceSignedFiniteForm_shell_lower A C hC hpos a θ₀ θ hθ₀ hθ β he hline hzero F
      (fun n hn => ((hF n).1 hn).2) s
  have hSplit : matchedReferenceSignedFourierForm A a θ₀ θ y =
      matchedReferenceSignedFourierForm A a θ₀ θ s +
      finiteHopFourierForm S D v y + finiteHopFourierForm S D s v := by
    rw [matchedCenter_eq_boundedHop A a θ₀ θ R y hOutside,
      matchedCenter_eq_boundedHop A a θ₀ θ R s (fun n hn => by simp [s,hOutside n hn])]
    exact finiteHop_shell_split S D y s v hadd hy hs hv hD
  have hScaled : L*fourierSquareMass v ≤ (B^2/L)*m := by
    calc
      _ ≤ L*((B/L)^2*m) := mul_le_mul_of_nonneg_left hOff hLpos.le
      _ = _ := by field_simp
  have hinv : 0 ≤ 1/L := div_nonneg zero_le_one hLpos.le
  have hhalf : 0 ≤ K/2 := div_nonneg hK (by norm_num)
  have hcard : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hCross₁ : |finiteHopFourierForm S D v y| ≤
      (S.card : ℝ)*(K/2)*((1+B^2)/L)*m := by
    refine (finiteHopFourierForm_abs_le S D v y hv hy hK hLpos hD).trans ?_
    calc
      _ ≤ (S.card : ℝ)*((K/2)*((B^2/L)*m+(1/L)*m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add hScaled (mul_le_mul_of_nonneg_left hmy hinv)) hhalf) hcard
      _ = _ := by ring
  have hCross₂ : |finiteHopFourierForm S D s v| ≤
      (S.card : ℝ)*(K/2)*((1+B^2)/L)*m := by
    have h := finiteHopFourierForm_abs_le S D s v hs hv hK (one_div_pos.mpr hLpos) hD
    rw [one_div_one_div] at h
    refine h.trans ?_
    calc
      _ ≤ (S.card : ℝ)*((K/2)*((1/L)*m+(B^2/L)*m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hms hinv) hScaled) hhalf) hcard
      _ = _ := by ring
  have hδOff : δ*fourierSquareMass v ≤ δ*((B^2/L)*m) := by
    apply mul_le_mul_of_nonneg_left _ hδ
    exact (show fourierSquareMass v ≤ L*fourierSquareMass v from by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL
        (show 0 ≤ fourierSquareMass v from tsum_nonneg fun _ => sq_nonneg _)).trans hScaled
  have h₁ := (neg_le_abs (finiteHopFourierForm S D v y)).trans hCross₁
  have h₂ := (neg_le_abs (finiteHopFourierForm S D s v)).trans hCross₂
  have hLoss : (matchedCentralWindowLoss A a θ₀ N δ B/L)*m =
      δ*((B^2/L)*m)+(S.card : ℝ)*K*((1+B^2)/L)*m := by
    dsimp only [matchedCentralWindowLoss,K,S,R]
    ring
  change δ*fourierSquareMass y-(matchedCentralWindowLoss A a θ₀ N δ B/L)*m ≤
    matchedReferenceSignedFourierForm A a θ₀ θ y
  rw [hLoss,hSplit,hpart]
  linarith only [hShell,h₁,h₂,hδOff]

end PeriodicAcoustic.Class66
