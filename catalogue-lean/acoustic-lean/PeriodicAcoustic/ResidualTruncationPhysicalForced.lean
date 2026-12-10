import PeriodicAcoustic.ResidualTruncationPhysicalWeights

/-! Applying the physical exponential coercivity to an exact forced weak
solution gives an L² bound uniform in the cap. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem inner_eq_tsum_fourier (u v : CellL2) :
    inner ℂ u v = ∑' n, conj (mFourierCoeff u n)*mFourierCoeff v n := by
  let e := (mFourierBasis (d := Fin 3)).repr
  rw [← e.inner_map_map,lp.inner_eq_tsum]
  simp only [e,mFourierBasis_repr,RCLike.inner_apply,mul_comm]

private theorem fourier_partial_mass_le (f : CellL2) (S : Finset Index) :
    ∑ n ∈ S, ‖mFourierCoeff f n‖^2 ≤ ‖f‖^2 := by
  have h := (hasSum_sq_mFourierCoeff f).summable.sum_le_tsum S (fun n _ => sq_nonneg ‖mFourierCoeff f n‖)
  change _ ≤ mass (mFourierCoeff f) at h
  simpa only [mass_eq_norm] using h

/-- An exact weak forced solution in a real fibre has a uniformly bounded
capped exponential weight. The input norm may be taken from a resolvent-gap
estimate, and the dimensionless forcing has unit norm and inner support. -/
theorem TrigTensor.exists_cappedFourier_physical_forced_norm_bound (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ε > 0, ∀ (q : Phase) (_ : ∀ i, |q i| ≤ 1/2) (u : FormVector (physicalPhase q)) (f : CellL2)
      (K : ℕ) (N B s M : ℝ), 0 ≤ N → 0 ≤ B → s ≤ B → 0 ≤ M → ‖u.val‖ ≤ M → ‖f‖ ≤ 1 →
      2*B+2 ≤ (a/2)*((K : ℝ)+1/2)^2 → (∀ n ∉ modeCube K, mFourierCoeff f n = 0) →
      (∀ v : FormVector (physicalPhase q), weakForm A.field v u = ((4*Real.pi^2 : ℝ) : ℂ)*
        ((s : ℂ)*inner ℂ v.val u.val+inner ℂ v.val f)) →
      ∃ w : FormVector (physicalPhase q),
        (∀ n, mFourierCoeff w.val n = (cappedFourierWeight ε K N n : ℂ)*mFourierCoeff u.val n) ∧
        ‖w.val‖ ≤ 2*(1+M) := by
  obtain ⟨ε,hε,hfloor⟩ := A.exists_cappedFourier_weakForm_floor ha hell
  refine ⟨ε,hε,fun q hq u f K N B s M hN hB hs hM hUM hf hthreshold hfs hforced => ?_⟩
  obtain ⟨w,v,hw,hv,hweak⟩ := hfloor q u K N
  refine ⟨w,hw,?_⟩
  let k := physicalPhase q
  let P := 4*Real.pi^2
  let d := mFourierCoeff w.val
  let I := ∑ n ∈ modeCube K, ‖d n‖^2
  let O := ‖w.val‖^2-I
  have hP : 0 < P := by dsimp [P]; positivity
  have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hO : 0 ≤ O := sub_nonneg.mpr (fourier_partial_mass_le w.val (modeCube K))
  have hsplit : I+O = ‖w.val‖^2 := by dsimp [O]; ring
  have hW (n : Index) (hn : n ∈ modeCube K) : cappedFourierWeight ε K N n = 1 :=
    cappedFourierWeight_eq_one_of_inner ε hN ((mem_modeCube_iff_radius_le K n).mp hn)
  have hIM : I ≤ M^2 := by
    have hI' : I = ∑ n ∈ modeCube K, ‖mFourierCoeff u.val n‖^2 := by
      exact Finset.sum_congr rfl fun n hn => by simp only [d,hw,hW n hn,Complex.ofReal_one,one_mul]
    rw [hI']
    exact (fourier_partial_mass_le u.val (modeCube K)).trans ((sq_le_sq₀ (norm_nonneg _) hM).mpr hUM)
  have hvu : inner ℂ v.val u.val = inner ℂ w.val w.val := by
    rw [inner_eq_tsum_fourier,inner_eq_tsum_fourier]
    apply tsum_congr
    intro n
    simp only [hw,hv,map_mul,map_pow,Complex.conj_ofReal]
    ring
  have hvf : inner ℂ v.val f = inner ℂ w.val f := by
    rw [inner_eq_tsum_fourier,inner_eq_tsum_fourier]
    apply tsum_congr
    intro n
    by_cases hn : n ∈ modeCube K
    · simp [hw,hv,hW n hn]
    · simp [hfs n hn]
  have hforcing : (inner ℂ w.val f).re ≤ ‖w.val‖ := by
    calc
      _ ≤ ‖inner ℂ w.val f‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖w.val‖*‖f‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hf
  have hkin : (a/2)*kinetic k d ≤ P*(B*‖w.val‖^2+‖w.val‖) := by
    have heq := congrArg Complex.re (hforced v)
    simp only [Complex.re_ofReal_mul,Complex.add_re] at heq
    have hinner : (inner ℂ w.val w.val).re = ‖w.val‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) w.val).symm
    rw [hvu,hvf,hinner] at heq
    exact hweak.trans (heq.le.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) hforcing) hP.le))
  have htail : (P*((K : ℝ)+1/2)^2)*O ≤ kinetic k d := by
    have hflo (n : Index) (hn : n ∉ modeCube K) : P*((K : ℝ)+1/2)^2 ≤ modeWeight k n := by
      dsimp only [k]
      rw [modeWeight_physicalPhase_eq]
      exact mul_le_mul_of_nonneg_left (outside_modeCube_normalized_floor K q hq n hn) hP.le
    have h := exterior_mass_bound k (modeCube K) d (P*((K : ℝ)+1/2)^2) hflo
      (hasSum_sq_mFourierCoeff w.val).summable (gradient_parseval k w.val w.grad w.grad_coeff).summable
    simpa only [O,I,d,mass_eq_norm] using h
  have hscaled : P*((2*B+2)*O) ≤ P*(B*(I+O)+Real.sqrt (I+O)) := by
    rw [hsplit,Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ P*(((a/2)*((K : ℝ)+1/2)^2)*O) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hthreshold hO) hP.le
      _ = (a/2)*((P*((K : ℝ)+1/2)^2)*O) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ a/2)).trans hkin
  have habs := weightedTotalNorm_le_of_energy hB hI hO hM hIM ((mul_le_mul_iff_right₀ hP).mp hscaled)
  rwa [hsplit,Real.sqrt_sq (norm_nonneg _)] at habs

end PeriodicAcoustic
