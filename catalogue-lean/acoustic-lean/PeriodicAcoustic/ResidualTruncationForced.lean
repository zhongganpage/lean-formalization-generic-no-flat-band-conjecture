import PeriodicAcoustic.ResidualTruncationBoundary

/-! The forced weighted estimate on a finite Fourier section. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

/-- For a finite forced Fourier equation, exponential weighting preserves a
uniform norm bound provided the inner cube is chosen beyond the absorption
threshold. No bound in this statement depends on the cap. -/
theorem TrigTensor.exists_cappedFourier_forced_norm_bound (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ε > 0, ∀ (q : Phase) (_ : ∀ i, |q i| ≤ 1/2) (S : Finset Index) (K : ℕ)
      (c f : Index → ℂ) (N B s M : ℝ), 0 ≤ N → 0 ≤ B → s ≤ B → 0 ≤ M →
      2*B+2 ≤ (a/2)*((K : ℝ)+1/2)^2 →
      (∀ m ∈ S, ∑ n ∈ S, A.normalizedEntry q m n*c n = (s : ℂ)*c m+f m) →
      (∀ n ∈ S, n ∉ modeCube K → f n = 0) →
      (∑ n ∈ S, ‖f n‖^2) ≤ 1 → (∑ n ∈ S ∩ modeCube K, ‖c n‖^2) ≤ M^2 →
      Real.sqrt (∑ n ∈ S, ‖(cappedFourierWeight ε K N n : ℂ)*c n‖^2) ≤ 2*(1+M) := by
  classical
  obtain ⟨ε,hε,hfloor⟩ := A.exists_cappedConjugatedForm_floor ha hell
  refine ⟨ε,hε,fun q hq S K c f N B s M hN hB hs hM hthreshold hrows hfs hf hI => ?_⟩
  let W := cappedFourierWeight ε K N
  let w (n : Index) := (W n : ℂ)*c n
  let Xin := S ∩ modeCube K
  let Xout := S \ modeCube K
  let I := ∑ n ∈ Xin, ‖w n‖^2
  let O := ∑ n ∈ Xout, ‖w n‖^2
  have hI₀ : 0 ≤ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hO₀ : 0 ≤ O := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : ∑ n ∈ S, ‖w n‖^2 = I+O := by
    have he : Xout = S \ Xin := by ext n; simp [Xin,Xout]
    dsimp only [I,O]
    rw [he,add_comm,Finset.sum_sdiff Finset.inter_subset_left]
  have hW n (hn : n ∈ modeCube K) : W n = 1 :=
    cappedFourierWeight_eq_one_of_inner ε hN ((mem_modeCube_iff_radius_le K n).mp hn)
  have hI' : I ≤ M^2 := by
    have hsum : I = ∑ n ∈ Xin, ‖c n‖^2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [w,hW _ (Finset.mem_inter.mp hn).2]
    rwa [hsum]
  have hg (n : Index) (hn : n ∈ S) : (W n : ℂ)*f n = f n := by
    by_cases hn' : n ∈ modeCube K
    · simp [hW n hn']
    · simp [hfs n hn hn']
  have hpair := A.cappedConjugatedForm_of_forced_rows q S ε K N s c f hrows
  change A.cappedConjugatedForm q S w ε K N = s*(∑ n ∈ S, ‖w n‖^2) +
    ∑ n ∈ S, (star (w n)*((W n : ℂ)*f n)).re at hpair
  have hforce : ∑ n ∈ S, (star (w n)*((W n : ℂ)*f n)).re ≤ Real.sqrt (I+O) := by
    calc
      _ ≤ ∑ n ∈ S, ‖w n‖*‖f n‖ := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [hg n hn]
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (by simp))
      _ ≤ Real.sqrt (∑ n ∈ S, ‖w n‖^2) * Real.sqrt (∑ n ∈ S, ‖f n‖^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt S _ _
      _ ≤ _ := by
        rw [hsplit]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hf)
  have hweighted : (a/2)*(∑ n ∈ S, normalizedKineticWeight q n*‖w n‖^2) ≤
      B*(I+O)+Real.sqrt (I+O) := by
    refine (hfloor q S w K N).trans ?_
    rw [hpair,hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_right hs (add_nonneg hI₀ hO₀)) hforce
  have hout : (2*B+2)*O ≤ (a/2)*(∑ n ∈ S, normalizedKineticWeight q n*‖w n‖^2) := by
    calc
      _ ≤ (a/2)*(∑ n ∈ Xout, normalizedKineticWeight q n*‖w n‖^2) := by
        unfold O
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro n hn
        rw [← mul_assoc]
        have he := outside_modeCube_normalized_floor K q hq n (Finset.mem_sdiff.mp hn).2
        exact mul_le_mul_of_nonneg_right (hthreshold.trans (mul_le_mul_of_nonneg_left he (by positivity))) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun n _ _ => mul_nonneg (normalizedKineticWeight_nonneg q n) (sq_nonneg _))) (by positivity)
  change Real.sqrt (∑ n ∈ S, ‖w n‖^2) ≤ 2*(1+M)
  rw [hsplit]
  exact weightedTotalNorm_le_of_energy hB hI₀ hO₀ hM hI' (hout.trans hweighted)

/-- One exact finite forced solve gives the polynomial times exponential
bound for the complete residual of its truncated column. The row set may
contain all outgoing rows of the retained cube and the target. -/
theorem TrigTensor.exists_quantitative_residualColumn_of_finite_forced_rows (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ε > 0, ∀ (q : Phase) (_ : ∀ i, |q i| ≤ 1/2) (S T : Finset Index) (K J : ℕ)
      (c : Index → ℂ) (l : Index) (N B s M : ℝ), K ≤ J → modeCube J ⊆ S → T ⊆ S → l ∈ modeCube K →
      0 ≤ N → 0 ≤ B → s ≤ B → 0 ≤ M →
      2*B+2 ≤ (a/2)*((K : ℝ)+1/2)^2 → (J : ℝ)-A.fourierHopRadiusBound-K ≤ N →
      (∀ m ∈ S, ∑ n ∈ S, A.shiftedEntry q s m n*c n = if m = l then 1 else 0) →
      (∑ n ∈ S ∩ modeCube K, ‖c n‖^2) ≤ M^2 →
      (∑ m ∈ T, ‖A.residual q s (modeCube J) (fun n _ => c n) m l‖^2) ≤
        ((A.modeCubeCommutatorBound J)*Real.exp (-ε*((J : ℝ)-A.fourierHopRadiusBound-K)))^2 * (2*(1+M))^2 := by
  classical
  obtain ⟨ε,hε,hweighted⟩ := A.exists_cappedFourier_forced_norm_bound ha hell
  refine ⟨ε,hε,fun q hq S T K J c l N B s M hKJ hS hT hl hN hB hs hM hthreshold hcap hrows hc => ?_⟩
  let f (m : Index) := if m = l then (1 : ℂ) else 0
  have hlJ : l ∈ modeCube J := (mem_modeCube_iff_radius_le J l).mpr
    (((mem_modeCube_iff_radius_le K l).mp hl).trans (by exact_mod_cast hKJ))
  have hforced (m : Index) (hm : m ∈ S) :
      ∑ n ∈ S, A.normalizedEntry q m n*c n = (s : ℂ)*c m+f m := by
    have h := hrows m hm
    simp only [TrigTensor.shiftedEntry,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul] at h
    have hdiag : (∑ n ∈ S, if m = n then (s : ℂ)*c n else 0) = (s : ℂ)*c m := by
      rw [Finset.sum_eq_single_of_mem m hm (fun n _ hne => by simp [Ne.symm hne]),ite_eq_left rfl]
    rw [hdiag] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hfS (m : Index) (_ : m ∈ S) (hm : m ∉ modeCube K) : f m = 0 := by
    have hne : m ≠ l := fun h => hm (h.symm ▸ hl)
    simp [f,hne]
  have hf : (∑ m ∈ S, ‖f m‖^2) ≤ 1 := by
    rw [Finset.sum_eq_single_of_mem l (hS hlJ) (fun m _ hne => by simp [f,hne])]
    simp [f]
  have hW := hweighted q hq S K c f N B s M hN hB hs hM hthreshold hforced hfS hf hc
  let massW := ∑ n ∈ S, ‖(cappedFourierWeight ε K N n : ℂ)*c n‖^2
  have hW₀ : 0 ≤ massW := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hM' : 0 ≤ 2*(1+M) := by positivity
  have hWmass : massW ≤ (2*(1+M))^2 := by
    calc
      _ = (Real.sqrt massW)^2 := (Real.sq_sqrt hW₀).symm
      _ ≤ _ := (sq_le_sq₀ (Real.sqrt_nonneg _) hM').mpr hW
  have hres : (∑ m ∈ T, ‖A.residual q s (modeCube J) (fun n _ => c n) m l‖^2) =
      ∑ m ∈ T, ‖∑ n ∈ S, A.modeCubeCommutatorEntry q J m n*c n‖^2 := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [A.residualColumn_eq_modeCubeCommutator_of_row q s J S c hS hlJ (hrows m (hT hm))]
  rw [hres]
  exact (A.modeCubeCommutator_norm_sq_le_exponential q hq J T S c hε.le hcap).trans
    (mul_le_mul_of_nonneg_left hWmass (sq_nonneg _))

end PeriodicAcoustic
