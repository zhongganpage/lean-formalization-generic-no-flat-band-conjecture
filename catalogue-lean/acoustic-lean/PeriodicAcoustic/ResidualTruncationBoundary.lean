import PeriodicAcoustic.ResidualQuantitativeTruncation

/-! Boundary support and entry bounds for the Fourier truncation commutator. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic

/-- A common upper bound for the radius of every Fourier shift. -/
def TrigTensor.fourierHopRadiusBound (A : TrigTensor) : ℝ :=
  ∑ h ∈ A.outgoing 0, modeCubeRadius h

theorem TrigTensor.fourierHopRadiusBound_nonneg (A : TrigTensor) : 0 ≤ A.fourierHopRadiusBound :=
  Finset.sum_nonneg fun h _ => modeCubeRadius_nonneg h

theorem TrigTensor.modeCubeRadius_sub_le_of_entry_ne_zero (A : TrigTensor)
    (q : Phase) (m n : Index) (hne : A.normalizedEntry q m n ≠ 0) :
    modeCubeRadius (m-n) ≤ A.fourierHopRadiusBound := by
  have hm : m ∈ A.outgoing n := by
    by_contra h
    exact hne (A.normalizedEntry_zero_outside q h)
  exact Finset.single_le_sum (fun h _ => modeCubeRadius_nonneg h) ((mem_outgoing_iff_sub A m n).mp hm)

/-- The matrix entry of `H Π_J - Π_J H`. The energy term commutes with the
truncation, so it does not appear. -/
def TrigTensor.modeCubeCommutatorEntry (A : TrigTensor) (q : Phase) (J : ℕ) (m n : Index) : ℂ :=
  ((if n ∈ modeCube J then (1 : ℂ) else 0)-(if m ∈ modeCube J then (1 : ℂ) else 0)) *
    A.normalizedEntry q m n

/-- Only input and output indices in the boundary band can contribute to the
truncation commutator. The bound is uniform in the phase. -/
theorem TrigTensor.modeCubeCommutatorEntry_boundary (A : TrigTensor) (q : Phase) (J : ℕ) (m n : Index)
    (hne : A.modeCubeCommutatorEntry q J m n ≠ 0) :
    (J : ℝ)-A.fourierHopRadiusBound < modeCubeRadius m ∧
      modeCubeRadius m ≤ (J : ℝ)+A.fourierHopRadiusBound ∧
    (J : ℝ)-A.fourierHopRadiusBound < modeCubeRadius n ∧
      modeCubeRadius n ≤ (J : ℝ)+A.fourierHopRadiusBound := by
  have hentry : A.normalizedEntry q m n ≠ 0 := by
    intro hz
    exact hne (by simp [TrigTensor.modeCubeCommutatorEntry,hz])
  have hhop := abs_le.mp ((modeCubeRadius_sub_bound m n).trans (A.modeCubeRadius_sub_le_of_entry_ne_zero q m n hentry))
  have hr := A.fourierHopRadiusBound_nonneg
  have hside : (m ∈ modeCube J ∧ n ∉ modeCube J) ∨ (m ∉ modeCube J ∧ n ∈ modeCube J) := by
    by_cases hm : m ∈ modeCube J <;> by_cases hn : n ∈ modeCube J
    · exact False.elim (hne (by simp [TrigTensor.modeCubeCommutatorEntry,hm,hn]))
    · exact Or.inl ⟨hm,hn⟩
    · exact Or.inr ⟨hm,hn⟩
    · exact False.elim (hne (by simp [TrigTensor.modeCubeCommutatorEntry,hm,hn]))
  rcases hside with ⟨hm,hn⟩ | ⟨hm,hn⟩
  · have hm' := (mem_modeCube_iff_radius_le J m).mp hm
    have hn' := lt_of_not_ge (fun h => hn ((mem_modeCube_iff_radius_le J n).mpr h))
    exact ⟨by linarith [hhop.1],by linarith [hr],by linarith [hr],by linarith [hhop.1]⟩
  · have hm' := lt_of_not_ge (fun h => hm ((mem_modeCube_iff_radius_le J m).mpr h))
    have hn' := (mem_modeCube_iff_radius_le J n).mp hn
    exact ⟨by linarith [hr],by linarith [hhop.2],by linarith [hhop.2],by linarith [hr]⟩

private theorem normalizedKinetic_sqrt_le_radius (q : Phase) (hq : ∀ i, |q i| ≤ 1/2)
    (m : Index) {R : ℝ} (hm : modeCubeRadius m ≤ R) :
    Real.sqrt (normalizedKineticWeight q m) ≤ 2*(1+R) := by
  have hR := (modeCubeRadius_nonneg m).trans hm
  have hcoord (j : Fin 3) : |(m j : ℝ)| ≤ modeCubeRadius m := by
    simpa only [modeCubeRadius,Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin 3 => (m j : ℝ)) j
  have hmomentum (j : Fin 3) : |normalizedMomentum q m j| ≤ 1+R := by
    unfold normalizedMomentum
    exact (abs_add_le _ _).trans (by linarith only [(hcoord j).trans hm,hq j])
  apply (Real.sqrt_le_left (by positivity : 0 ≤ 2*(1+R))).mpr
  calc
    normalizedKineticWeight q m ≤ ∑ _j : Fin 3, (1+R)^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs (normalizedMomentum q m j)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hmomentum j)
    _ ≤ (2*(1+R))^2 := by simp; nlinarith only [sq_nonneg (1+R)]

private theorem norm_modeCubeIndicator_sub_le_one (J : ℕ) (m n : Index) :
    ‖((if n ∈ modeCube J then (1 : ℂ) else 0)-(if m ∈ modeCube J then (1 : ℂ) else 0))‖ ≤ 1 := by
  by_cases hm : m ∈ modeCube J <;> by_cases hn : n ∈ modeCube J <;> simp [hm,hn]

/-- Coefficients on the boundary band grow at most quadratically in the
radius, with the coefficient envelope of the individual shift. -/
theorem TrigTensor.norm_modeCubeCommutatorEntry_le (A : TrigTensor) (q : Phase)
    (hq : ∀ j, |q j| ≤ 1/2) (J : ℕ) (m n : Index) :
    ‖A.modeCubeCommutatorEntry q J m n‖ ≤ A.fourierCoefficientEntrySum (m-n)*
      (2*(1+((J : ℝ)+A.fourierHopRadiusBound)))^2 := by
  have hb : 0 ≤ A.fourierCoefficientEntrySum (m-n) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hz : A.modeCubeCommutatorEntry q J m n = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hb (sq_nonneg _)
  have hband := A.modeCubeCommutatorEntry_boundary q J m n hz
  unfold TrigTensor.modeCubeCommutatorEntry
  rw [norm_mul]
  calc
    _ ≤ ‖A.normalizedEntry q m n‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_modeCubeIndicator_sub_le_one J m n)
    _ ≤ _ := (A.normalizedEntry_le_kinetic q m n).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [pow_two]
  exact mul_le_mul (normalizedKinetic_sqrt_le_radius q hq m hband.2.1)
    (normalizedKinetic_sqrt_le_radius q hq n hband.2.2.2) (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) J,A.fourierHopRadiusBound_nonneg]))

/-- The dimensionless quadratic factor in the truncation commutator bound. -/
def TrigTensor.modeCubeCommutatorBound (A : TrigTensor) (J : ℕ) : ℝ :=
  (2*(1+((J : ℝ)+A.fourierHopRadiusBound)))^2 *
    ∑ h ∈ A.outgoing 0, A.fourierCoefficientEntrySum h

private theorem entrySum_nonneg (A : TrigTensor) (h : Index) : 0 ≤ A.fourierCoefficientEntrySum h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem TrigTensor.modeCubeCommutatorBound_nonneg (A : TrigTensor) (J : ℕ) :
    0 ≤ A.modeCubeCommutatorBound J :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun h _ => entrySum_nonneg A h)

private theorem norm_commutator_le_supported (A : TrigTensor) (q : Phase) (hq : ∀ i, |q i| ≤ 1/2)
    (J : ℕ) (m n : Index) : ‖A.modeCubeCommutatorEntry q J m n‖ ≤
    (2*(1+((J : ℝ)+A.fourierHopRadiusBound)))^2 *
      (if m-n ∈ A.outgoing 0 then A.fourierCoefficientEntrySum (m-n) else 0) := by
  by_cases hg : m-n ∈ A.outgoing 0
  · simpa only [ite_eq_left hg, mul_comm] using A.norm_modeCubeCommutatorEntry_le q hq J m n
  · have hz := A.normalizedEntry_zero_outside q (fun h => hg ((mem_outgoing_iff_sub A m n).mp h))
    simp [TrigTensor.modeCubeCommutatorEntry,hz,hg]

private theorem sum_supported_entry_le (A : TrigTensor) (S : Finset Index) (v : Index → Index)
    (hv : Function.Injective v) :
    (∑ n ∈ S, if v n ∈ A.outgoing 0 then A.fourierCoefficientEntrySum (v n) else 0) ≤
      ∑ h ∈ A.outgoing 0, A.fourierCoefficientEntrySum h := by
  classical
  let f (h : Index) := if h ∈ A.outgoing 0 then A.fourierCoefficientEntrySum h else 0
  change (∑ n ∈ S, f (v n)) ≤ _
  rw [← Finset.sum_image (fun a _ b _ h => hv h)]
  dsimp only [f]
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => (Finset.mem_filter.mp hh).2)
    (fun h _ _ => entrySum_nonneg A h)

/-- Finite Schur bound in squared ℓ² norm for a matrix with both row and
column sums bounded. -/
private theorem finite_schur_norm_sq {ι : Type*} (S T : Finset ι) (D : ι → ι → ℂ) (c : ι → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hr : ∀ m ∈ S, ∑ n ∈ T, ‖D m n‖ ≤ M)
    (hc : ∀ n ∈ T, ∑ m ∈ S, ‖D m n‖ ≤ M) :
    ∑ m ∈ S, ‖∑ n ∈ T, D m n*c n‖^2 ≤ M^2*(∑ n ∈ T, ‖c n‖^2) := by
  have hrow (m : ι) (hm : m ∈ S) : ‖∑ n ∈ T, D m n*c n‖^2 ≤ M*(∑ n ∈ T, ‖D m n‖*‖c n‖^2) := by
    let b (n : ι) := Real.sqrt ‖D m n‖
    have hb (n : ι) : b n^2 = ‖D m n‖ := Real.sq_sqrt (norm_nonneg _)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq T b (fun n => b n*‖c n‖)
    have hp (n : ι) : b n*(b n*‖c n‖) = ‖D m n‖*‖c n‖ := by rw [← mul_assoc,← pow_two,hb]
    simp only [hp,mul_pow,hb] at hCS
    have htriangle : ‖∑ n ∈ T, D m n*c n‖ ≤ ∑ n ∈ T, ‖D m n‖*‖c n‖ := by
      simpa only [norm_mul] using norm_sum_le T (fun n => D m n*c n)
    refine ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      htriangle).trans (hCS.trans ?_)
    exact mul_le_mul_of_nonneg_right (hr m hm) (Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hcol : ∑ m ∈ S, ∑ n ∈ T, ‖D m n‖*‖c n‖^2 ≤ M*(∑ n ∈ T, ‖c n‖^2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc n hn) (sq_nonneg _)
  calc
    _ ≤ ∑ m ∈ S, M*(∑ n ∈ T, ‖D m n‖*‖c n‖^2) := Finset.sum_le_sum hrow
    _ = M*(∑ m ∈ S, ∑ n ∈ T, ‖D m n‖*‖c n‖^2) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcol hM).trans_eq (by ring)

/-- The complete commutator on arbitrary finite row and input sets has a
quadratic norm bound, with only boundary-band input contributing. -/
theorem TrigTensor.modeCubeCommutator_norm_sq_le (A : TrigTensor) (q : Phase)
    (hq : ∀ j, |q j| ≤ 1/2) (J : ℕ) (S T : Finset Index) (c : Index → ℂ) :
    ∑ m ∈ S, ‖∑ n ∈ T, A.modeCubeCommutatorEntry q J m n*c n‖^2 ≤
      (A.modeCubeCommutatorBound J)^2 *
        ∑ n ∈ T.filter (fun n => (J : ℝ)-A.fourierHopRadiusBound < modeCubeRadius n), ‖c n‖^2 := by
  classical
  let F := T.filter (fun n => (J : ℝ)-A.fourierHopRadiusBound < modeCubeRadius n)
  let D := A.modeCubeCommutatorEntry q J
  let P := (2*(1+((J : ℝ)+A.fourierHopRadiusBound)))^2
  have he (m : Index) : (∑ n ∈ F, D m n*c n) = ∑ n ∈ T, D m n*c n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hF
    have hz : D m n = 0 := by
      by_contra hne
      exact hF (Finset.mem_filter.mpr ⟨hn,(A.modeCubeCommutatorEntry_boundary q J m n hne).2.2.1⟩)
    rw [hz,zero_mul]
  change (∑ m ∈ S, ‖∑ n ∈ T, D m n*c n‖^2) ≤ _
  simp_rw [← he]
  apply finite_schur_norm_sq S F D c (A.modeCubeCommutatorBound J) (A.modeCubeCommutatorBound_nonneg J)
  · intro m _
    calc
      _ ≤ ∑ n ∈ F, P*(if m-n ∈ A.outgoing 0 then A.fourierCoefficientEntrySum (m-n) else 0) :=
        Finset.sum_le_sum fun n _ => norm_commutator_le_supported A q hq J m n
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_supported_entry_le A F (m-·) (fun _ _ h => sub_right_inj.mp h)) (sq_nonneg _)
  · intro n _
    calc
      _ ≤ ∑ m ∈ S, P*(if m-n ∈ A.outgoing 0 then A.fourierCoefficientEntrySum (m-n) else 0) :=
        Finset.sum_le_sum fun m _ => norm_commutator_le_supported A q hq J m n
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_supported_entry_le A S (·-n) (fun _ _ h => sub_left_inj.mp h)) (sq_nonneg _)

/-- The boundary portion of the unweighted input is exponentially small
relative to the total capped weighted mass, once the cap reaches the band. -/
theorem TrigTensor.modeCube_boundary_mass_le_weighted (A : TrigTensor) (J : ℕ)
    (T : Finset Index) (c : Index → ℂ) {ε K N : ℝ} (hε : 0 ≤ ε)
    (hcap : (J : ℝ)-A.fourierHopRadiusBound-K ≤ N) :
    ∑ n ∈ T.filter (fun n => (J : ℝ)-A.fourierHopRadiusBound < modeCubeRadius n), ‖c n‖^2 ≤
      (Real.exp (-ε*((J : ℝ)-A.fourierHopRadiusBound-K)))^2 *
        ∑ n ∈ T, ‖(cappedFourierWeight ε K N n : ℂ)*c n‖^2 := by
  classical
  let d := (J : ℝ)-A.fourierHopRadiusBound-K
  let F := T.filter (fun n => (J : ℝ)-A.fourierHopRadiusBound < modeCubeRadius n)
  change (∑ n ∈ F, ‖c n‖^2) ≤ (Real.exp (-ε*d))^2 * _
  calc
    _ ≤ ∑ n ∈ F, (Real.exp (-ε*d))^2 * ‖(cappedFourierWeight ε K N n : ℂ)*c n‖^2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hr := (Finset.mem_filter.mp hn).2
      have hdist : d ≤ cappedFourierDistance K N n := by
        refine le_min hcap ((show d ≤ modeCubeRadius n-K by dsimp [d]; linarith only [hr]).trans (le_max_left _ _))
      have hW := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hε)
      have hinv : 1 ≤ Real.exp (-ε*d)*cappedFourierWeight ε K N n := by
        have he : Real.exp (-ε*d)*Real.exp (ε*d) = 1 := by
          rw [← Real.exp_add,show -ε*d+ε*d=0 by ring,Real.exp_zero]
        rw [← he]
        exact mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
      have hone := (sq_le_sq₀ zero_le_one (by positivity : 0 ≤ Real.exp (-ε*d)*cappedFourierWeight ε K N n)).mpr hinv
      calc
        _ = (1 : ℝ)^2*‖c n‖^2 := by norm_num
        _ ≤ (Real.exp (-ε*d)*cappedFourierWeight ε K N n)^2*‖c n‖^2 :=
          mul_le_mul_of_nonneg_right hone (sq_nonneg ‖c n‖)
        _ = _ := by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cappedFourierWeight_pos _ _ _ _).le]
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)

/-- Quantitative commutator bound with the polynomial factor and exponential
tail that enter the finite-residual size estimate. -/
theorem TrigTensor.modeCubeCommutator_norm_sq_le_exponential (A : TrigTensor) (q : Phase)
    (hq : ∀ j, |q j| ≤ 1/2) (J : ℕ) (S T : Finset Index) (c : Index → ℂ) {ε K N : ℝ}
    (hε : 0 ≤ ε) (hcap : (J : ℝ)-A.fourierHopRadiusBound-K ≤ N) :
    ∑ m ∈ S, ‖∑ n ∈ T, A.modeCubeCommutatorEntry q J m n*c n‖^2 ≤
      ((A.modeCubeCommutatorBound J)*Real.exp (-ε*((J : ℝ)-A.fourierHopRadiusBound-K)))^2 *
        ∑ n ∈ T, ‖(cappedFourierWeight ε K N n : ℂ)*c n‖^2 := by
  refine (A.modeCubeCommutator_norm_sq_le q hq J S T c).trans ?_
  have h := mul_le_mul_of_nonneg_left (A.modeCube_boundary_mass_le_weighted J T c hε hcap)
    (sq_nonneg (A.modeCubeCommutatorBound J))
  simpa only [mul_pow,mul_assoc] using h

/-- For a forced Fourier row, cutting the solution leaves precisely the
boundary commutator. The target mode belongs to the retained cube. -/
theorem TrigTensor.residualColumn_eq_modeCubeCommutator_of_row (A : TrigTensor)
    (q : Phase) (s : ℝ) (J : ℕ) (S : Finset Index) (c : Index → ℂ) {m l : Index}
    (hS : modeCube J ⊆ S) (hl : l ∈ modeCube J)
    (hrow : ∑ n ∈ S, A.shiftedEntry q s m n*c n = if m = l then 1 else 0) :
    A.residual q s (modeCube J) (fun n _ => c n) m l =
      ∑ n ∈ S, A.modeCubeCommutatorEntry q J m n*c n := by
  classical
  have hentry (n : Index) : A.modeCubeCommutatorEntry q J m n =
      ((if n ∈ modeCube J then (1 : ℂ) else 0)-(if m ∈ modeCube J then (1 : ℂ) else 0))*
        A.shiftedEntry q s m n := by
    by_cases he : m = n
    · subst n; simp [TrigTensor.modeCubeCommutatorEntry]
    · simp [TrigTensor.modeCubeCommutatorEntry,TrigTensor.shiftedEntry,he]
  have hcut : (∑ n ∈ S, (if n ∈ modeCube J then (1 : ℂ) else 0)* (A.shiftedEntry q s m n*c n)) =
      ∑ n ∈ modeCube J, A.shiftedEntry q s m n*c n := by
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    congr 1
    ext n
    exact ⟨fun hn => (Finset.mem_filter.mp hn).2,fun hn => Finset.mem_filter.mpr ⟨hS hn,hn⟩⟩
  simp_rw [hentry,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum (a := (if m ∈ modeCube J then (1 : ℂ) else 0))]
  rw [hcut,hrow]
  unfold TrigTensor.residual
  change _ - (if m = l then (1 : ℂ) else 0) = _
  by_cases hm : m = l
  · subst m; simp [hl,TrigTensor.shiftedEntry]
  · simp [hm,TrigTensor.shiftedEntry]

end PeriodicAcoustic
