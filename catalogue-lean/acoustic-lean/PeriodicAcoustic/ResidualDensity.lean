import PeriodicAcoustic.CoupledResidual
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Dense range of the shifted Fourier columns produces arbitrarily small
finite Frobenius residuals. The trial set is shared by every target column. -/

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

abbrev FourierL2 := lp (fun _ : Index => ℂ) 2

/-- A shifted matrix column, including its energy diagonal, as an ℓ² vector. -/
def TrigTensor.shiftedColumn (A : TrigTensor) (q : Phase) (s : ℝ) (j : Index) : FourierL2 :=
  ∑ m ∈ A.outgoing j, lp.single 2 m (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0))

theorem TrigTensor.shiftedColumn_apply (A : TrigTensor) (q : Phase) (s : ℝ) (j m : Index) :
    A.shiftedColumn q s j m = A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0) := by
  classical
  rw [shiftedColumn, lp.coeFn_sum, Finset.sum_apply]
  by_cases hm : m ∈ A.outgoing j
  · rw [Finset.sum_eq_single_of_mem m hm (fun i _ hi => lp.single_apply_ne 2 i _ hi.symm)]
    simp
  · have hzero := shifted_blochEntry_zero_outside A (physicalPhase q) (4 * Real.pi^2*s) hm
    rw [A.shifted_entry_scaled] at hzero
    have hscale : ((4 * Real.pi^2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (4 * Real.pi ^ 2 : ℝ) ≠ 0 by positivity)
    rw [(mul_eq_zero.mp hzero).resolve_left hscale]
    exact Finset.sum_eq_zero (fun i hi => lp.single_apply_ne 2 i _ (fun he => hm (he ▸ hi)))

theorem TrigTensor.inner_shiftedColumn (A : TrigTensor) (q : Phase) (s : ℝ)
    (j : Index) (c : FourierL2) :
    inner ℂ (A.shiftedColumn q s j) c =
      ∑ m ∈ A.outgoing j, conj (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) * c m := by
  simp only [shiftedColumn, sum_inner, lp.inner_single_left, RCLike.inner_apply, mul_comm]

/-- Apply the normalized shifted matrix to a finitely supported trial vector. -/
def TrigTensor.trialAction (A : TrigTensor) (q : Phase) (s : ℝ) :
    (Index →₀ ℂ) →ₗ[ℂ] FourierL2 := Finsupp.linearCombination ℂ (A.shiftedColumn q s)

theorem TrigTensor.trialAction_apply (A : TrigTensor) (q : Phase) (s : ℝ)
    (w : Index →₀ ℂ) (F : Finset Index) (hF : w.support ⊆ F) (m : Index) :
    A.trialAction q s w m =
      ∑ j ∈ F, (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) * w j := by
  rw [trialAction, Finsupp.linearCombination_apply_of_mem_supported ℂ (v := A.shiftedColumn q s)
    (show w ∈ Finsupp.supported ℂ ℂ (F : Set Index) from hF), lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, A.shiftedColumn_apply, mul_comm]

/-- The same finite trial set realizes all target columns. Any finite row sum
is dominated by the full Hilbert norm, so the row set can be chosen afterward. -/
theorem TrigTensor.exists_residual_lt_of_denseRange (A : TrigTensor) (q : Phase) (s : ℝ)
    (hd : DenseRange (A.trialAction q s)) (Y : Finset Index) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset Index) (U : Index → Index → ℂ), ∀ T : Finset Index,
      (∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q s F U m n‖^2) < ε := by
  classical
  let b := ε / ((Y.card : ℝ) + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  choose w hw using fun n : Index =>
    hd.exists_dist_lt (lp.single 2 n 1 : FourierL2) (Real.sqrt_pos.mpr hb)
  let F := Y.biUnion (fun n => (w n).support)
  refine ⟨F, fun j n => w n j, fun T => ?_⟩
  have hone (n : Index) (hn : n ∈ Y) :
      (∑ m ∈ T, ‖A.residual q s F (fun j i => w i j) m n‖^2) ≤ b := by
    let err : FourierL2 := A.trialAction q s (w n) - lp.single 2 n 1
    have hF : (w n).support ⊆ F := fun j hj => Finset.mem_biUnion.mpr ⟨n, hn, hj⟩
    have herr (m : Index) : A.residual q s F (fun j i => w i j) m n = err m := by
      simp only [err, lp.coeFn_sub, Pi.sub_apply, A.trialAction_apply q s _ F hF,
        TrigTensor.residual]
      by_cases hm : m = n <;> simp [lp.single_apply, hm]
    have hnorm : ‖err‖ < Real.sqrt b := by
      simpa only [err, dist_comm (lp.single 2 n 1 : FourierL2), dist_eq_norm] using hw n
    calc
      _ = ∑ m ∈ T, ‖err m‖^2 := by simp_rw [herr]
      _ ≤ ‖err‖^2 := by
        simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) err T
      _ ≤ b := by
        rw [← Real.sq_sqrt hb.le]
        exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm.le
  calc
    _ ≤ ∑ _n ∈ Y, b := Finset.sum_le_sum hone
    _ = Y.card * b := by simp
    _ < ε := by
      dsimp [b]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

/-- Orthogonality to every shifted column is the only obstruction to dense range. -/
theorem TrigTensor.denseRange_trialAction_of_column_annihilator
    (A : TrigTensor) (q : Phase) (s : ℝ)
    (hann : ∀ c : FourierL2, (∀ j, inner ℂ (A.shiftedColumn q s j) c = 0) → c = 0) :
    DenseRange (A.trialAction q s) := by
  change Dense ((A.trialAction q s).range : Set FourierL2)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro c hc
  apply hann c
  intro j
  apply Submodule.inner_right_of_mem_orthogonal _ hc
  refine ⟨Finsupp.single j 1, ?_⟩
  simp [trialAction]

theorem TrigTensor.denseRange_trialAction_iff_column_annihilator
    (A : TrigTensor) (q : Phase) (s : ℝ) :
    DenseRange (A.trialAction q s) ↔
      ∀ c : FourierL2, (∀ j, inner ℂ (A.shiftedColumn q s j) c = 0) → c = 0 := by
  refine ⟨?_, A.denseRange_trialAction_of_column_annihilator q s⟩
  intro hd c hc
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  apply hd.induction_on (p := fun x => inner ℂ x c = 0) c
  · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  · intro w
    simp only [trialAction, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_smul_left, hc, mul_zero, Finset.sum_const_zero]

theorem TrigTensor.exists_residual_lt_of_column_annihilator
    (A : TrigTensor) (q : Phase) (s : ℝ)
    (hann : ∀ c : FourierL2, (∀ j, inner ℂ (A.shiftedColumn q s j) c = 0) → c = 0)
    (Y : Finset Index) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset Index) (U : Index → Index → ℂ), ∀ T : Finset Index,
      (∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q s F U m n‖^2) < ε :=
  A.exists_residual_lt_of_denseRange q s (A.denseRange_trialAction_of_column_annihilator q s hann) Y hε

/-- Any finite collection of modes fits inside every sufficiently large signed cube. -/
theorem exists_eventual_subset_modeCube (F : Finset Index) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, F ⊆ modeCube J := by
  classical
  let radius (n : Index) := Finset.univ.sup fun i => (n i).natAbs
  refine ⟨F.sup radius, ?_⟩
  intro J hJ n hn
  simp only [modeCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : (n i).natAbs ≤ radius n := Finset.le_sup (f := fun j => (n j).natAbs)
    (Finset.mem_univ i)
  have hh : (n i).natAbs ≤ J := hi.trans ((Finset.le_sup (f := radius) hn).trans hJ)
  have hz : ((n i).natAbs : ℤ) ≤ (J : ℤ) := by exact_mod_cast hh
  rw [Int.natCast_natAbs] at hz
  exact abs_le.mp hz

/-- Extending a trial by zero preserves every residual entry, including exterior rows. -/
theorem TrigTensor.residual_zeroExtend (A : TrigTensor) (q : Phase) (s : ℝ)
    (F G : Finset Index) (hFG : F ⊆ G) (U : Index → Index → ℂ) (m n : Index) :
    A.residual q s G (fun j k => if j ∈ F then U j k else 0) m n =
      A.residual q s F U m n := by
  unfold TrigTensor.residual
  congr 1
  rw [← Finset.sum_subset hFG (fun j _ hj => by simp [hj])]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

/-- A single zero-extended trial works on all sufficiently large cubes. -/
theorem TrigTensor.exists_eventual_cube_residual_lt_of_denseRange
    (A : TrigTensor) (q : Phase) (s : ℝ) (hd : DenseRange (A.trialAction q s))
    (Y : Finset Index) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ ≥ K, ∃ U : Index → Index → ℂ, ∀ J ≥ J₀, ∀ T : Finset Index,
      (∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q s (modeCube J) U m n‖^2) < ε := by
  obtain ⟨F, U, hU⟩ := A.exists_residual_lt_of_denseRange q s hd Y hε
  obtain ⟨L, hL⟩ := exists_eventual_subset_modeCube F
  refine ⟨max K L, le_max_left _ _, fun j n => if j ∈ F then U j n else 0, ?_⟩
  intro J hJ T
  have hF := hL J ((le_max_right K L).trans hJ)
  simpa only [A.residual_zeroExtend q s F _ hF] using hU T

end PeriodicAcoustic
