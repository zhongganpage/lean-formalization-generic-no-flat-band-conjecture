import PeriodicAcoustic.FourierDomain
import PeriodicAcoustic.LowModeMass
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform Fourier tails yield compactness in physical L² for periodic
functions of bounded mass and bounded kinetic energy. The finite partial-sum
definition of the energy ball also enforces summability. -/

noncomputable section

open UnitAddTorus Metric
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Parseval expresses the exact physical L² error of a Fourier truncation
as the mass outside the chosen finite set. -/
theorem fourier_truncation_error (f : CellL2) (S : Finset Index) :
    ‖f - fourierPolynomial S (mFourierCoeff f)‖ ^ 2 =
      mass (mFourierCoeff f) - ∑ n ∈ S, ‖mFourierCoeff f n‖ ^ 2 := by
  classical
  let g := f - fourierPolynomial S (mFourierCoeff f)
  have hg (n : Index) : mFourierCoeff g n = if n ∈ S then 0 else mFourierCoeff f n := by
    dsimp only [g]
    rw [← mFourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply, mFourierBasis_repr,
      mFourierBasis_repr, fourierCoeff_polynomial]
    split_ifs <;> simp
  have hsum := (hasSum_sq_mFourierCoeff g).summable.sum_add_tsum_compl (s := S)
  have hsum' := (hasSum_sq_mFourierCoeff f).summable.sum_add_tsum_compl (s := S)
  have hzero : (∑ n ∈ S, ‖mFourierCoeff g n‖^2) = 0 :=
    Finset.sum_eq_zero (fun n hn => by simp [hg n, hn])
  have heq : (∑' n : ↑(S : Set Index)ᶜ, ‖mFourierCoeff g n‖^2) =
      ∑' n : ↑(S : Set Index)ᶜ, ‖mFourierCoeff f n‖^2 :=
    tsum_congr (fun n => by rw [hg, ite_eq_right (show (n : Index) ∉ S from n.property)])
  rw [hzero, zero_add, heq] at hsum
  change ‖g‖^2 = _
  rw [← mass_eq_norm, mass, ← hsum]
  unfold mass
  linarith

/-- This definition bounds every finite energy sum. In particular, series
which diverge cannot belong to the ball. -/
def periodicEnergyBall (M B : ℝ) : Set CellL2 :=
  {f | ‖f‖^2 ≤ M ∧ ∀ S : Finset Index, ∑ n ∈ S, modeWeight 0 n * ‖mFourierCoeff f n‖^2 ≤ B}

theorem mem_periodicEnergyBall_iff (M B : ℝ) (f : CellL2) :
    f ∈ periodicEnergyBall M B ↔ mass (mFourierCoeff f) ≤ M ∧
      Summable (fun n => modeWeight 0 n * ‖mFourierCoeff f n‖^2) ∧ kinetic 0 (mFourierCoeff f) ≤ B := by
  rw [mass_eq_norm]
  constructor
  · rintro ⟨hm, hB⟩
    have hs := summable_of_sum_le (fun n => mul_nonneg (modeWeight_nonneg 0 n)
      (sq_nonneg (‖mFourierCoeff f n‖))) hB
    exact ⟨hm, hs, hs.tsum_le_of_sum_le hB⟩
  · rintro ⟨hm, hs, hb⟩
    exact ⟨hm, fun S => (hs.sum_le_tsum S (fun n _ => mul_nonneg (modeWeight_nonneg 0 n)
      (sq_nonneg _))).trans hb⟩

private theorem finite_models (M : ℝ) (S : Finset Index) :
    ∃ K : Set CellL2, IsCompact K ∧ ∀ f : CellL2, ‖f‖^2 ≤ M →
      fourierPolynomial S (mFourierCoeff f) ∈ K := by
  classical
  let synth (z : S → ℂ) : CellL2 := ∑ n : S, z n • mFourierBasis n.val
  let box := Set.univ.pi (fun _ : S => closedBall (0 : ℂ) (Real.sqrt M))
  have hc : Continuous synth := by unfold synth; fun_prop
  refine ⟨synth '' box, (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).image hc, ?_⟩
  intro f hf
  refine ⟨fun n => mFourierCoeff f n.val, ?_, ?_⟩
  · intro n _
    have h := (hasSum_sq_mFourierCoeff f).summable.le_tsum n.val (fun i _ => sq_nonneg _)
    have hm := mass_eq_norm f
    unfold mass at hm
    rw [hm] at h
    simpa [dist_zero_right] using (Real.le_sqrt (norm_nonneg _) (by linarith [sq_nonneg ‖f‖])).mpr (h.trans hf)
  · exact S.sum_attach (fun n => mFourierCoeff f n • mFourierBasis n)

theorem totallyBounded_periodicEnergyBall (M B : ℝ) : TotallyBounded (periodicEnergyBall M B) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (B / (ε/2)^2))
  have hk : 1 ≤ (K : ℝ) := (le_max_left _ _).trans hK.le
  have hbig : B < (K : ℝ) * (ε/2)^2 := (div_lt_iff₀ (sq_pos_of_pos he)).mp
    ((le_max_right _ _).trans_lt hK)
  let S := modeCube K
  have hw (n : Index) (hn : n ∉ S) : (K : ℝ) ≤ modeWeight 0 n := by
    have hz : ∀ j, |(0 : Phase) j| ≤ Real.pi := by simp [Real.pi_pos.le]
    have hfloor := outside_modeCube_floor K 0 hz n hn
    have hp : (K : ℝ) ≤ 2 * Real.pi * ((K : ℝ) + 1/2) := by
      nlinarith only [mul_nonneg (show 0 ≤ Real.pi - 2 by linarith [Real.two_le_pi]) (Nat.cast_nonneg K),
        Real.pi_pos, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    exact (show (K : ℝ) ≤ (K : ℝ)^2 by nlinarith [mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hk)]).trans
      (((sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hp).trans hfloor)
  obtain ⟨F, hF, hcontains⟩ := finite_models M S
  obtain ⟨T, hT, hnet⟩ := Metric.totallyBounded_iff.mp hF.totallyBounded (ε/2) he
  refine ⟨T, hT, fun f hf => ?_⟩
  obtain ⟨hm, hs, hb⟩ := (mem_periodicEnergyBall_iff M B f).mp hf
  have ht := exterior_mass_bound 0 S (mFourierCoeff f) K hw (hasSum_sq_mFourierCoeff f).summable hs
  rw [← fourier_truncation_error] at ht
  have hdist : dist f (fourierPolynomial S (mFourierCoeff f)) < ε/2 := by
    rw [dist_eq_norm]
    by_contra! hn
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left ((sq_le_sq₀ he.le (norm_nonneg _)).mpr hn)
      (Nat.cast_nonneg K)).trans (ht.trans hb))) hbig
  have hcov := hnet (hcontains f hf.1)
  simp only [Set.mem_iUnion, mem_ball] at hcov ⊢
  obtain ⟨y, hy, hnear⟩ := hcov
  exact ⟨y, hy, (dist_triangle f _ y).trans_lt (by linarith)⟩

/-- The bounded energy ball is closed in physical L² since each finite
energy partial sum is continuous. Together with total boundedness this gives
compactness of the ball itself. -/
theorem isCompact_periodicEnergyBall (M B : ℝ) : IsCompact (periodicEnergyBall M B) := by
  have hf (n : Index) : Continuous (fun f : CellL2 => mFourierCoeff f n) := by
    simp_rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    fun_prop
  have hclosed : IsClosed (periodicEnergyBall M B) := by
    change IsClosed ({f : CellL2 | ‖f‖^2 ≤ M} ∩
      {f | ∀ S : Finset Index, ∑ n ∈ S, modeWeight 0 n * ‖mFourierCoeff f n‖^2 ≤ B})
    apply IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
    rw [show ({f : CellL2 | ∀ S : Finset Index, ∑ n ∈ S, modeWeight 0 n * ‖mFourierCoeff f n‖^2 ≤ B}) =
      ⋂ S : Finset Index, {f : CellL2 | ∑ n ∈ S, modeWeight 0 n * ‖mFourierCoeff f n‖^2 ≤ B} by ext; simp]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  exact (totallyBounded_periodicEnergyBall M B).isCompact_of_isClosed hclosed

/-- In the form domain, summability comes directly from the three physical
shifted gradients. Bounded values and kinetic energy yield a precompact set
of values in physical L². -/
theorem totallyBounded_formValues (M B : ℝ) :
    TotallyBounded ((fun u : FormVector 0 => u.val) ''
      {u | ‖u.val‖^2 ≤ M ∧ kinetic 0 (mFourierCoeff u.val) ≤ B}) := by
  apply (totallyBounded_periodicEnergyBall M B).subset
  rintro f ⟨u, ⟨hm, hk⟩, rfl⟩
  apply (mem_periodicEnergyBall_iff M B _).mpr
  exact ⟨(mass_eq_norm u.val).trans_le hm, (gradient_parseval 0 u.val u.grad u.grad_coeff).summable, hk⟩

end PeriodicAcoustic
