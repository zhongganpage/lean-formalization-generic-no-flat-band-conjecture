import PeriodicAcoustic.CutoffCommutator
import PeriodicAcoustic.CutoffGeometry
import PeriodicAcoustic.ResidualDensity

/-! An ℓ² vector orthogonal to all shifted Fourier columns has finite
physical kinetic energy. Ellipticity, finite Fourier range and the cutoff
double commutator give a bound uniform over all partial sums. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

theorem TrigTensor.sum_kinetic_le_of_column_null (A : TrigTensor) (q : Phase) (s a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ j, |q j| ≤ 1/2)
    (c : FourierL2) (hnull : ∀ n, inner ℂ (A.shiftedColumn q s n) c = 0) :
    ∃ D : ℝ, ∀ S : Finset Index, (∑ n ∈ S, modeWeight (physicalPhase q) n * ‖c n‖^2) ≤ D := by
  classical
  obtain ⟨C, hC, hcol⟩ := A.uniform_cutoff_sum q 0 hq
  let M := ‖c‖^2
  let scale := 4 * Real.pi^2
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  refine ⟨scale * (max s 0 * M + C / 2 * M) / a, ?_⟩
  intro S
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ n ∈ S, modeRadius n)
  have hRpos : 0 < R := by
    exact_mod_cast (Finset.sum_nonneg (fun n (_ : n ∈ S) => modeRadius_nonneg n)).trans_lt hR
  let T := S ∪ (modeCube (2 * R)).biUnion A.outgoing
  have hsub : S ⊆ T := Finset.subset_union_left
  have hone n (hn : n ∈ S) : modeCutoff R n = 1 :=
    modeCutoff_eq_one hRpos ((Finset.single_le_sum (fun n _ => modeRadius_nonneg n) hn).trans hR.le)
  have hTest m (_ : m ∈ T) (hm : modeCutoff R m ≠ 0) :
      ∑ n ∈ T, A.normalizedEntry q m n * c n = (s : ℂ) * c m := by
    apply A.local_row_of_annihilator q s c (fun n => by rw [← A.inner_shiftedColumn, hnull])
    have hcube : m ∈ modeCube (2 * R) := by
      by_contra h
      exact hm (modeCutoff_zero_outside hRpos h)
    exact fun n hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hcube, hn⟩)
  have hcontrol := FourierCutoff.energy_le_of_column_bound T (A.normalizedEntry q) c
    (modeCutoff R) s C (A.normalizedEntry_hermitian q) hTest (fun n _ => by
      simpa only [TrigTensor.shiftedEntry, Complex.ofReal_zero, ite_self, sub_zero] using
        hcol R hRpos n T)
  have hmT : ∑ n ∈ T, ‖c n‖^2 ≤ M := by
    simpa [M] using lp.sum_rpow_le_norm_rpow (p := (2 : ENNReal)) (by norm_num) c T
  have hχT : ∑ n ∈ T, (modeCutoff R n)^2 * ‖c n‖^2 ≤ M := by
    apply le_trans _ hmT
    apply Finset.sum_le_sum
    intro n _
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa using (sq_le_sq₀ (modeCutoff_nonneg R n) zero_le_one).mpr (modeCutoff_le_one R n)
  have heUpper := hcontrol.trans (add_le_add
    (mul_le_mul (le_max_left s 0) hχT (Finset.sum_nonneg fun n _ => by positivity) (le_max_right s 0))
    (mul_le_mul_of_nonneg_left hmT (by positivity : 0 ≤ C/2)))
  have hweight : (∑ n ∈ S, modeWeight (physicalPhase q) n * ‖c n‖^2) ≤
      ∑ n ∈ T, modeWeight (physicalPhase q) n * (modeCutoff R n)^2 * ‖c n‖^2 := by
    calc
      _ = ∑ n ∈ S, modeWeight (physicalPhase q) n * (modeCutoff R n)^2 * ‖c n‖^2 := by
        exact Finset.sum_congr rfl (fun n hn => by rw [hone n hn]; ring)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
        mul_nonneg (mul_nonneg (modeWeight_nonneg _ _) (sq_nonneg _)) (sq_nonneg _))
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm _ a]
  exact ((mul_le_mul_of_nonneg_left hweight ha.le).trans
    (A.finite_cutoff_floor q T c (modeCutoff R) hell)).trans
    (mul_le_mul_of_nonneg_left heUpper hscale)

/-- Orthogonality to the Fourier columns supplies exactly the extra
summability required by the form-domain synthesis theorem. -/
theorem TrigTensor.summable_kinetic_of_column_null (A : TrigTensor) (q : Phase) (s a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ j, |q j| ≤ 1/2)
    (c : FourierL2) (hnull : ∀ n, inner ℂ (A.shiftedColumn q s n) c = 0) :
    Summable (fun n => modeWeight (physicalPhase q) n * ‖c n‖^2) := by
  obtain ⟨D, hD⟩ := A.sum_kinetic_le_of_column_null q s a ha hell hq c hnull
  exact summable_of_sum_le (fun n => mul_nonneg (modeWeight_nonneg _ _) (sq_nonneg _)) hD

end PeriodicAcoustic
