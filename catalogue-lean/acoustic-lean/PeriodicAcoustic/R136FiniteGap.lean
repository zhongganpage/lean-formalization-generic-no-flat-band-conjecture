import PeriodicAcoustic.R136DefectCore

/-! Finite spectral cutoff and continuity of the compact spectral defect. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Remark136

/-- Distance to the indexed spectral values from `0` through `N`. -/
def finiteSpectralGap (N : ℕ) (eval : ℕ → ℝ) (e : ℝ) : ℝ :=
  (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun n => dist e (eval n))

/-- A uniform ground-state upper bound and a tail bound reduce the full
distance on the energy window to a single finite set of indices. -/
theorem infDist_range_eq_finiteSpectralGap {N : ℕ} {eval : ℕ → ℝ} {e H G : ℝ}
    (he : e ∈ Icc 0 H) (hzero : 0 ≤ eval 0) (hground : eval 0 ≤ G)
    (htail : ∀ n > N, H + max H G ≤ eval n) :
    Metric.infDist e (range eval) = finiteSpectralGap N eval e := by
  have hbase : dist e (eval 0) ≤ max H G := by
    rw [Real.dist_eq, abs_le]
    have := le_max_left H G
    have := le_max_right H G
    exact ⟨by linarith [he.1], by linarith [he.2]⟩
  have hzeroMem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  unfold finiteSpectralGap
  apply le_antisymm
  · apply Finset.le_inf'
    intro n _
    exact Metric.infDist_le_dist_of_mem (mem_range_self n)
  · apply (Metric.le_infDist ⟨eval 0, mem_range_self 0⟩).mpr
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ Finset.range (N + 1)
    · exact Finset.inf'_le _ hn
    · have hfar := htail n (by simpa [Finset.mem_range] using hn)
      have heeval : e ≤ eval n := by linarith [he.2, he.1, le_max_left H G]
      calc
        _ ≤ dist e (eval 0) := Finset.inf'_le _ hzeroMem
        _ ≤ max H G := hbase
        _ ≤ dist e (eval n) := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr heeval)]
          linarith [he.2]

theorem continuous_finiteSpectralGap {X : Type*} [TopologicalSpace X]
    (N : ℕ) (eval : X → ℕ → ℝ) (heval : ∀ n ≤ N, Continuous (fun x => eval x n)) :
    Continuous (fun z : X × ℝ => finiteSpectralGap N (eval z.1) z.2) := by
  unfold finiteSpectralGap
  apply Continuous.finset_inf'_apply
  intro n hn
  exact continuous_snd.dist ((heval n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).comp continuous_fst)

/-- A compact phase space and a compact energy window preserve joint
continuity under the phase maximum and the energy minimum. -/
theorem continuous_phaseMaximum_and_defect {A P : Type*} [TopologicalSpace A]
    [TopologicalSpace P] [CompactSpace P] (gap : A → ℝ → P → ℝ) (H : ℝ)
    (hg : Continuous (fun z : (A × ℝ) × P => gap z.1.1 z.1.2 z.2)) :
    Continuous (fun z : A × ℝ => phaseMaximum gap z.1 z.2) ∧
      Continuous (spectralDefect gap H) := by
  have hm : Continuous (fun z : A × ℝ => phaseMaximum gap z.1 z.2) := by
    simpa only [phaseMaximum, image_univ] using isCompact_univ.continuous_sSup hg
  exact ⟨hm, isCompact_Icc.continuous_sInf hm⟩

/-- Joint continuity of the finitely retained min–max eigenvalues suffices for
continuity of the full spectral defect on the parameter space. The parameter
space can be the subtype of a closed coefficient box. -/
theorem continuous_spectralDefect_of_uniform_cutoff {A P : Type*} [TopologicalSpace A]
    [TopologicalSpace P] [CompactSpace P] (eval : A → P → ℕ → ℝ) (H G : ℝ) (N : ℕ)
    (hzero : ∀ a k, 0 ≤ eval a k 0) (hground : ∀ a k, eval a k 0 ≤ G)
    (htail : ∀ a k n, N < n → H + max H G ≤ eval a k n)
    (heval : ∀ n ≤ N, Continuous (fun z : A × P => eval z.1 z.2 n)) :
    Continuous (spectralDefect (fun a e k => Metric.infDist e (range (eval a k))) H) := by
  let gap (a : A) (e : ℝ) (k : P) := finiteSpectralGap N (eval a k) e
  have hprod : Continuous (fun z : (A × ℝ) × P => ((z.1.1, z.2), z.1.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  have hg : Continuous (fun z : (A × ℝ) × P => gap z.1.1 z.1.2 z.2) :=
    (continuous_finiteSpectralGap N (fun z : A × P => eval z.1 z.2) heval).comp hprod
  apply (continuous_phaseMaximum_and_defect gap H hg).2.congr
  intro a
  unfold spectralDefect
  congr 1
  apply image_congr
  intro e he
  unfold phaseMaximum
  apply congrArg sSup
  apply congrArg Set.range
  funext k
  exact (infDist_range_eq_finiteSpectralGap he (hzero a k) (hground a k) (htail a k)).symm

end PeriodicAcoustic.Remark136
