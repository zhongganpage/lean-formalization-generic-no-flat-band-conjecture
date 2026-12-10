import PeriodicAcoustic.CornerFreeShells

/-! Exact cross-phase momentum checks for the free-shell endpoint joins.
The momentum components are integers in units of π. A radius-two mode
cube contains every shell needed by these comparisons. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic

/-- The real phase whose components on the stated axes are π. -/
def halfShiftAxesPhase (axes : Finset (Fin 3)) : Phase :=
  fun j => if j ∈ axes then Real.pi else 0

/-- The momentum in units of π on the common doubled lattice. -/
def halfShiftMomentumIndex (axes : Finset (Fin 3)) (n : Index) : Index :=
  fun j => 2*n j + if j ∈ axes then 1 else 0

def halfShiftAxesFreeLevel (axes : Finset (Fin 3)) (n : Index) : ℤ :=
  ∑ j, halfShiftMomentumIndex axes n j ^ 2

def halfShiftMomentumDot (axes otherAxes : Finset (Fin 3)) (n m : Index) : ℤ :=
  ∑ j, halfShiftMomentumIndex axes n j * halfShiftMomentumIndex otherAxes m j

/-- The initial segment of axes used in the standard corner table. -/
def prefixHalfShiftAxes (m : Fin 4) : Finset (Fin 3) :=
  Finset.univ.filter fun j => j.val < m.val

theorem halfShiftAxesPhase_eq_halfPeriodPhase (m : Fin 4) :
    halfShiftAxesPhase (prefixHalfShiftAxes m) = halfPeriodPhase m := by
  funext j
  simp [halfShiftAxesPhase, prefixHalfShiftAxes, halfPeriodPhase]

theorem halfShiftAxesFreeLevel_eq_halfPeriodFreeLevel (m : Fin 4) (n : Index) :
    halfShiftAxesFreeLevel (prefixHalfShiftAxes m) n = halfPeriodFreeLevel m n := by
  simp [halfShiftAxesFreeLevel, prefixHalfShiftAxes, halfShiftMomentumIndex,
    halfPeriodFreeLevel, halfPeriodComponent]

@[simp] theorem halfShiftAxesPhase_empty : halfShiftAxesPhase ∅ = 0 := by
  funext j
  simp [halfShiftAxesPhase]

theorem halfShiftAxesPhase_singleton (j : Fin 3) :
    halfShiftAxesPhase {j} = fun i => if i = j then Real.pi else 0 := by
  funext i
  simp [halfShiftAxesPhase]

theorem halfShiftAxes_momentum (axes : Finset (Fin 3)) (n : Index) (j : Fin 3) :
    momentum (halfShiftAxesPhase axes) n j = Real.pi * (halfShiftMomentumIndex axes n j : ℝ) := by
  simp only [momentum, halfShiftAxesPhase, halfShiftMomentumIndex]
  split_ifs <;> push_cast <;> ring

theorem halfShiftAxes_modeWeight (axes : Finset (Fin 3)) (n : Index) :
    modeWeight (halfShiftAxesPhase axes) n = Real.pi ^ 2 * (halfShiftAxesFreeLevel axes n : ℝ) := by
  unfold modeWeight halfShiftAxesFreeLevel
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [halfShiftAxes_momentum]
  ring

theorem halfShiftAxes_modeWeight_eq_iff_freeLevel (axes : Finset (Fin 3)) (n : Index) (s : ℤ) :
    modeWeight (halfShiftAxesPhase axes) n = Real.pi ^ 2 * (s : ℝ) ↔
      halfShiftAxesFreeLevel axes n = s := by
  rw [halfShiftAxes_modeWeight]
  constructor
  · intro h
    exact_mod_cast (mul_left_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero) h)
  · intro h
    rw [h]

theorem halfShiftAxes_momentum_dot (axes otherAxes : Finset (Fin 3)) (n m : Index) :
    ∑ j, momentum (halfShiftAxesPhase axes) n j * momentum (halfShiftAxesPhase otherAxes) m j =
      Real.pi ^ 2 * (halfShiftMomentumDot axes otherAxes n m : ℝ) := by
  unfold halfShiftMomentumDot
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [halfShiftAxes_momentum,halfShiftAxes_momentum]
  ring

theorem halfShiftAxes_momentum_dot_ne_zero {axes otherAxes : Finset (Fin 3)} {n m : Index}
    (h : halfShiftMomentumDot axes otherAxes n m ≠ 0) :
    (∑ j, momentum (halfShiftAxesPhase axes) n j * momentum (halfShiftAxesPhase otherAxes) m j) ≠ 0 := by
  rw [halfShiftAxes_momentum_dot]
  exact mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by exact_mod_cast h)

private def cubeIndex (t : Fin 3 → Fin 5) : Index :=
  fun j => (t j : ℤ) - 2

private def cubeShell (axes : Finset (Fin 3)) (s : ℤ) : Finset (Fin 3 → Fin 5) :=
  Finset.univ.filter fun t => halfShiftAxesFreeLevel axes (cubeIndex t) = s

private theorem exists_cubeShell_index (axes : Finset (Fin 3)) (n : Index) (s : ℤ)
    (hs : halfShiftAxesFreeLevel axes n = s) (hs' : s ≤ 22) :
    ∃ t ∈ cubeShell axes s, cubeIndex t = n := by
  have hn (j : Fin 3) : -2 ≤ n j ∧ n j ≤ 2 := by
    have he : halfShiftMomentumIndex axes n j ^ 2 ≤ s := by
      have hi := Finset.single_le_sum (f := fun i => halfShiftMomentumIndex axes n i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      exact hi.trans_eq hs
    have hsq : halfShiftMomentumIndex axes n j ^ 2 < (5 : ℤ)^2 := by omega
    have ha : |halfShiftMomentumIndex axes n j| < 5 := by
      apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
      simpa only [sq_abs] using hsq
    have h := abs_lt.mp ha
    simp only [halfShiftMomentumIndex] at h
    split_ifs at h <;> omega
  let t (j : Fin 3) : Fin 5 := ⟨(n j + 2).toNat, by have := hn j; omega⟩
  have ht : cubeIndex t = n := by
    funext j
    have hj := hn j
    dsimp [cubeIndex,t]
    omega
  refine ⟨t, ?_, ht⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm ▸ hs⟩

/-- Lower comparison shell at the old phase and upper comparison shell
at the new phase. -/
structure ContrastMomentumJoin where
  oldAxes : Finset (Fin 3)
  oldLevel : ℤ
  newAxes : Finset (Fin 3)
  newLevel : ℤ

/-- Fixed-phase checks for R045 in the order 12, 13, 14, 19, 20, 21,
followed by the R043 join at contrast 5/2. The R045 join at 22 chooses
an axis from the new shell and is checked separately. -/
def contrastFixedMomentumJoin : Fin 7 → ContrastMomentumJoin :=
  ![⟨∅,12,{0},9⟩, ⟨{0},13,{1,2},10⟩, ⟨{0,1},14,Finset.univ,11⟩,
    ⟨Finset.univ,19,∅,16⟩, ⟨∅,20,{0},17⟩, ⟨{0},21,{1,2},18⟩,
    ⟨{0},5,{1,2},2⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem fixedMomentumJoinCheck :
    ∀ r : Fin 7, let c := contrastFixedMomentumJoin r
      ∀ n ∈ cubeShell c.oldAxes c.oldLevel, ∀ m ∈ cubeShell c.newAxes c.newLevel,
        halfShiftMomentumDot c.oldAxes c.newAxes (cubeIndex n) (cubeIndex m) ≠ 0 := by
  decide +kernel

private theorem fixedMomentumJoinLevelBound :
    ∀ r : Fin 7, let c := contrastFixedMomentumJoin r
      c.oldLevel ≤ 22 ∧ c.newLevel ≤ 22 := by
  decide +kernel

/-- Every momentum pair in a fixed comparison row has nonzero dot
product. The finite check covers the full integer lattice by the shell
bound. -/
theorem contrastJoinMomentum_fixed_ne_zero (r : Fin 7) (n m : Index)
    (hn : halfShiftAxesFreeLevel (contrastFixedMomentumJoin r).oldAxes n =
      (contrastFixedMomentumJoin r).oldLevel)
    (hm : halfShiftAxesFreeLevel (contrastFixedMomentumJoin r).newAxes m =
      (contrastFixedMomentumJoin r).newLevel) :
    halfShiftMomentumDot (contrastFixedMomentumJoin r).oldAxes
      (contrastFixedMomentumJoin r).newAxes n m ≠ 0 := by
  obtain ⟨n',hn',rfl⟩ := exists_cubeShell_index _ n _ hn (fixedMomentumJoinLevelBound r).1
  obtain ⟨m',hm',rfl⟩ := exists_cubeShell_index _ m _ hm (fixedMomentumJoinLevelBound r).2
  exact fixedMomentumJoinCheck r n' hn' m' hm'

theorem contrastJoinMomentum_12_ne_zero (n m : Index)
    (hn : halfShiftAxesFreeLevel ∅ n = 12) (hm : halfShiftAxesFreeLevel {0} m = 9) :
    halfShiftMomentumDot ∅ {0} n m ≠ 0 :=
  contrastJoinMomentum_fixed_ne_zero 0 n m hn hm

theorem contrastJoinMomentum_13_ne_zero (n m : Index)
    (hn : halfShiftAxesFreeLevel {0} n = 13) (hm : halfShiftAxesFreeLevel {1,2} m = 10) :
    halfShiftMomentumDot {0} {1,2} n m ≠ 0 :=
  contrastJoinMomentum_fixed_ne_zero 1 n m hn hm

theorem contrastJoinMomentum_14_ne_zero (n m : Index)
    (hn : halfShiftAxesFreeLevel {0,1} n = 14) (hm : halfShiftAxesFreeLevel Finset.univ m = 11) :
    halfShiftMomentumDot {0,1} Finset.univ n m ≠ 0 :=
  contrastJoinMomentum_fixed_ne_zero 2 n m hn hm

theorem contrastJoinMomentum_19_ne_zero (n m : Index)
    (hn : halfShiftAxesFreeLevel Finset.univ n = 19) (hm : halfShiftAxesFreeLevel ∅ m = 16) :
    halfShiftMomentumDot Finset.univ ∅ n m ≠ 0 :=
  contrastJoinMomentum_fixed_ne_zero 3 n m hn hm

theorem contrastJoinMomentum_20_ne_zero (n m : Index)
    (hn : halfShiftAxesFreeLevel ∅ n = 20) (hm : halfShiftAxesFreeLevel {0} m = 17) :
    halfShiftMomentumDot ∅ {0} n m ≠ 0 :=
  contrastJoinMomentum_fixed_ne_zero 4 n m hn hm

theorem contrastJoinMomentum_21_ne_zero (n m : Index)
    (hn : halfShiftAxesFreeLevel {0} n = 21) (hm : halfShiftAxesFreeLevel {1,2} m = 18) :
    halfShiftMomentumDot {0} {1,2} n m ≠ 0 :=
  contrastJoinMomentum_fixed_ne_zero 5 n m hn hm

theorem contrastJoinMomentum_5_ne_zero (n m : Index)
    (hn : halfShiftAxesFreeLevel {0} n = 5) (hm : halfShiftAxesFreeLevel {1,2} m = 2) :
    halfShiftMomentumDot {0} {1,2} n m ≠ 0 :=
  contrastJoinMomentum_fixed_ne_zero 6 n m hn hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem level19_magnitudeOneCheck :
    ∀ m ∈ cubeShell Finset.univ 19, ∃! j : Fin 3,
      (halfShiftMomentumIndex Finset.univ (cubeIndex m) j).natAbs = 1 := by
  simp only [ExistsUnique]
  decide +kernel

/-- A triple-shift level-19 momentum has a unique coordinate of
magnitude one. -/
theorem tripleHalfShift_level19_existsUnique_magnitudeOne (m : Index)
    (hm : halfShiftAxesFreeLevel Finset.univ m = 19) :
    ∃! j : Fin 3, (halfShiftMomentumIndex Finset.univ m j).natAbs = 1 := by
  obtain ⟨m',hm',rfl⟩ := exists_cubeShell_index _ m _ hm (by decide)
  exact level19_magnitudeOneCheck m' hm'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem level22_momentumCheck :
    ∀ (j : Fin 3) (m) (_ : m ∈ cubeShell Finset.univ 19),
      (halfShiftMomentumIndex Finset.univ (cubeIndex m) j).natAbs = 1 →
      ∀ n ∈ cubeShell (Finset.univ.erase j) 22,
        halfShiftMomentumDot (Finset.univ.erase j) Finset.univ (cubeIndex n) (cubeIndex m) ≠ 0 := by
  decide +kernel

/-- At the R045 join at 22, leave unshifted the coordinate where the
selected new level-19 momentum has magnitude one. It has nonzero dot
product with every old level-22 momentum at that phase. -/
theorem contrastJoinMomentum_22_ne_zero (j : Fin 3) (n m : Index)
    (hn : halfShiftAxesFreeLevel (Finset.univ.erase j) n = 22)
    (hm : halfShiftAxesFreeLevel Finset.univ m = 19)
    (hj : (halfShiftMomentumIndex Finset.univ m j).natAbs = 1) :
    halfShiftMomentumDot (Finset.univ.erase j) Finset.univ n m ≠ 0 := by
  obtain ⟨n',hn',rfl⟩ := exists_cubeShell_index _ n _ hn (by decide)
  obtain ⟨m',hm',rfl⟩ := exists_cubeShell_index _ m _ hm (by decide)
  exact level22_momentumCheck j m' hm' hj n' hn'

theorem contrastJoinMomentum_22_exists_old_axes (m : Index)
    (hm : halfShiftAxesFreeLevel Finset.univ m = 19) :
    ∃ j : Fin 3, (halfShiftMomentumIndex Finset.univ m j).natAbs = 1 ∧
      ∀ n, halfShiftAxesFreeLevel (Finset.univ.erase j) n = 22 →
        halfShiftMomentumDot (Finset.univ.erase j) Finset.univ n m ≠ 0 := by
  obtain ⟨j,hj,_⟩ := tripleHalfShift_level19_existsUnique_magnitudeOne m hm
  exact ⟨j,hj,fun n hn => contrastJoinMomentum_22_ne_zero j n m hn hm hj⟩

end PeriodicAcoustic
