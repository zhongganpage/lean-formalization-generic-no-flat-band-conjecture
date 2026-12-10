import PeriodicAcoustic.ResidualDensity
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Openness and compactness for finite Bloch-fibre certificates. A compact
energy set covered by strict tests admits finitely many phases and trials,
all usable on every sufficiently large cube. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic

/-- A strict normalized Frobenius test, using exactly the required outgoing rows. -/
def TrigTensor.strictResidualTest (A : TrigTensor) (q : Phase) (s a : ℝ) (K : ℕ)
    (F : Finset Index) (U : Index → Index → ℂ) : Prop :=
  s < a * ((K : ℝ) + 1/2)^2 * (1 - ∑ n ∈ modeCube K,
    ∑ m ∈ A.residualRows (modeCube K) F, ‖A.residual q s F U m n‖^2)

theorem TrigTensor.continuous_residual_phase_energy (A : TrigTensor)
    (F : Finset Index) (U : Index → Index → ℂ) (m n : Index) :
    Continuous (fun p : Phase × ℝ => A.residual p.1 p.2 F U m n) := by
  unfold TrigTensor.residual
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul _ continuous_const
  apply Continuous.sub
  · unfold TrigTensor.normalizedEntry normalizedMomentum
    fun_prop
  · by_cases h : m = j <;> simp [h] <;> fun_prop

theorem TrigTensor.isOpen_strictResidualTest (A : TrigTensor) (a : ℝ) (K : ℕ)
    (F : Finset Index) (U : Index → Index → ℂ) :
    IsOpen {p : Phase × ℝ | A.strictResidualTest p.1 p.2 a K F U} := by
  unfold strictResidualTest
  apply isOpen_lt continuous_snd
  apply Continuous.mul continuous_const
  apply Continuous.sub continuous_const
  exact continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun m _ =>
    (A.continuous_residual_phase_energy F U m n).norm.pow 2

theorem TrigTensor.isOpen_strictResidualTest_energy (A : TrigTensor) (q : Phase)
    (a : ℝ) (K : ℕ) (F : Finset Index) (U : Index → Index → ℂ) :
    IsOpen {s : ℝ | A.strictResidualTest q s a K F U} :=
  (A.isOpen_strictResidualTest a K F U).preimage (continuous_const.prodMk continuous_id)

/-- Every neighborhood of a phase in the closed Brillouin cube contains a
rational phase still inside the cube, including at a face or corner. -/
theorem exists_rational_phase_in_open (O : Set Phase) (hO : IsOpen O)
    {q : Phase} (hq : ∀ j, |q j| ≤ 1/2) (hmem : q ∈ O) :
    ∃ r : Fin 3 → ℚ, (∀ j, |r j| ≤ 1/2) ∧ (fun j => (r j : ℝ)) ∈ O := by
  let clip (p : Phase) (i : Fin 3) : ℝ := max (-(1/2)) (min (p i) (1/2))
  have hclip : Continuous clip := by
    unfold clip
    fun_prop
  have hfix : clip q = q := by
    funext i
    simp only [clip, min_eq_left (abs_le.mp (hq i)).2, max_eq_right (abs_le.mp (hq i)).1]
  have hd : DenseRange (fun (r : Fin 3 → ℚ) j => (r j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨r, hr⟩ := hd.exists_mem_open (hO.preimage hclip)
    ⟨q, show clip q ∈ O by rwa [hfix]⟩
  refine ⟨fun j => max (-(1/2)) (min (r j) (1/2)), ?_, ?_⟩
  · intro j
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  · change (fun j => max (-(1/2)) (min (r j : ℝ) (1/2))) ∈ O at hr
    simpa only [Rat.cast_max, Rat.cast_min, Rat.cast_neg, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using hr

theorem TrigTensor.exists_rational_phase_strictResidualTest (A : TrigTensor) (q : Phase)
    (s a : ℝ) (K : ℕ) (F : Finset Index) (U : Index → Index → ℂ)
    (hq : ∀ j, |q j| ≤ 1/2) (hp : A.strictResidualTest q s a K F U) :
    ∃ r : Fin 3 → ℚ, (∀ j, |r j| ≤ 1/2) ∧
      A.strictResidualTest (fun j => (r j : ℝ)) s a K F U :=
  exists_rational_phase_in_open {p | A.strictResidualTest p s a K F U}
    ((A.isOpen_strictResidualTest a K F U).preimage (continuous_id.prodMk continuous_const)) hq hp

private theorem residual_zero_outside_rows (A : TrigTensor) (q : Phase) (s : ℝ)
    (Y F : Finset Index) (U : Index → Index → ℂ) {m n : Index} (hn : n ∈ Y)
    (hm : m ∉ A.residualRows Y F) : A.residual q s F U m n = 0 := by
  classical
  have hmn : m ≠ n := fun h => hm (Finset.mem_union_left _ (h ▸ hn))
  have hcol (j : Index) (hj : j ∈ F) :
      A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0) = 0 := by
    have ho : m ∉ A.outgoing j := fun h =>
      hm (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, h⟩))
    have hz := shifted_blochEntry_zero_outside A (physicalPhase q) (4*Real.pi^2*s) ho
    rw [A.shifted_entry_scaled] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by
      exact_mod_cast (show (4*Real.pi^2 : ℝ) ≠ 0 by positivity))
  simp only [TrigTensor.residual, ite_eq_right hmn, sub_zero]
  exact Finset.sum_eq_zero (fun j hj => by rw [hcol j hj, zero_mul])

/-- Zero extension preserves the squared residual, including the additional
outgoing rows from the larger section. -/
theorem TrigTensor.residual_frobeniusSq_zeroExtend (A : TrigTensor) (q : Phase) (s : ℝ)
    (K : ℕ) (F G : Finset Index) (hFG : F ⊆ G) (U : Index → Index → ℂ) :
    (∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) G,
      ‖A.residual q s G (fun j n => if j ∈ F then U j n else 0) m n‖^2) =
    ∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) F, ‖A.residual q s F U m n‖^2 := by
  classical
  have hrows : A.residualRows (modeCube K) F ⊆ A.residualRows (modeCube K) G := by
    apply Finset.union_subset_union_right
    intro x hx
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨j, hFG hj, h⟩
  simp_rw [A.residual_zeroExtend q s F G hFG]
  have h (n : Index) (hn : n ∈ modeCube K) :
      (∑ m ∈ A.residualRows (modeCube K) F, ‖A.residual q s F U m n‖^2) =
      ∑ m ∈ A.residualRows (modeCube K) G, ‖A.residual q s F U m n‖^2 :=
    Finset.sum_subset hrows (fun m _ hm => by
      rw [residual_zero_outside_rows A q s _ F U hn hm, norm_zero, zero_pow (by decide : 2 ≠ 0)])
  exact (Finset.sum_congr rfl h).symm

/-- Zero extension preserves the test even though enlarging the trial support
also enlarges its set of outgoing rows. -/
theorem TrigTensor.strictResidualTest_zeroExtend_iff (A : TrigTensor) (q : Phase) (s a : ℝ)
    (K : ℕ) (F G : Finset Index) (hFG : F ⊆ G) (U : Index → Index → ℂ) :
    A.strictResidualTest q s a K G (fun j n => if j ∈ F then U j n else 0) ↔
      A.strictResidualTest q s a K F U := by
  unfold strictResidualTest
  rw [A.residual_frobeniusSq_zeroExtend q s K F G hFG U]

/-- A finite menu of phases and trial matrices serves the entire compact set
and remains valid at every larger common section size. -/
private theorem finite_panel_for_phases {Q : Type*} (phaseOf : Q → Phase)
    (A : TrigTensor) (a : ℝ) (K : ℕ)
    (W : Set ℝ) (hW : IsCompact W)
    (hpass : ∀ s ∈ W, ∃ (q : Q) (F : Finset Index) (U : Index → Index → ℂ),
      (∀ i, |phaseOf q i| ≤ 1/2) ∧ A.strictResidualTest (phaseOf q) s a K F U) :
    ∃ J₀ ≥ K, ∃ (P : Finset W) (q : W → Q) (U : W → Index → Index → ℂ),
      ∀ J ≥ J₀, ∀ s ∈ W, ∃ i ∈ P, (∀ j, |phaseOf (q i) j| ≤ 1/2) ∧
        A.strictResidualTest (phaseOf (q i)) s a K (modeCube J) (U i) := by
  classical
  choose q F U hq htest using fun x : W => hpass x x.property
  let O (x : W) : Set ℝ := {s | A.strictResidualTest (phaseOf (q x)) s a K (F x) (U x)}
  have hc : W ⊆ ⋃ x, O x := fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, htest ⟨s, hs⟩⟩
  obtain ⟨P, hP⟩ := hW.elim_finite_subcover O
    (fun x => A.isOpen_strictResidualTest_energy (phaseOf (q x)) a K (F x) (U x)) hc
  obtain ⟨L, hL⟩ := exists_eventual_subset_modeCube (P.biUnion F)
  refine ⟨max K L, le_max_left _ _, P, q,
    fun x j n => if j ∈ F x then U x j n else 0, ?_⟩
  intro J hJ s hs
  obtain ⟨x, hx, hxs⟩ := Set.mem_iUnion₂.mp (hP hs)
  have hFx : F x ⊆ modeCube J := fun j hj =>
    hL J ((le_max_right K L).trans hJ) (Finset.mem_biUnion.mpr ⟨x, hx, hj⟩)
  exact ⟨x, hx, hq x,
    (A.strictResidualTest_zeroExtend_iff (phaseOf (q x)) s a K _ _ hFx (U x)).mpr hxs⟩

/-- A single cutoff and a finite menu of witnesses cover a compact energy set. -/
theorem TrigTensor.finite_residual_panel_of_compact (A : TrigTensor) (a : ℝ) (K : ℕ)
    (W : Set ℝ) (hW : IsCompact W)
    (hpass : ∀ s ∈ W, ∃ (q : Phase) (F : Finset Index) (U : Index → Index → ℂ),
      (∀ i, |q i| ≤ 1/2) ∧ A.strictResidualTest q s a K F U) :
    ∃ J₀ ≥ K, ∃ (P : Finset W) (q : W → Phase) (U : W → Index → Index → ℂ),
      ∀ J ≥ J₀, ∀ s ∈ W, ∃ i ∈ P, (∀ j, |q i j| ≤ 1/2) ∧
        A.strictResidualTest (q i) s a K (modeCube J) (U i) :=
  finite_panel_for_phases id A a K W hW hpass

/-- The finite menu can use rational phases even when the supplied physical
phases are arbitrary real points of the closed Brillouin cube. -/
theorem TrigTensor.finite_rational_phase_panel_of_compact (A : TrigTensor) (a : ℝ) (K : ℕ)
    (W : Set ℝ) (hW : IsCompact W)
    (hpass : ∀ s ∈ W, ∃ (q : Phase) (F : Finset Index) (U : Index → Index → ℂ),
      (∀ i, |q i| ≤ 1/2) ∧ A.strictResidualTest q s a K F U) :
    ∃ J₀ ≥ K, ∃ (P : Finset W) (r : W → Fin 3 → ℚ) (U : W → Index → Index → ℂ),
      ∀ J ≥ J₀, ∀ s ∈ W, ∃ i ∈ P, (∀ j, |(r i j : ℝ)| ≤ 1/2) ∧
        A.strictResidualTest (fun j => (r i j : ℝ)) s a K (modeCube J) (U i) := by
  apply finite_panel_for_phases (fun (v : Fin 3 → ℚ) j => (v j : ℝ)) A a K W hW
  intro s hs
  obtain ⟨q, F, U, hq, hp⟩ := hpass s hs
  obtain ⟨r, hr, hp'⟩ := A.exists_rational_phase_strictResidualTest q s a K F U hq hp
  refine ⟨r, F, U, fun j => ?_, hp'⟩
  have h : ((|r j| : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hr j
  simpa using h

end PeriodicAcoustic
