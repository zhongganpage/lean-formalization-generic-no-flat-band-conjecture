import PeriodicAcoustic.Class38FiniteConstantShell
import PeriodicAcoustic.Class38FiniteHopOperator
import Mathlib.NumberTheory.Real.Irrational

/-! Finite shell crossings of an irrational closed slope disappear at a
common phase beyond one energy threshold. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class43

/-- An irrational component prevents cancellation of an arbitrary
integer transverse hop against a nonzero axial lag. -/
theorem transverseEdgeDisplacement_ne_zero_of_irrational
    (c : TransversePhase) (hc : ∃ k : Fin 2, Irrational (c k))
    {j : ℤ} (hj : j ≠ 0) (q : TransverseIndex) :
    transverseEdgeDisplacement c j q ≠ 0 := by
  obtain ⟨k,hk⟩ := hc
  intro h
  have hq : (q k : ℝ) + (j : ℝ)*c k = 0 := congrFun h k
  apply hk.ne_rational (-q k) j
  apply (eq_div_iff (by exact_mod_cast hj : (j:ℝ) ≠ 0)).mpr
  push_cast
  linarith only [hq]

/-- At high energy simultaneously exclude all specified shifted free-shell
contacts and any additional set occupying at most half the phase square. -/
theorem eventually_exists_phase_shifted_edges_cleared
    {ι : Type*} [Fintype ι] (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i)
    {a L : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (hL : 0 ≤ L) (c : TransversePhase) (r j : ι → ℤ) (q : ι → TransverseIndex)
    (hn : ∀ i, transverseEdgeDisplacement c (j i) (q i) ≠ 0) :
    ∀ᶠ E : ℝ in atTop, ∀ B : Set TransversePhase,
      volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        ∀ i m, m ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c (r i)) →
          m+q i ∉ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c (r i+j i)) := by
  let p := 2*Real.pi
  let δ := p^2/2
  have hp : 0 < p := by dsimp only [p]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let w (i : ι) := p • transverseEdgeDisplacement c (j i) (q i)
  let s (i : ι) := (p*(r i : ℝ)) • c
  obtain ⟨hC,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos C hCsym ha hell
  have hw (i : ι) : 0 < transverseQuadratic C (w i) := by
    apply Real.sqrt_pos.mp
    have hh := scaled_displacement_sqrt_quadratic_lower C ha hp hell (transverseEdgeDisplacement c (j i) (q i))
    have hlen := transverseEdgeLength_pos_iff.mpr (hn i)
    exact (mul_pos (mul_pos hp (Real.sqrt_pos.2 ha)) hlen).trans_le hh
  have hres := eventually_volume_finiteShellBadPhases_lt C hCsym hC hdet hp hL w hw hδ
  filter_upwards [hres] with E hE
  intro B hB
  let U := finiteShellBadPhases C p E L s w
  have hsz : ENNReal.ofReal δ+ENNReal.ofReal δ = volume (transversePhaseBox p) := by
    rw [← ENNReal.ofReal_add hδ.le hδ.le,transversePhaseBox_volume hp.le]
    congr 1
    dsimp only [δ]
    ring
  have hbad : volume (B ∪ U) < volume (transversePhaseBox p) := by
    rw [← hsz]
    exact (measure_union_le B U).trans_lt (ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB) hB (hE s))
  obtain ⟨b,hb,hclear⟩ := not_subset.mp (fun h => hbad.not_ge (measure_mono h))
  refine ⟨b,hb,fun h => hclear (Or.inl h),?_⟩
  intro i m hm hn
  exact hclear (Or.inr (mem_finiteShellBadPhases_of_shiftedEdge C E L c r j q hb i m hm hn))

/-- All retained transverse modes on all finitely many non-diagonal axial
edges can be cleared using a single phase at high energy. -/
theorem eventually_exists_phase_irrational_finiteHop_clearing
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (hL : 0 ≤ L) (c : TransversePhase) (hc : ∃ k : Fin 2, Irrational (c k))
    (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) (F : ℤ → Finset TransverseIndex) :
    ∀ᶠ E : ℝ in atTop, ∀ B : Set TransversePhase,
      volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        ∀ e ∈ D, ∀ q ∈ F (e.2-e.1), ∀ m,
          m ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c e.1) →
          m+q ∉ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c e.2) := by
  let J := constantFiniteHopTransverseEdges D F
  let r (i : J) := i.1.1.1
  let j (i : J) := i.1.1.2-i.1.1.1
  let q (i : J) := i.1.2
  have hn (i : J) : transverseEdgeDisplacement c (j i) (q i) ≠ 0 :=
    transverseEdgeDisplacement_ne_zero_of_irrational c hc
      (sub_ne_zero.mpr (hD i.1.1 (Finset.mem_sigma.mp i.2).1).symm) (q i)
  have h := eventually_exists_phase_shifted_edges_cleared C hCsym ha hell hL c r j q hn
  filter_upwards [h] with E hE
  intro B hB
  obtain ⟨b,hb,hB',hclear⟩ := hE B hB
  refine ⟨b,hb,hB',fun e he q' hq' m hm => ?_⟩
  let i : J := ⟨⟨e,q'⟩,Finset.mem_sigma.mpr ⟨he,hq'⟩⟩
  have heq : e.1+(e.2-e.1) = e.2 := by abel
  simpa only [r,j,q,i,heq] using hclear i m hm

/-- The physical finite approximation has exactly zero compression at
the selected phase. No size or reciprocal bound on the finitely many
nonzero shifts is needed for this high-energy conclusion. -/
theorem eventually_exists_phase_irrational_finiteAxialBridge_compression_zero
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (hL : 0 ≤ L) (c : TransversePhase) (hc : ∃ k : Fin 2, Irrational (c k))
    (α : Cell → ℝ) (hα : Continuous α) (z : ℂ) (rows : Finset ℤ)
    (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) (F : ℤ → Finset TransverseIndex)
    (hF : ∀ e ∈ D, ∀ q ∉ F (e.2-e.1),
      mFourierCoeff (fun y => axialSliceFourierCoeff α y (e.2-e.1)) q = 0) :
    ∀ᶠ E : ℝ in atTop, ∀ B : Set TransversePhase,
      volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        let χ := constantFiniteHopShellProjection C E L b c rows
        χ.comp ((finiteAxialBridge α hα z D).comp χ) = 0 := by
  have h := eventually_exists_phase_irrational_finiteHop_clearing C hCsym ha hell hL c hc D hD F
  filter_upwards [h] with E hE
  intro B hB
  obtain ⟨b,hb,hB',hclear⟩ := hE B hB
  refine ⟨b,hb,hB',?_⟩
  exact constantFiniteHop_shellCompression_sum_eq_zero α hα C E L b c rows D F
    (fun e => axialHopMomentum z e.2 e.1) hF hclear

end PeriodicAcoustic.Class40
