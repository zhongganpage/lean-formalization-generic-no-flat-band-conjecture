import PeriodicAcoustic.Class38ConstantBridgeShell

/-! Exact Fourier shell compression for finitely many ordered axial
edges and arbitrary signed integer hops at constant transverse conductivity. -/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The transverse Fourier component of a physical label. -/
def finiteHopTransverseIndex (n : Index) : TransverseIndex := fun j => n j.succ

/-- Retain each specified axial label and its free transverse shell. -/
def constantFiniteHopShell (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) : Set Index :=
  {n | n 0 ∈ rows ∧ finiteHopTransverseIndex n ∈
    freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c (n 0))}

/-- Orthogonal projection onto the finite collection of retained rows. -/
def constantFiniteHopShellProjection (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection (fun n => if n ∈ constantFiniteHopShell G E L b c rows then 1 else 0) 1

theorem constantFiniteHopShellProjection_coeff (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (constantFiniteHopShellProjection G E L b c rows f) n =
      if n ∈ constantFiniteHopShell G E L b c rows then mFourierCoeff f n else 0 := by
  rw [constantFiniteHopShellProjection,labelL2Projection_coeff]
  split_ifs <;> simp_all

theorem constantFiniteHopShellProjection_adjoint (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) :
    (constantFiniteHopShellProjection G E L b c rows).adjoint =
      constantFiniteHopShellProjection G E L b c rows := by
  unfold constantFiniteHopShellProjection labelL2Projection
  exact isSelfAdjoint_starProjection _

theorem constantFiniteHopShellProjection_norm_le (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) :
    ‖constantFiniteHopShellProjection G E L b c rows‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul,← (mFourierBasis (d := Fin 3)).repr.norm_map (constantFiniteHopShellProjection G E L b c rows f),
    ← (mFourierBasis (d := Fin 3)).repr.norm_map f]
  apply lp.norm_mono (by norm_num)
  intro n
  rw [mFourierBasis_repr,mFourierBasis_repr,constantFiniteHopShellProjection_coeff]
  split_ifs <;> simp

theorem constantFiniteHopShellProjection_commutes_axial
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) (r : ℤ) (f : CellL2) :
    axialL2Projection r (constantFiniteHopShellProjection G E L b c rows f) =
      constantFiniteHopShellProjection G E L b c rows (axialL2Projection r f) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff,constantFiniteHopShellProjection_coeff]
  split_ifs <;> rfl

/-- Any row mask containing the retained rows acts as the identity on
their shell projection. -/
theorem constantFiniteHopShellProjection_rowMask_comp
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) (P : CellL2 →L[ℂ] CellL2)
    (hP : ∀ f n, mFourierCoeff (P f) n = if n 0 ∈ rows then mFourierCoeff f n else 0) :
    P.comp (constantFiniteHopShellProjection G E L b c rows) =
      constantFiniteHopShellProjection G E L b c rows := by
  ext f : 1
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [ContinuousLinearMap.comp_apply,mFourierBasis_repr,hP,constantFiniteHopShellProjection_coeff]
  by_cases hn : n ∈ constantFiniteHopShell G E L b c rows
  · simp [hn,hn.1]
  · simp [hn]

/-- The complement of the shell on a retained row has exactly the free
transverse tail Fourier coefficients. -/
theorem constantFiniteHopShellProjection_row_complement_coeff
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (rows : Finset ℤ) {r : ℤ} (hr : r ∈ rows)
    (f : CellL2) (n : Index) :
    mFourierCoeff (axialL2Projection r (f-constantFiniteHopShellProjection G E L b c rows f)) n =
      if n 0 = r ∧ finiteHopTransverseIndex n ∉
        freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r) then
        mFourierCoeff f n else 0 := by
  rw [axialL2Projection_coeff]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn,← coefficientCLM_apply,map_sub,coefficientCLM_apply,coefficientCLM_apply,
      constantFiniteHopShellProjection_coeff]
    by_cases hs : finiteHopTransverseIndex n ∈
      freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r)
    · have hh : n ∈ constantFiniteHopShell G E L b c rows := ⟨hn.symm ▸ hr,hn.symm ▸ hs⟩
      simp [hh,hn,hs]
    · have hh : n ∉ constantFiniteHopShell G E L b c rows := by
        intro he
        exact hs (hn ▸ he.2)
      simp [hh,hn,hs]
  · simp [hn]

/-- The actual multiplier entry from source row (r) to target row (t)
before the two scalar axial momenta are applied. -/
def finiteHopMultiplierEdge (α : Cell → ℝ) (hα : Continuous α) (r t : ℤ) :
    CellL2 →L[ℂ] CellL2 :=
  (axialL2Projection t).comp ((axialProfileMultiplier α hα).comp (axialL2Projection r))

/-- If a hop does not join the free shells, its actual convolution
coefficient vanishes between their endpoint labels. -/
theorem constantFiniteHop_edgeCoeff_eq_zero
    (α : Cell → ℝ) (hα : Continuous α)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b c : TransversePhase)
    (r t : ℤ) (F : Finset TransverseIndex)
    (hαF : ∀ q ∉ F, mFourierCoeff (fun y => axialSliceFourierCoeff α y (t-r)) q = 0)
    (havoid : ∀ q ∈ F, ∀ m,
      m ∈ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r) →
      m+q ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c t))
    {m n : Index} (hm : m 0 = r) (hn : n 0 = t)
    (hms : finiteHopTransverseIndex m ∈
      freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r))
    (hns : finiteHopTransverseIndex n ∈
      freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c t)) :
    axialProfileCoeff α (n-m) = 0 := by
  let q := finiteHopTransverseIndex n-finiteHopTransverseIndex m
  have he : n-m = Fin.cases (t-r) q := by
    funext j
    refine Fin.cases ?_ (fun j => rfl) j
    change n 0-m 0 = t-r
    rw [hn,hm]
  have hq : q ∉ F := by
    intro hF
    apply havoid q hF (finiteHopTransverseIndex m) hms
    have heq : finiteHopTransverseIndex m+q = finiteHopTransverseIndex n := by dsimp [q]; abel
    exact heq.symm ▸ hns
  rw [he,← mFourierCoeff_axialSliceFourierCoeff α hα]
  exact hαF q hq

/-- Every avoided signed axial edge is exactly zero after compressing
to the retained physical shells. -/
theorem constantFiniteHop_shellCompression_edge_eq_zero
    (α : Cell → ℝ) (hα : Continuous α)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b c : TransversePhase)
    (rows : Finset ℤ) (r t : ℤ) (F : Finset TransverseIndex)
    (hαF : ∀ q ∉ F, mFourierCoeff (fun y => axialSliceFourierCoeff α y (t-r)) q = 0)
    (havoid : ∀ q ∈ F, ∀ m,
      m ∈ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r) →
      m+q ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c t)) :
    let χ := constantFiniteHopShellProjection G E L b c rows
    χ.comp ((finiteHopMultiplierEdge α hα r t).comp χ) = 0 := by
  let χ := constantFiniteHopShellProjection G E L b c rows
  let B := constantFiniteHopShell G E L b c rows
  ext f : 1
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [ContinuousLinearMap.comp_apply,zero_apply,mFourierBasis_repr,
    constantFiniteHopShellProjection_coeff]
  rw [← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases hn : n ∈ B
  · rw [ite_eq_left hn]
    simp only [finiteHopMultiplierEdge,ContinuousLinearMap.comp_apply,axialL2Projection_coeff]
    by_cases ht : n 0 = t
    · rw [ite_eq_left ht]
      have hns := hn.2
      rw [ht] at hns
      have hsum := axialMultiplier_coeff_hasSum α hα (axialL2Projection r (χ f)) n
      have hterm (m : Index) :
          mFourierCoeff (axialL2Projection r (χ f)) m*axialProfileCoeff α (n-m) = 0 := by
        rw [axialL2Projection_coeff,constantFiniteHopShellProjection_coeff]
        by_cases hm : m ∈ B
        · by_cases hr : m 0 = r
          · have hms := hm.2
            rw [hr] at hms
            rw [constantFiniteHop_edgeCoeff_eq_zero α hα G E L b c r t F hαF havoid hr ht hms hns,mul_zero]
          · simp [hr]
        · simp [show m ∉ constantFiniteHopShell G E L b c rows from hm]
      simpa only [hterm,tsum_zero] using hsum.tsum_eq.symm
    · exact ite_eq_right ht
  · exact ite_eq_right hn

/-- Endpoint pairs are ordered as source then target. Each transverse
frequency is counted once for every ordered edge using it. -/
def constantFiniteHopTransverseEdges (D : Finset (ℤ × ℤ))
    (F : ℤ → Finset TransverseIndex) : Finset (Σ _ : ℤ × ℤ, TransverseIndex) :=
  D.sigma (fun e => F (e.2-e.1))

/-- One phase avoids all retained hops in the source's Euclidean
reciprocal budget, and also has the independent zero-row gap. -/
theorem exists_constantFiniteHop_phasePanel_uniform_gap
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic G x) :
    ∃ g > 0, ∀ L : ℝ, 0 ≤ L → ∃ δ > 0,
      ∀ (E : ℝ) (c : TransversePhase) (D : Finset (ℤ × ℤ)) (F : ℤ → Finset TransverseIndex),
      (∀ e ∈ D, ∀ q ∈ F (e.2-e.1), transverseEdgeDisplacement c (e.2-e.1) q ≠ 0) →
      (∑ i ∈ constantFiniteHopTransverseEdges D F,
        (transverseEdgeLength (transverseEdgeDisplacement c (i.1.2-i.1.1) i.2))⁻¹) ≤ δ →
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap (fun _ => G) (fun _ _ => continuous_const) 0 b c E g ∧
        ∀ e ∈ D, ∀ q ∈ F (e.2-e.1), ∀ m,
          m ∈ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c e.1) →
          m+q ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c e.2) := by
  obtain ⟨g,hg,hPanel⟩ := exists_constantTransverse_shiftedPhasePanel_uniform_gap G hGsym ha hell
  refine ⟨g,hg,fun L hL => ?_⟩
  obtain ⟨δ,hδ,hp⟩ := hPanel L hL
  refine ⟨δ,hδ,fun E c D F hn hs => ?_⟩
  let C := constantFiniteHopTransverseEdges D F
  have hn' (i : C) :
      transverseEdgeDisplacement c (i.1.1.2-i.1.1.1) i.1.2 ≠ 0 := by
    have hi := Finset.mem_sigma.mp i.2
    exact hn i.1.1 hi.1 i.1.2 hi.2
  have hs' : (∑ i : C,
      (transverseEdgeLength (transverseEdgeDisplacement c (i.1.1.2-i.1.1.1) i.1.2))⁻¹) ≤ δ := by
    exact (C.sum_coe_sort (fun i =>
      (transverseEdgeLength (transverseEdgeDisplacement c (i.1.2-i.1.1) i.2))⁻¹)).le.trans hs
  obtain ⟨b,hb,hcenter,havoid⟩ := hp E c
    (fun i : C => i.1.1.1) (fun i : C => i.1.1.2-i.1.1.1) (fun i : C => i.1.2) hn' hs'
  refine ⟨b,hb,hcenter,fun e he q hq m hm => ?_⟩
  let i : C := ⟨⟨e,q⟩,Finset.mem_sigma.mpr ⟨he,hq⟩⟩
  have heq : e.1+(e.2-e.1) = e.2 := by abel
  simpa only [i,heq] using havoid i m hm

/-- Any finite linear combination of avoided multiplier edges has zero
shell compression. The scalars can be the exact complex axial momenta. -/
theorem constantFiniteHop_shellCompression_sum_eq_zero
    (α : Cell → ℝ) (hα : Continuous α)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b c : TransversePhase)
    (rows : Finset ℤ) (D : Finset (ℤ × ℤ)) (F : ℤ → Finset TransverseIndex)
    (w : ℤ × ℤ → ℂ)
    (hαF : ∀ e ∈ D, ∀ q ∉ F (e.2-e.1), mFourierCoeff (fun y => axialSliceFourierCoeff α y (e.2-e.1)) q = 0)
    (havoid : ∀ e ∈ D, ∀ q ∈ F (e.2-e.1), ∀ m,
      m ∈ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c e.1) →
      m+q ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c e.2)) :
    let χ := constantFiniteHopShellProjection G E L b c rows
    χ.comp ((∑ e ∈ D, w e • finiteHopMultiplierEdge α hα e.1 e.2).comp χ) = 0 := by
  let χ := constantFiniteHopShellProjection G E L b c rows
  ext f : 1
  change χ ((∑ e ∈ D, w e • finiteHopMultiplierEdge α hα e.1 e.2) (χ f)) = 0
  simp only [sum_apply,smul_apply,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro e he
  have hz := constantFiniteHop_shellCompression_edge_eq_zero α hα G E L b c rows e.1 e.2
    (F (e.2-e.1)) (hαF e he) (havoid e he)
  have hx := congrArg (fun T : CellL2 →L[ℂ] CellL2 => T f) hz
  change χ (finiteHopMultiplierEdge α hα e.1 e.2 (χ f)) = 0 at hx
  rw [hx,smul_zero]

end PeriodicAcoustic.Class38

