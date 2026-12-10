import PeriodicAcoustic.Class37FiniteShellResonance
import PeriodicAcoustic.Class37CentralPanelGap

/-! At fixed constant transverse conductivity, one real phase preserves
a zero-label gap and avoids all edges between retained transverse shells
when the prescribed reciprocal shifts are sufficiently small. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

/-- The physical quasimomentum contributed by a reciprocal hop on an
axial edge. The unscaled displacement is q + j c. -/
def transverseEdgeDisplacement (c : TransversePhase) (j : ℤ) (q : TransverseIndex) :
    TransversePhase := fun k => (q k : ℝ)+(j : ℝ)*c k

/-- The ordinary Euclidean length of a transverse two-vector. -/
def transverseEdgeLength (w : TransversePhase) : ℝ :=
  Real.sqrt (w 0^2+w 1^2)

/-- Uniform bound for the union of a finite collection of shifted
overlap sets at one real phase. It holds for every energy and offsets. -/
theorem volume_finiteShellBadPhases_le_reciprocal
    {ι : Type*} [Fintype ι] (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {p e L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (s w : ι → TransversePhase)
    (hw : ∀ i, 0 < transverseQuadratic M (w i)) :
    volume (finiteShellBadPhases M p e L s w) ≤ ENNReal.ofReal
      ((4*L*Real.sqrt (2*L)/Real.sqrt M.det) *
        ∑ i, (Real.sqrt (transverseQuadratic M (w i)))⁻¹) := by
  classical
  let C := 4*L*Real.sqrt (2*L)/Real.sqrt M.det
  let r (i : ι) := Real.sqrt (transverseQuadratic M (w i))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr (i : ι) : 0 < r i := Real.sqrt_pos_of_pos (hw i)
  have hvol (i : ι) : volume (transversePeriodizedSet p (s i) (transverseShellPair M e L (w i))) ≤
      ENNReal.ofReal (C*(r i)⁻¹) := by
    refine (transversePeriodizedSet_volume_le hp (s i)
      (transverseShellPair_measurable M e L (w i))).trans ?_
    refine (volume_transverseShellPair_le M hMsym hM hdet e hL (w i) (hw i)).trans_eq ?_
    congr 1
    unfold C r
    rw [div_mul_eq_div_div,div_eq_mul_inv]
  unfold finiteShellBadPhases
  calc
    _ ≤ ∑ i, volume (transversePeriodizedSet p (s i) (transverseShellPair M e L (w i))) :=
      measure_iUnion_fintype_le volume _
    _ ≤ ∑ i, ENNReal.ofReal (C*(r i)⁻¹) := Finset.sum_le_sum fun i _ => hvol i
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hC (inv_nonneg.mpr (hr i).le)),
        Finset.mul_sum]

private theorem shiftedSector_momentum_add_edge
    (b c : TransversePhase) (r j : ℤ) (m q : TransverseIndex) :
    shiftedTransversePhase b c r + transverseLatticeShift (2*Real.pi) m +
        (2*Real.pi) • transverseEdgeDisplacement c j q =
      shiftedTransversePhase b c (r+j) + transverseLatticeShift (2*Real.pi) (m+q) := by
  funext k
  simp only [shiftedTransversePhase,transverseLatticeShift,transverseEdgeDisplacement,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add]
  ring

/-- An actual retained-label edge at offset r and displacement (j,q)
is a member of the periodized overlap set for that edge. -/
theorem mem_finiteShellBadPhases_of_shiftedEdge
    {ι : Type*} [Fintype ι] (M : Matrix (Fin 2) (Fin 2) ℝ) (e L : ℝ)
    (c : TransversePhase) (r j : ι → ℤ) (q : ι → TransverseIndex)
    {b : TransversePhase} (hb : b ∈ transversePhaseBox (2*Real.pi))
    (i : ι) (m : TransverseIndex)
    (hlo : m ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i)))
    (hhi : m+q i ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i+j i))) :
    b ∈ finiteShellBadPhases M (2*Real.pi) e L (fun i => (2*Real.pi*(r i : ℝ)) • c)
      (fun i => (2*Real.pi) • transverseEdgeDisplacement c (j i) (q i)) := by
  refine mem_iUnion.mpr ⟨i,hb,mem_iUnion.mpr ⟨m,?_⟩⟩
  have hbase : b+((2*Real.pi*(r i : ℝ)) • c+transverseLatticeShift (2*Real.pi) m) =
      shiftedTransversePhase b c (r i)+transverseLatticeShift (2*Real.pi) m := by
    rw [shiftedTransversePhase_eq_add_smul,add_assoc]
  let x := b+((2*Real.pi*(r i : ℝ)) • c+transverseLatticeShift (2*Real.pi) m)
  change |transverseQuadratic M x-e| ≤ L ∧
    |transverseQuadratic M (x + (2*Real.pi) • transverseEdgeDisplacement c (j i) (q i))-e| ≤ L
  dsimp only [x]
  rw [hbase,shiftedSector_momentum_add_edge]
  exact ⟨hlo,hhi⟩

private theorem zeroShell_omission_of_good_phase
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hpos : ∀ z, 0 ≤ transverseQuadratic M z) {e g : ℝ} (hg : 0 < g)
    {b : TransversePhase} (hb : b ∈ transversePhaseBox (2*Real.pi))
    (hgood : b ∉ transversePeriodizedSet (2*Real.pi) 0 (transverseEnergyShell M e (2*g))) :
    ∀ F ∈ Icc (e-g) (e+g), ¬ TransverseWeakPresent (fun _ => M) b F := by
  intro F hF hPresent
  obtain ⟨m,hm⟩ := (constant_transversePresent_iff M hMsym hpos b F).mp
    ((transversePresent_iff_transverseWeakPresent (fun _ => M) (fun _ _ => continuous_const) b F).mpr hPresent)
  apply hgood
  refine ⟨hb,mem_iUnion.mpr ⟨m,?_⟩⟩
  change |transverseQuadratic M (b+(0+transverseLatticeShift (2*Real.pi) m))-e| < 2*g
  rw [zero_add,hm]
  exact abs_lt.mpr ⟨by linarith only [hF.1,hg],by linarith only [hF.2,hg]⟩

/-- The simultaneous phase panel with a quantitative overlap budget
in the actual constant transverse quadratic norm. -/
theorem exists_constantTransverse_phasePanel_of_budget
    {ι : Type*} [Fintype ι] (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    (hpos : ∀ z, 0 ≤ transverseQuadratic M z)
    {e L g : ℝ} (hL : 0 ≤ L) (hg : 0 < g)
    (c : TransversePhase) (r j : ι → ℤ) (q : ι → TransverseIndex)
    (hw : ∀ i, 0 < transverseQuadratic M ((2*Real.pi) • transverseEdgeDisplacement c (j i) (q i)))
    (hBudget : 2*Real.pi*(2*g)/Real.sqrt M.det +
      (4*L*Real.sqrt (2*L)/Real.sqrt M.det) *
        (∑ i, (Real.sqrt
          (transverseQuadratic M ((2*Real.pi) • transverseEdgeDisplacement c (j i) (q i))))⁻¹) <
      (2*Real.pi)^2) :
    ∃ b ∈ transversePhaseBox (2*Real.pi),
      (∀ F ∈ Icc (e-g) (e+g), ¬ TransverseWeakPresent (fun _ => M) b F) ∧
      ∀ i m, m ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i)) →
        m+q i ∉ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i+j i)) := by
  let p : ℝ := 2*Real.pi
  let B₀ := transversePeriodizedSet p 0 (transverseEnergyShell M e (2*g))
  let B₁ := finiteShellBadPhases M p e L (fun i => (p*(r i : ℝ)) • c)
    (fun i => p • transverseEdgeDisplacement c (j i) (q i))
  have hp : 0 < p := by dsimp [p]; positivity
  have hB₀ := volume_periodized_transverseEnergyShell_le M hMsym hM hdet hp 0 e
    (by positivity : 0 ≤ 2*g)
  have hB₁ := volume_finiteShellBadPhases_le_reciprocal M hMsym hM hdet hp hL
    (fun i => (p*(r i : ℝ)) • c) (fun i => p • transverseEdgeDisplacement c (j i) (q i)) hw (e := e)
  have hsmall : volume (B₀ ∪ B₁) < volume (transversePhaseBox p) := by
    rw [transversePhaseBox_volume hp.le]
    refine ((measure_union_le B₀ B₁).trans (add_le_add hB₀ hB₁)).trans_lt ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hp)).mpr hBudget
  obtain ⟨b,hb,havoid⟩ := not_subset.mp (fun h => hsmall.not_ge (measure_mono h))
  refine ⟨b,hb,zeroShell_omission_of_good_phase M hMsym hpos hg hb (fun h => havoid (Or.inl h)),?_⟩
  intro i m hm hn
  exact havoid (Or.inr (mem_finiteShellBadPhases_of_shiftedEdge M e L c r j q hb i m hm hn))

/-- A nonzero displacement has positive Euclidean length. -/
theorem transverseEdgeLength_pos_iff {w : TransversePhase} : 0 < transverseEdgeLength w ↔ w ≠ 0 := by
  rw [transverseEdgeLength,Real.sqrt_pos]
  refine ⟨?_,?_⟩
  · intro hw hzero
    subst w
    simp at hw
  · intro h
    by_contra! hw
    have h₀ : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
    have h₁ : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
    apply h
    funext k
    fin_cases k <;> assumption

theorem scaled_displacement_sqrt_quadratic_lower
    (M : Matrix (Fin 2) (Fin 2) ℝ) {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (w : TransversePhase) :
    p*Real.sqrt a*transverseEdgeLength w ≤ Real.sqrt (transverseQuadratic M (p • w)) := by
  have hsq : 0 ≤ w 0^2+w 1^2 := by positivity
  have hQ := hell (p • w)
  have hQ₀ : 0 ≤ transverseQuadratic M (p • w) := (by positivity : 0 ≤ a*((p • w) 0^2+(p • w) 1^2)).trans hQ
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg a)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hQ₀,mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hsq]
  calc
    _ = a*((p • w) 0^2+(p • w) 1^2) := by simp only [Pi.smul_apply,smul_eq_mul]; ring
    _ ≤ _ := hQ

/-- Strictly positive zero-channel clearance gives the corresponding
physical weak inverse estimate on the zero axial label. -/
theorem constantTransverse_centralReferenceWeakGap_zero_of_omitted
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (b c : TransversePhase) (E : ℝ) {g : ℝ} (hg : 0 < g)
    (homit : ∀ F ∈ Icc (E-g) (E+g), ¬ TransverseWeakPresent (fun _ => M) b F) :
    CentralReferenceWeakGap (fun _ => M) (fun _ _ => continuous_const) 0 b c E g := by
  refine centralReferenceWeakGap_of_transverse_omission (fun _ => M) (fun _ _ => continuous_const)
    (fun _ => hMsym) (constantTransverse_pointwisePositive M ha hell) 0 b c E hg
    (transverseReferenceBounded (fun _ => M) (fun _ _ => continuous_const) c) (fun r hr F hF => ?_)
  obtain rfl : r = 0 := by
    have hh := Finset.mem_Icc.mp hr
    simpa using le_antisymm hh.2 hh.1
  simpa only [shiftedTransversePhase_eq_add_smul,Int.cast_zero,mul_zero,zero_smul,add_zero] using homit F hF

/-- Source reciprocal-sum criterion in the ordinary Euclidean length of
q+jc. The two positive thresholds depend on G, its floor and the shell
width, and work at every E and every finite collection of axial edges. -/
theorem exists_constantTransverse_shiftedPhasePanel_uniform_gap
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    ∃ g > 0, ∀ L : ℝ, 0 ≤ L → ∃ δ > 0,
      ∀ {ι : Type*} [Fintype ι] (e : ℝ) (c : TransversePhase)
        (r j : ι → ℤ) (q : ι → TransverseIndex),
      (∀ i, transverseEdgeDisplacement c (j i) (q i) ≠ 0) →
      (∑ i, (transverseEdgeLength (transverseEdgeDisplacement c (j i) (q i)))⁻¹) ≤ δ →
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap (fun _ => M) (fun _ _ => continuous_const) 0 b c e g ∧
        ∀ i m, m ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i)) →
          m+q i ∉ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i+j i)) := by
  let p : ℝ := 2*Real.pi
  obtain ⟨hM,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos M hMsym ha hell
  have hp : 0 < p := by dsimp [p]; positivity
  have hd : 0 < Real.sqrt M.det := Real.sqrt_pos_of_pos hdet
  let g := p*Real.sqrt M.det/16
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨g,hg,fun L hL => ?_⟩
  let C := 4*L*Real.sqrt (2*L)/Real.sqrt M.det
  let K := C/(p*Real.sqrt a)
  let δ := p^2/(4*(K+1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro ι _ e c r j q hn hs
  let v (i : ι) := transverseEdgeDisplacement c (j i) (q i)
  have hpA : 0 < p*Real.sqrt a := by positivity
  have hlen (i : ι) : 0 < transverseEdgeLength (v i) := transverseEdgeLength_pos_iff.mpr (hn i)
  have hsqrt (i : ι) := scaled_displacement_sqrt_quadratic_lower M ha hp hell (v i)
  have hqpos (i : ι) : 0 < transverseQuadratic M (p • v i) :=
    Real.sqrt_pos.mp ((mul_pos hpA (hlen i)).trans_le (hsqrt i))
  have hbnd :
      C*(∑ i, (Real.sqrt (transverseQuadratic M (p • v i)))⁻¹) ≤
        K*(∑ i, (transverseEdgeLength (v i))⁻¹) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hInv := inv_anti₀ (mul_pos hpA (hlen i)) (hsqrt i)
    calc
      _ ≤ C*(p*Real.sqrt a*transverseEdgeLength (v i))⁻¹ := mul_le_mul_of_nonneg_left hInv hC
      _ = _ := by
        change C*(p*Real.sqrt a*transverseEdgeLength (v i))⁻¹ =
          C/(p*Real.sqrt a)*(transverseEdgeLength (v i))⁻¹
        field_simp [(hlen i).ne',hp.ne',(Real.sqrt_pos_of_pos ha).ne']
  have hshell : C*(∑ i, (Real.sqrt (transverseQuadratic M (p • v i)))⁻¹) < p^2/4 := by
    refine (hbnd.trans (mul_le_mul_of_nonneg_left hs hK)).trans_lt ?_
    have hK₁ : 0 < K+1 := by positivity
    change K*(p^2/(4*(K+1))) < p^2/4
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(K+1))).mpr
    nlinarith only [sq_pos_of_pos hp]
  have hzero : p*(2*g)/Real.sqrt M.det = p^2/8 := by
    dsimp [g]
    field_simp
    ring
  have hBudget : p*(2*g)/Real.sqrt M.det +
      C*(∑ i, (Real.sqrt (transverseQuadratic M (p • v i)))⁻¹) < p^2 := by
    rw [hzero]
    nlinarith only [hshell,sq_pos_of_pos hp]
  have hMnonneg (z : TransversePhase) : 0 ≤ transverseQuadratic M z :=
    (by positivity : 0 ≤ a*(z 0^2+z 1^2)).trans (hell z)
  obtain ⟨b,hb,homit,hEdges⟩ := exists_constantTransverse_phasePanel_of_budget M hMsym hM hdet hMnonneg
    hL hg c r j q hqpos hBudget
  exact ⟨b,hb,constantTransverse_centralReferenceWeakGap_zero_of_omitted M hMsym ha hell b c e hg homit,hEdges⟩

/-- Fixed-width version of the simultaneous shifted panel. -/
theorem exists_constantTransverse_shiftedPhasePanel
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    ∃ g > 0, ∃ δ > 0,
      ∀ {ι : Type*} [Fintype ι] (e : ℝ) (c : TransversePhase)
        (r j : ι → ℤ) (q : ι → TransverseIndex),
      (∀ i, transverseEdgeDisplacement c (j i) (q i) ≠ 0) →
      (∑ i, (transverseEdgeLength (transverseEdgeDisplacement c (j i) (q i)))⁻¹) ≤ δ →
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap (fun _ => M) (fun _ _ => continuous_const) 0 b c e g ∧
        ∀ i m, m ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i)) →
          m+q i ∉ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (r i+j i)) := by
  obtain ⟨g,hg,h⟩ := exists_constantTransverse_shiftedPhasePanel_uniform_gap M hMsym ha hell
  obtain ⟨δ,hδ,hPanel⟩ := h L hL
  exact ⟨g,hg,δ,hδ,hPanel⟩

/-- The bridge from -1 to +1 is the source degree-two shift q+2c. -/
theorem exists_constantTransverse_degreeTwo_phasePanel_uniform_gap
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    ∃ g > 0, ∀ L : ℝ, 0 ≤ L → ∃ δ > 0, ∀ (e : ℝ) (c : TransversePhase) (J : Finset TransverseIndex),
      (∀ q ∈ J, transverseEdgeDisplacement c 2 q ≠ 0) →
      (∑ q ∈ J, (transverseEdgeLength (transverseEdgeDisplacement c 2 q))⁻¹) ≤ δ →
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap (fun _ => M) (fun _ _ => continuous_const) 0 b c e g ∧
        ∀ q ∈ J, ∀ m n,
          m ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (-1)) →
          n ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c 1) →
          n-m ≠ q := by
  obtain ⟨g,hg,h⟩ := exists_constantTransverse_shiftedPhasePanel_uniform_gap M hMsym ha hell
  refine ⟨g,hg,fun L hL => ?_⟩
  obtain ⟨δ,hδ,h⟩ := h L hL
  refine ⟨δ,hδ,fun e c J hn hs => ?_⟩
  obtain ⟨b,hb,hC,hEdges⟩ := h e c (fun _ : J => -1) (fun _ => 2) (fun q => q.1)
    (fun q => hn q.1 q.2) ((J.sum_coe_sort (fun q => (transverseEdgeLength (transverseEdgeDisplacement c 2 q))⁻¹)).le.trans hs)
  refine ⟨b,hb,hC,fun q hq m n hm hh heq => ?_⟩
  have hmn : m+q = n := by rw [← heq]; abel
  exact hEdges ⟨q,hq⟩ m hm (by simpa only [hmn,show (-1 : ℤ)+2 = 1 by decide] using hh)

/-- Fixed-width version for the source degree-two bridge. -/
theorem exists_constantTransverse_degreeTwo_phasePanel
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    ∃ g > 0, ∃ δ > 0, ∀ (e : ℝ) (c : TransversePhase) (J : Finset TransverseIndex),
      (∀ q ∈ J, transverseEdgeDisplacement c 2 q ≠ 0) →
      (∑ q ∈ J, (transverseEdgeLength (transverseEdgeDisplacement c 2 q))⁻¹) ≤ δ →
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap (fun _ => M) (fun _ _ => continuous_const) 0 b c e g ∧
        ∀ q ∈ J, ∀ m n,
          m ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c (-1)) →
          n ∈ freeTransverseShell M (2*Real.pi) e L (shiftedTransversePhase b c 1) →
          n-m ≠ q := by
  obtain ⟨g,hg,h⟩ := exists_constantTransverse_degreeTwo_phasePanel_uniform_gap M hMsym ha hell
  obtain ⟨δ,hδ,hPanel⟩ := h L hL
  exact ⟨g,hg,δ,hδ,hPanel⟩

end PeriodicAcoustic.Class38

