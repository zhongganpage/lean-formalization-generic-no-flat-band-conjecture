import PeriodicAcoustic.Class43ShiftedSectors
import PeriodicAcoustic.PotentialAffineResolventCompactness
import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.UniformBoundedPotentialAxial
import PeriodicAcoustic.FibreResolvent
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! The transverse Rayleigh infimum is attained. The compact embedding
of the form domain gives a physical ground state on axial label zero. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace Topology ComplexConjugate

namespace PeriodicAcoustic.Class43

set_option maxHeartbeats 1200000 in
private theorem compact_ground_state
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : H →L[ℂ] H) (V : H →L[ℂ] K)
    (hPs : ∀ x y : H, inner ℂ (P x) y = inner ℂ x (P y)) (hVc : IsCompactOperator V)
    (hVnz : ∃ x, V x ≠ 0) {d : ℝ} (hd : 0 < d) (hP : ComplexCoercive P d) :
    ∃ (e : ℝ) (u : H), ‖V u‖ = 1 ∧ (∀ v : H, e * ‖V v‖^2 ≤ (inner ℂ v (P v)).re) ∧
      ∀ v : H, inner ℂ v (P u) = (e : ℂ) * inner ℂ (V v) (V u) := by
  let Q (x : H) := (inner ℂ x (P x)).re
  let U := {q : ℝ | ∃ x : H, ‖V x‖ = 1 ∧ Q x = q}
  let e := sInf U
  have hQ (x : H) : 0 ≤ Q x := (mul_nonneg hd.le (sq_nonneg _)).trans (hP x)
  have hQmul (c : ℝ) (x : H) : Q ((c : ℂ) • x) = c^2 * Q x := by
    unfold Q
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
    simp only [← Complex.ofReal_mul, Complex.re_ofReal_mul, pow_two]
  have hNorm (x : H) (hx : V x ≠ 0) : ‖V (((‖V x‖⁻¹ : ℝ) : ℂ) • x)‖ = 1 := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hU : U.Nonempty := by
    obtain ⟨x,hx⟩ := hVnz
    exact ⟨_,_,hNorm x hx,rfl⟩
  have hQnonneg : ∀ q ∈ U, 0 ≤ q := by
    rintro q ⟨x,_,hq⟩
    rw [← hq]
    exact hQ x
  have hUbb : BddBelow U := ⟨0,hQnonneg⟩
  have he₀ : 0 ≤ e := le_csInf hU hQnonneg
  have hLow (x : H) : e * ‖V x‖^2 ≤ Q x := by
    by_cases hx : V x = 0
    · simpa only [hx, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using hQ x
    · have h := csInf_le hUbb (show Q (((‖V x‖⁻¹ : ℝ) : ℂ) • x) ∈ U from ⟨_,hNorm x hx,rfl⟩)
      rw [hQmul, inv_pow, ← div_eq_inv_mul] at h
      exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp h
  let ε (n : ℕ) := 1 / ((n : ℝ)+1)
  have hNear (n : ℕ) : ∃ x, ‖V x‖ = 1 ∧ Q x < e+ε n := by
    have he : sInf U < e+ε n := lt_add_of_pos_right _ (by dsimp only [ε]; positivity)
    obtain ⟨t,⟨x,hx,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hU he
    exact ⟨x,hx,ht⟩
  choose x hx hxE using hNear
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hE : Tendsto (fun n => Q (x n)) atTop (𝓝 e) := by
    have hpos (n : ℕ) : 0 ≤ Q (x n)-e := sub_nonneg.mpr (by simpa only [hx n,one_pow,mul_one] using hLow (x n))
    have hub (n : ℕ) : Q (x n)-e ≤ ε n := by linarith only [hxE n]
    have h := (squeeze_zero hpos hub hε).add (tendsto_const_nhds (x := e))
    simpa only [sub_add_cancel, zero_add] using h
  let C := Real.sqrt ((e+1)/d)
  have hBall (n : ℕ) : x n ∈ Metric.closedBall (0 : H) C := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    apply (le_div_iff₀ hd).mpr
    have hεn : ε n ≤ 1 := (div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hc := hP (x n)
    change d*‖x n‖^2 ≤ Q (x n) at hc
    linarith only [hc,hxE n,hεn]
  obtain ⟨f,_,φ,hφ,hVlim⟩ := (hVc.isCompact_closure_image_closedBall C).tendsto_subseq
    (fun n => subset_closure ⟨x n,hBall n,rfl⟩)
  let w := x ∘ φ
  have hw (n : ℕ) : ‖V (w n)‖ = 1 := hx (φ n)
  have hQlim : Tendsto (fun n => Q (w n)) atTop (𝓝 e) := hE.comp hφ.tendsto_atTop
  have hVlim' : Tendsto (fun n => V (w n)) atTop (𝓝 f) := hVlim
  have hf : ‖f‖ = 1 := tendsto_nhds_unique hVlim'.norm (by simpa only [hw] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hf2 : ‖f+f‖ = 2 := by rw [← two_smul ℝ f, norm_smul, hf, mul_one]; norm_num
  have hPar (u v : H) : Q (u+v) + Q (u-v) = 2*Q u + 2*Q v := by
    simp only [Q, map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
    ring
  let b (p : ℕ × ℕ) := (2*Q (w p.1) + 2*Q (w p.2) -
    e * ‖V (w p.1)+V (w p.2)‖^2) / d
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n),fun _ h => h.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n),fun _ h => h.2⟩
  have hb : Tendsto b atTop (𝓝 0) := by
    have h₁ := (hVlim'.comp hfst).add (hVlim'.comp hsnd)
    have h₂ := ((hQlim.comp hfst).const_mul 2).add ((hQlim.comp hsnd).const_mul 2)
    have hz : (2*e+2*e-e*‖f+f‖^2)/d = 0 := by rw [hf2]; ring
    simpa only [b, Function.comp_apply, hz] using ((h₂.sub ((h₁.norm.pow 2).const_mul e)).div_const d)
  have hbound (p : ℕ × ℕ) : ‖w p.1-w p.2‖^2 ≤ b p := by
    apply (le_div_iff₀ hd).mpr
    have h := hLow (w p.1+w p.2)
    rw [map_add] at h
    have hc := hP (w p.1-w p.2)
    change d*‖w p.1-w p.2‖^2 ≤ Q (w p.1-w p.2) at hc
    linarith only [h,hc,hPar (w p.1) (w p.2)]
  have hdist := squeeze_zero (fun p => sq_nonneg _) hbound hb
  have hwc : CauchySeq w := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using hdist.sqrt
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hwc
  have hVun : ‖V u‖ = 1 := tendsto_nhds_unique ((V.continuous.tendsto u).comp hu).norm (by
    simpa only [Function.comp_apply, hw] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hQc : Continuous Q := by unfold Q; fun_prop
  have hQun : Q u = e := tendsto_nhds_unique ((hQc.tendsto u).comp hu) hQlim
  let M := V.adjoint.comp V
  let T := P - (e : ℂ) • M
  have hM (v z : H) : inner ℂ v (M z) = inner ℂ (V v) (V z) := V.adjoint_inner_right _ _
  have hT (v z : H) : inner ℂ v (T z) = inner ℂ v (P z) - (e : ℂ) * inner ℂ (V v) (V z) := by
    simp only [T, sub_apply, smul_apply, inner_sub_right, inner_smul_right, hM]
  have hTs : IsSelfAdjoint T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v z
    change inner ℂ (T v) z = inner ℂ v (T z)
    have hp := hPs v z
    rw [← inner_conj_symm (T v) z, hT, map_sub, map_mul, Complex.conj_ofReal,
      inner_conj_symm, inner_conj_symm, hp, hT]
  have hTre (z : H) : (inner ℂ z (T z)).re = Q z - e*‖V z‖^2 := by
    rw [hT, Complex.sub_re, Complex.re_ofReal_mul]
    exact congrArg (Q z - e * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hmin : IsMinOn T.reApplyInnerSelf (Metric.sphere 0 ‖u‖) u := by
    have hEq (z : H) : T.reApplyInnerSelf z = (inner ℂ z (T z)).re :=
      congrArg Complex.re (hTs.isSymmetric z z)
    apply isMinOn_iff.mpr
    intro v _
    rw [hEq, hEq, hTre, hTre, hQun, hVun, one_pow, mul_one, sub_self]
    exact sub_nonneg.mpr (hLow v)
  have hZero : T u = 0 := by
    have hEq : T.reApplyInnerSelf u = 0 := by
      have hh : (inner ℂ (T u) u).re = (inner ℂ u (T u)).re :=
        congrArg Complex.re (hTs.isSymmetric u u)
      change (inner ℂ (T u) u).re = 0
      rw [hh,hTre,hQun,hVun,one_pow,mul_one,sub_self]
    simpa [ContinuousLinearMap.rayleighQuotient, hEq] using
      hTs.eq_smul_self_of_isLocalExtrOn (Or.inl hmin.localize)
  refine ⟨e,u,hVun,hLow,fun v => ?_⟩
  have h := hT v u
  rw [hZero, inner_zero_right] at h
  exact sub_eq_zero.mp h.symm


attribute [local instance] circleHaarMeasureSpace

private def transverseZeroGraph : Submodule ℂ (formGraph 0) :=
  ((1 : formGraph 0 →L[ℂ] formGraph 0) - passiveMeanGraph {0} 0).ker

private instance : CompleteSpace transverseZeroGraph :=
  ((1 : formGraph 0 →L[ℂ] formGraph 0) - passiveMeanGraph {0} 0).isClosed_ker.completeSpace_coe
set_option maxHeartbeats 1600000 in
/-- On the full transverse Sobolev graph, the Rayleigh bottom is
attained and equals the lowest weak eigenvalue of the transverse
operator with the specified fraction of the axial slice potential. -/
theorem transverseRayleighBottom_attained_isLeast
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {δ : ℝ} (hδ : δ ≤ 1) (b : Fin 2 → ℝ) :
    let e := transverseRayleighBottom α G hα hα₀ δ b
    let W := ((1-δ : ℝ) : ℂ) • axialThresholdMultiplier hα hα₀
    e ∈ transverseRayleighValues α G hα hα₀ δ b ∧
      IsLeast {E : ℝ | PresentOnPassiveMean (stationaryField (fun _ => 0) G 0) W 1 {0}
        (linkedPhase b 0 0) E} e := by
  let k := linkedPhase b 0 0
  let A := stationaryField (fun _ => 1) G 0
  let A₀ := stationaryField (fun _ => 0) G 0
  have hAc := stationaryField_continuous (fun _ => 1) G 0 continuous_const hG
  let hA := continuous_boundedField hAc
  have hAs := stationaryField_symmetric (fun _ => 1) G 0 hGsym
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform hAc).mp
    (Class35.stationaryField_positive (fun _ => 1) G 0 (fun _ => zero_lt_one) hGpos)
  let W₀ := axialThresholdMultiplier hα hα₀
  let W := ((1-δ : ℝ) : ℂ) • W₀
  let W' := W + (1 : CellL2 →L[ℂ] CellL2)
  have hW₀s : IsSelfAdjoint W₀ := by
    unfold W₀ axialThresholdMultiplier
    apply potentialOperator_isSelfAdjoint
  have hW₀p (u : CellL2) : 0 ≤ (inner ℂ u (W₀ u)).re := by
    unfold W₀ axialThresholdMultiplier axialSliceThreshold
    rw [(potentialOperator_re_eq_weighted_integral _ _ u).2]
    apply integral_nonneg
    intro x
    have h := axialSliceThreshold_ge hα (a := 0) le_rfl hα₀ ((passiveSliceChart {0} x).2)
    rw [zero_mul] at h
    exact mul_nonneg h (sq_nonneg _)
  have hWre (u : CellL2) : (inner ℂ u (W' u)).re =
      (1-δ)*(inner ℂ u (W₀ u)).re+‖u‖^2 := by
    simp only [W', W, add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.re_ofReal_mul]
    exact congrArg ((1-δ)*(inner ℂ u (W₀ u)).re + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hWpos : ComplexCoercive W' 1 := by
    intro u
    rw [hWre,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hδ) (hW₀p u))
  have hWs : IsSelfAdjoint W' := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change inner ℂ (W' u) v = inner ℂ u (W' v)
    have hs : inner ℂ (W₀ u) v = inner ℂ u (W₀ v) := hW₀s.isSymmetric u v
    simp only [W',W,add_apply,smul_apply,one_apply_eq_self,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,hs]
  let B := formPencil A hA 0 k
  let P := B + fixedGraphPotential W'
  have hPb : IsSelfAdjoint B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (Inertia.formPencil_symmetric A hA hAs 0 k)
  have hP₂ : IsSelfAdjoint (fixedGraphPotential W') := hWs.adjoint_conj (formGraphValue 0)
  have hPs : IsSelfAdjoint P := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change inner ℂ (P u) v = inner ℂ u (P v)
    have h1 : inner ℂ (B u) v = inner ℂ u (B v) := hPb.isSymmetric u v
    have h2 : inner ℂ (fixedGraphPotential W' u) v = inner ℂ u (fixedGraphPotential W' v) :=
      hP₂.isSymmetric u v
    simp only [P,add_apply,inner_add_left,inner_add_right,h1,h2]
  have hPweak (v u : formGraph 0) :
      inner ℂ v (P u) = weakForm A (fibreChart k v) (fibreChart k u) +
        inner ℂ (formGraphValue 0 v) (W' (formGraphValue 0 u)) := by
    simp only [P,B,add_apply,inner_add_right,inner_formPencil_physical,Complex.ofReal_zero,
      zero_mul,sub_zero,inner_fixedGraphPotential,← chart_apply]
  let shift := formGraphShift 0 k
  let C := ‖(formGraphShift k 0).toContinuousLinearMap‖+1
  let d := min a 1 / C^2
  have hC : 0 < C := by dsimp only [C]; positivity
  have hd : 0 < d := div_pos (lt_min ha zero_lt_one) (sq_pos_of_pos hC)
  have hPco : ComplexCoercive P d := by
    intro u
    have h := (formGraphShift k 0).toContinuousLinearMap.le_opNorm (shift u)
    change ‖(formGraphShift k 0) (shift u)‖ ≤ _ at h
    rw [show (formGraphShift k 0) (shift u) = u from shift.symm_apply_apply _] at h
    have hn : ‖u‖ ≤ C*‖shift u‖ := h.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    have hs : ‖u‖^2 / C^2 ≤ ‖shift u‖^2 := (div_le_iff₀ (sq_pos_of_pos hC)).mpr (by
      simpa only [mul_pow, mul_comm (C^2)] using pow_le_pow_left₀ (norm_nonneg u) hn 2)
    have hq := axialBackgroundOperator_coercive A hA W' hell hWpos k (shift u)
    rw [inner_axialBackgroundOperator] at hq
    simp only [shift,formGraphValue_shift,← chart_apply] at hq
    rw [hPweak]
    calc
      d*‖u‖^2 = min a 1*(‖u‖^2/C^2) := by dsimp only [d]; ring
      _ ≤ min a 1*‖shift u‖^2 := mul_le_mul_of_nonneg_left hs (le_min ha.le zero_le_one)
      _ ≤ _ := hq
  let R := (1 : formGraph 0 →L[ℂ] formGraph 0) - passiveMeanGraph {0} 0
  let S := transverseZeroGraph
  have hS (u : formGraph 0) : u ∈ S ↔ passiveMeanGraph {0} 0 u = u := by
    rw [show u ∈ S ↔ R u = 0 from LinearMap.mem_ker, show R u = u-passiveMeanGraph {0} 0 u from rfl,
      sub_eq_zero, eq_comm]
  have hScoeff (u : formGraph 0) :
      u ∈ S ↔ ∀ n : Index, n 0 ≠ 0 → mFourierCoeff (formGraphValue 0 u) n = 0 := by
    have hp := passiveMeanL2_eq_self_iff {0} (formGraphValue 0 u)
    simp only [passiveMeanMode_axial_iff] at hp
    rw [← hp, ← passiveMeanGraph_value, hS]
    constructor
    · intro h
      rw [h]
    · intro h
      apply sub_eq_zero.mp
      apply formGraph_zero_of_value_zero 0
      rw [map_sub,h,sub_self]
  let VC : S →L[ℂ] CellL2 := (formGraphValue 0).comp S.subtypeL
  let PC : S →L[ℂ] S := S.orthogonalProjectionOnto.comp (P.comp S.subtypeL)
  have hVcompact : IsCompactOperator VC := isCompactOperator_formGraphValue.comp_clm S.subtypeL
  have hPS (v u : S) : inner ℂ v (PC u) = inner ℂ v.1 (P u.1) :=
    S.inner_orthogonalProjectionOnto_eq_of_mem_left v _
  have hPCs (v u : S) : inner ℂ (PC v) u = inner ℂ v (PC u) := by
    have hs : inner ℂ (P v.1) u.1 = inner ℂ v.1 (P u.1) := hPs.isSymmetric v.1 u.1
    rw [← inner_conj_symm (PC v) u,hPS,inner_conj_symm,hs,hPS]
  have hPCco : ComplexCoercive (H := S) PC d := fun u => by
    rw [hPS]
    exact hPco u.1
  have hVnz : ∃ u : S, VC u ≠ 0 := by
    let u := (formGraphEquiv 0).symm (modeVector 0 0)
    have h0 (n : Index) (hn : n 0 ≠ 0) : n ≠ 0 := fun h => hn (by rw [h]; rfl)
    have hu : u ∈ S := (hScoeff u).mpr fun n hn => by
      change mFourierCoeff (mFourierBasis (d := Fin 3) (0 : Index)) n = 0
      rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne (h0 n hn)]
    exact ⟨⟨u,hu⟩, mFourierBasis.orthonormal.ne_zero 0⟩
  obtain ⟨q,u,huMass,hLow,hEq⟩ := compact_ground_state (H := S) (K := CellL2) PC VC hPCs hVcompact hVnz hd hPCco
  let e := q-1
  let weak (v u : formGraph 0) := weakForm A₀ (fibreChart k v) (fibreChart k u) +
    inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u))
  have hForm (v u : S) : inner ℂ v (PC u) =
      weak v.1 u.1 + inner ℂ (VC v) (VC u) := by
    rw [hPS,hPweak,stationaryField_weakForm_axialZero_eq_transverse (fun _ => 1) G b 0
      ((hS v.1).mp v.property) ((hS u.1).mp u.property)]
    simp only [W',weak,add_apply,one_apply_eq_self,inner_add_right,VC,ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply,add_assoc]
    rfl
  have hNorm (u : S) : (inner ℂ (VC u) (VC u)).re = ‖VC u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hLower (v : S) : e*‖VC v‖^2 ≤ (weak v.1 v.1).re := by
    have h := hLow v
    rw [hForm,Complex.add_re,hNorm] at h
    dsimp only [e]
    linarith only [h]
  have hWeak (v : S) : weak v.1 u.1 = (e : ℂ)*inner ℂ (VC v) (VC u) := by
    have h := hEq v
    rw [hForm] at h
    simp only [e,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
    exact eq_sub_of_add_eq h
  have hWeakRe (v : formGraph 0) : (weak v v).re =
      (weakForm A₀ (fibreChart k v) (fibreChart k v)).re +
        (1-δ)*(inner ℂ (formGraphValue 0 v) (W₀ (formGraphValue 0 v))).re := by
    simp only [weak,W,smul_apply,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
  have hMem : e ∈ transverseRayleighValues α G hα hα₀ δ b := by
    have hNZ : VC u ≠ 0 := norm_ne_zero_iff.mp (huMass.trans_ne one_ne_zero)
    refine ⟨fibreChart k u.1, hNZ,?_,?_⟩
    · rw [chart_value]
      exact (hScoeff u.1).mp u.property
    · rw [chart_value, ← hWeakRe]
      change e = (weak u.1 u.1).re/‖VC u‖^2
      rw [hWeak,Complex.re_ofReal_mul,hNorm,huMass,one_pow,mul_one,div_one]
  have hAll : e ∈ lowerBounds (transverseRayleighValues α G hα hα₀ δ b) := by
    rintro _ ⟨w,hw,hwf,rfl⟩
    obtain ⟨v,rfl⟩ := (fibreChart k).surjective w
    rw [chart_value] at hw hwf
    have hv := (hScoeff v).mpr hwf
    apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw))).mpr
    rw [chart_value, ← hWeakRe]
    exact hLower ⟨v,hv⟩
  have hBottom : transverseRayleighBottom α G hα hα₀ δ b = e :=
    (csInf_le ⟨e,hAll⟩ hMem).antisymm (le_csInf ⟨e,hMem⟩ hAll)
  dsimp only
  rw [hBottom]
  refine ⟨hMem,⟨?_,?_⟩⟩
  · have hNZ : u.1 ≠ 0 := fun h => by
      have : VC u = 0 := by change formGraphValue 0 u.1 = 0; rw [h,map_zero]
      exact (norm_ne_zero_iff.mp (huMass.trans_ne one_ne_zero)) this
    refine ⟨u.1,hNZ,(hS u.1).mp u.property,fun v hv => ?_⟩
    have h := hWeak ⟨v,(hS v).mpr hv⟩
    change weak v u.1 = (e : ℂ) * inner ℂ (formGraphValue 0 v) (formGraphValue 0 u.1) at h
    simpa only [one_apply_eq_self] using h
  · rintro E ⟨v,hv,hvS,hvEq⟩
    have hvNZ : formGraphValue 0 v ≠ 0 := fun h => hv (formGraph_zero_of_value_zero 0 v h)
    let z : S := ⟨v,(hS v).mpr hvS⟩
    have h := hLower z
    have hvE : weak v v = (E : ℂ)*inner ℂ (VC z) (VC z) := by
      change weak v v = (E : ℂ) * inner ℂ (formGraphValue 0 v) (formGraphValue 0 v)
      simpa only [one_apply_eq_self] using hvEq v hvS
    change e * ‖VC z‖^2 ≤ (weak v v).re at h
    rw [hvE,Complex.re_ofReal_mul,hNorm] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hvNZ))


end PeriodicAcoustic.Class43

