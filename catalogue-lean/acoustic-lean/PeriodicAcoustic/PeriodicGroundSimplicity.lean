import PeriodicAcoustic.PeriodicGround
import PeriodicAcoustic.Class41CircleGaugedGluing
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.ODE.ExistUnique

/-! Simplicity of the normalized scalar periodic ground state. Cutting a ground state at two
nodes preserves its Rayleigh equality, so the cut state's weak equation forces continuous flux.
The incompatibility with a nonzero seam derivative excludes a ground-state node. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace Interval ComplexConjugate NNReal Topology

namespace PeriodicAcoustic.Remark066

open Class18 Class41 Class69
open private circleGroundPencil_selfAdjoint constCircle complex_re_inner_self_eq_sq shiftedGroundPotential
  from PeriodicAcoustic.PeriodicGround

attribute [local instance] circleHaarMeasureSpace

private theorem cutoff_fourier {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (U P : C(UnitAddCircle, ℂ)) (h0 : U 0 = 0) (hr : U (c : UnitAddCircle) = 0)
    (hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
      (Complex.I * P (t : UnitAddCircle)) t) (n : ℤ) :
    fourierCoeff (circleZeroLift 0 c (fun t : ℝ => P (t : UnitAddCircle))) n =
      (frozenCircleMomentumLabel n : ℂ) *
        fourierCoeff (circleZeroLift 0 c (fun t : ℝ => U (t : UnitAddCircle))) n := by
  have b := interval_shiftedMomentum_fourierBoundary (T := 1) hc.le 0 n
    (fun t : ℝ => U (t : UnitAddCircle)) (fun t : ℝ => P (t : UnitAddCircle))
    (U.continuous.comp (AddCircle.continuous_mk' 1)).continuousOn
    ((P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 c)
    (fun t _ => by simpa using hder t)
  dsimp only at b
  rw [hr, AddCircle.coe_zero, h0] at b
  simp only [div_one, add_zero, mul_zero, sub_zero] at b
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left Complex.I_ne_zero)
  simpa only [frozenCircleMomentumLabel, fourierCoeff, smul_eq_mul,
    circleZeroLift_weighted_integral (le_refl (0 : ℝ)) hc1.le hc.le] using hb

private def cutoffLp (c : ℝ) (F : C(UnitAddCircle, ℂ)) : AxialCircleL2 :=
  (circleZeroLift_memLp (a := 0) (c := c)
    (F.continuous.comp (AddCircle.continuous_mk' 1))
    (fun t : ℝ => F.norm_coe_le_norm (t : UnitAddCircle))).toLp _

private theorem cutoffLp_ae (c : ℝ) (F : C(UnitAddCircle, ℂ)) :
    ∀ᵐ z ∂AddCircle.haarAddCircle, cutoffLp c F z =
      circleZeroLift 0 c (fun t : ℝ => F (t : UnitAddCircle)) z :=
  (circleZeroLift_memLp (F.continuous.comp (AddCircle.continuous_mk' 1))
    (fun t : ℝ => F.norm_coe_le_norm (t : UnitAddCircle))).coeFn_toLp

private def cutoffGraph {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (U P : C(UnitAddCircle, ℂ)) (h0 : U 0 = 0) (hr : U (c : UnitAddCircle) = 0)
    (hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
      (Complex.I * P (t : UnitAddCircle)) t) : frozenCircleGraph :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then cutoffLp c U else cutoffLp c P),
    (mem_frozenCircleGraph _).mpr (by
      intro n
      change fourierCoeff (cutoffLp c P) n = _ * fourierCoeff (cutoffLp c U) n
      rw [fourierCoeff_congr_ae (cutoffLp_ae c P), fourierCoeff_congr_ae (cutoffLp_ae c U)]
      exact cutoff_fourier hc hc1 U P h0 hr hder n)⟩

private theorem weakGround_of_rayleigh_equality {a e : ℝ} (V : C(UnitAddCircle, ℝ))
    (hmin : ∀ z, e * ‖frozenCircleValue z‖^2 ≤ (inner ℂ z (circleGroundPencil a V z)).re)
    (u : frozenCircleGraph)
    (heq : (inner ℂ u (circleGroundPencil a V u)).re = e * ‖frozenCircleValue u‖^2) :
    ∀ v : frozenCircleGraph, inner ℂ v (circleGroundPencil a V u) =
      (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u) := by
  let T := circleGroundPencil a V - (e : ℂ) • (frozenCircleValue.adjoint.comp frozenCircleValue)
  have hT (v z : frozenCircleGraph) : inner ℂ v (T z) = inner ℂ v (circleGroundPencil a V z) -
      (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue z) := by
    simp only [T, sub_apply, smul_apply, inner_sub_right, ContinuousLinearMap.comp_apply]
    congr 1
    calc
      _ = (e : ℂ) * inner ℂ v (frozenCircleValue.adjoint (frozenCircleValue z)) :=
        inner_smul_right v _ (e : ℂ)
      _ = _ := congrArg ((e : ℂ) * ·) (frozenCircleValue.adjoint_inner_right v _)
  have hTs : IsSelfAdjoint T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v z
    have hp : inner ℂ (circleGroundPencil a V v) z =
        inner ℂ v (circleGroundPencil a V z) := (circleGroundPencil_selfAdjoint a V).isSymmetric v z
    change inner ℂ (T v) z = inner ℂ v (T z)
    rw [← inner_conj_symm (T v) z, hT, map_sub, map_mul, Complex.conj_ofReal,
      inner_conj_symm, inner_conj_symm, hp, hT]
  have hTre (z : frozenCircleGraph) : T.reApplyInnerSelf z =
      (inner ℂ z (circleGroundPencil a V z)).re - e * ‖frozenCircleValue z‖^2 := by
    change (inner ℂ (T z) z).re = _
    have hsym : inner ℂ (T z) z = inner ℂ z (T z) := hTs.isSymmetric z z
    rw [hsym, hT, Complex.sub_re, Complex.re_ofReal_mul, complex_re_inner_self_eq_sq]
  have hu0 : T.reApplyInnerSelf u = 0 := by rw [hTre, heq, sub_self]
  have hl : IsMinOn T.reApplyInnerSelf (Metric.sphere 0 ‖u‖) u := by
    apply isMinOn_iff.mpr
    intro v _
    rw [hu0, hTre]
    exact sub_nonneg.mpr (hmin v)
  have hzero : T u = 0 := by
    simpa [ContinuousLinearMap.rayleighQuotient, hu0] using
      hTs.eq_smul_self_of_isLocalExtrOn (Or.inl hl.localize)
  intro v
  have h := hT v u
  rw [hzero, inner_zero_right] at h
  exact sub_eq_zero.mp h.symm

private theorem cutoffLp_ae_ite (c : ℝ) (F : C(UnitAddCircle, ℂ)) :
    ∀ᵐ z ∂AddCircle.haarAddCircle,
      cutoffLp c F z = if (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ) ∈ Ioc 0 c then F z else 0 := by
  filter_upwards [cutoffLp_ae c F] with z hz
  rw [hz]
  change (Ioc 0 c).indicator (fun t : ℝ => F (t : UnitAddCircle))
      (AddCircle.equivIoc 1 0 z : ℝ) = _
  rw [Set.indicator_apply, AddCircle.coe_equivIoc]

private theorem cutoff_inner (c : ℝ) (W : C(UnitAddCircle, ℝ)) (F : C(UnitAddCircle, ℂ))
    (u : AxialCircleL2) (hu : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = u) :
    inner ℂ (cutoffLp c F) (axialCircleProfileMultiplier W u) =
      inner ℂ (cutoffLp c F) (axialCircleProfileMultiplier W (cutoffLp c F)) := by
  have hF := ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (𝕜 := ℂ) F
  rw [hu] at hF
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF, cutoffLp_ae_ite c F, axialCircleProfileMultiplier_ae W u,
    axialCircleProfileMultiplier_ae W (cutoffLp c F)] with z huz hz hw hwcut
  rw [huz] at hw
  rw [hw, hwcut, hz]
  split_ifs
  · rfl
  · simp

private theorem cutoff_inner_plain (c : ℝ) (F : C(UnitAddCircle, ℂ))
    (u : AxialCircleL2) (hu : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = u) :
    inner ℂ (cutoffLp c F) u = inner ℂ (cutoffLp c F) (cutoffLp c F) := by
  have hF := ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (𝕜 := ℂ) F
  rw [hu] at hF
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF, cutoffLp_ae_ite c F] with z huz hz
  rw [huz, hz]
  split_ifs
  · rfl
  · simp

private theorem cutoff_rayleigh_eq {a e c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (V : C(UnitAddCircle, ℝ)) (u : frozenCircleGraph)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) =
      (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u))
    (U P : C(UnitAddCircle, ℂ)) (h0 : U 0 = 0) (hr : U (c : UnitAddCircle) = 0)
    (hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
      (Complex.I * P (t : UnitAddCircle)) t)
    (hU : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = frozenCircleValue u)
    (hP : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P = frozenCircleMomentum u) :
    let w := cutoffGraph hc hc1 U P h0 hr hder
    (inner ℂ w (circleGroundPencil a V w)).re = e * ‖frozenCircleValue w‖^2 := by
  let w := cutoffGraph hc hc1 U P h0 hr hder
  have hVw : frozenCircleValue w = cutoffLp c U := rfl
  have hPw : frozenCircleMomentum w = cutoffLp c P := rfl
  have h := he w
  rw [circleGroundPencil_pairing, hVw, hPw, cutoff_inner_plain c P _ hP,
    cutoff_inner c V U _ hU, cutoff_inner_plain c U _ hU] at h
  change (inner ℂ w (circleGroundPencil a V w)).re = e * ‖frozenCircleValue w‖^2
  rw [circleGroundPencil_pairing, hVw, hPw, h, Complex.re_ofReal_mul,
    complex_re_inner_self_eq_sq]

private theorem cutoff_flux_jump {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hc1 : c < 1)
    (P Q : C(UnitAddCircle, ℂ)) (hQ : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ Q =
      (a : ℂ) • cutoffLp c P) : P 0 = 0 := by
  have hcontQ := Q.continuous.comp (AddCircle.continuous_mk' 1)
  have hcontP := P.continuous.comp (AddCircle.continuous_mk' 1)
  have hq := ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (𝕜 := ℂ) Q
  rw [hQ] at hq
  have hq' : ∀ᵐ z ∂(AddCircle.haarAddCircle : Measure UnitAddCircle),
      Q z = (a : ℂ) * circleZeroLift 0 c (fun t : ℝ => P (t : UnitAddCircle)) z := by
    filter_upwards [hq, Lp.coeFn_smul (a : ℂ) (cutoffLp c P), cutoffLp_ae c P] with z hz hs hp
    rw [← hz, hs, Pi.smul_apply, smul_eq_mul, hp]
  have hmp : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle))
      (volume.restrict (Ioc 0 1)) AddCircle.haarAddCircle := by
    simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hh := hmp.quasiMeasurePreserving.ae hq'
  have hinside : (fun t : ℝ => Q (t : UnitAddCircle)) =ᵐ[volume.restrict (Icc 0 c)]
      fun t : ℝ => (a : ℂ) * P (t : UnitAddCircle) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hc1.le) hh,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hm
    have hcell : t ∈ Ioc (0 : ℝ) (0 + 1) := by simp only [zero_add]; exact ⟨hm.1, hm.2.trans hc1.le⟩
    rw [ht, circleZeroLift, AddCircle.liftIoc_coe_apply hcell, indicator_of_mem hm]
  have houtside : (fun t : ℝ => Q (t : UnitAddCircle)) =ᵐ[volume.restrict (Ioc c 1)]
      fun _ : ℝ => (0 : ℂ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hc.le le_rfl) hh,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hm
    have hcell : t ∈ Ioc (0 : ℝ) (0 + 1) := by simp only [zero_add]; exact ⟨hc.trans hm.1, hm.2⟩
    rw [ht, circleZeroLift, AddCircle.liftIoc_coe_apply hcell,
      indicator_of_notMem (fun h : t ∈ Ioc 0 c => hm.1.not_ge h.2), mul_zero]
  have hstart := Measure.eqOn_Icc_of_ae_eq volume hc.ne hinside hcontQ.continuousOn
    (continuous_const.mul hcontP).continuousOn (show (0 : ℝ) ∈ Icc 0 c from ⟨le_rfl, hc.le⟩)
  have hend := Measure.eqOn_Ioc_of_ae_eq volume houtside hcontQ.continuousOn
    continuous_const.continuousOn (show (1 : ℝ) ∈ Ioc c 1 from ⟨hc1, le_rfl⟩)
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
  change Q ((1 : ℝ) : UnitAddCircle) = 0 at hend
  rw [h1] at hend
  change Q ((0 : ℝ) : UnitAddCircle) = (a : ℂ) * P ((0 : ℝ) : UnitAddCircle) at hstart
  rw [AddCircle.coe_zero, hend] at hstart
  exact (mul_eq_zero.mp hstart.symm).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')

theorem weakGround_no_nodal_cut {a e c : ℝ} (ha : 0 < a) (hc : 0 < c) (hc1 : c < 1)
    (V : C(UnitAddCircle, ℝ)) (u : frozenCircleGraph)
    (hmin : ∀ z, e * ‖frozenCircleValue z‖^2 ≤ (inner ℂ z (circleGroundPencil a V z)).re)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) =
      (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u))
    (U P : C(UnitAddCircle, ℂ)) (h0 : U 0 = 0) (hr : U (c : UnitAddCircle) = 0)
    (hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
      (Complex.I * P (t : UnitAddCircle)) t)
    (hU : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = frozenCircleValue u)
    (hP : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P = frozenCircleMomentum u) : P 0 = 0 := by
  let w := cutoffGraph hc hc1 U P h0 hr hder
  have heq := cutoff_rayleigh_eq hc hc1 V u he U P h0 hr hder hU hP
  let ww := groundEigen_toWeakScalarFlux a e V w (weakGround_of_rayleigh_equality V hmin w heq)
  obtain ⟨_, Q, _, hQ, _, _⟩ := ww.exists_continuous_system (fun _ => ha)
  exact cutoff_flux_jump ha hc hc1 P Q hQ


/-- Uniqueness of the two-component scalar system with real continuous periodic coefficients. -/
private theorem circleScalarSystem_unique (A B : C(UnitAddCircle, ℝ))
    (U P X Y : C(UnitAddCircle, ℂ))
    (hU : ∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
      ((A (t : UnitAddCircle) : ℂ) * P (t : UnitAddCircle)) t)
    (hP : ∀ t : ℝ, HasDerivAt (fun s : ℝ => P (s : UnitAddCircle))
      ((B (t : UnitAddCircle) : ℂ) * U (t : UnitAddCircle)) t)
    (hX : ∀ t : ℝ, HasDerivAt (fun s : ℝ => X (s : UnitAddCircle))
      ((A (t : UnitAddCircle) : ℂ) * Y (t : UnitAddCircle)) t)
    (hY : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Y (s : UnitAddCircle))
      ((B (t : UnitAddCircle) : ℂ) * X (t : UnitAddCircle)) t)
    (h0U : U 0 = X 0) (h0P : P 0 = Y 0) : U = X ∧ P = Y := by
  let k : ℝ≥0 := ⟨max ‖A‖ ‖B‖, (norm_nonneg A).trans (le_max_left _ _)⟩
  let field (t : ℝ) (z : ℂ × ℂ) :=
    ((A (t : UnitAddCircle) : ℂ) * z.2, (B (t : UnitAddCircle) : ℂ) * z.1)
  have hf (t : ℝ) : LipschitzWith k (field t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
    change max ‖(A (t : UnitAddCircle) : ℂ) * x.2 - (A (t : UnitAddCircle) : ℂ) * y.2‖
      ‖(B (t : UnitAddCircle) : ℂ) * x.1 - (B (t : UnitAddCircle) : ℂ) * y.1‖ ≤
      (k : ℝ) * ‖x - y‖
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    apply max_le
    · exact mul_le_mul ((A.norm_coe_le_norm _).trans (le_max_left _ _)) (norm_snd_le (x - y)) (norm_nonneg _) k.property
    · exact mul_le_mul ((B.norm_coe_le_norm _).trans (le_max_right _ _)) (norm_fst_le (x - y)) (norm_nonneg _) k.property
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => (U (s : UnitAddCircle), P (s : UnitAddCircle)))
      (field t (U (t : UnitAddCircle), P (t : UnitAddCircle))) t := (hU t).prodMk (hP t)
  have hd' (t : ℝ) : HasDerivAt (fun s : ℝ => (X (s : UnitAddCircle), Y (s : UnitAddCircle)))
      (field t (X (t : UnitAddCircle), Y (t : UnitAddCircle))) t := (hX t).prodMk (hY t)
  have hz := ODE_solution_unique_univ (s := fun _ : ℝ => (univ : Set (ℂ × ℂ)))
    (fun t => (hf t).lipschitzOnWith) (fun t => ⟨hd t, trivial⟩) (fun t => ⟨hd' t, trivial⟩)
    (t₀ := 0) (by simp only [AddCircle.coe_zero, h0U, h0P])
  constructor
  · ext z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg Prod.fst (congrFun hz t)
  · ext z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg Prod.snd (congrFun hz t)

private theorem exists_interior_zero_of_positive_seam_deriv (f : ℝ → ℝ) {p : ℝ}
    (hp : 0 < p) (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hder0 : HasDerivAt f p 0) (hder1 : HasDerivAt f p 1) :
    ∃ c ∈ Ioo (0 : ℝ) 1, f c = 0 := by
  have hright := (hder0.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (eventually_gt_nhds hp)
  have hleft := (hder1.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)).eventually
    (eventually_gt_nhds hp)
  have hhalf0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1/2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  have hhalf1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1/2 < t :=
    nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num))
  have hm0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hm1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨x, hx0, hxmid, hxslope⟩ := (hm0.and (hhalf0.and hright)).exists
  obtain ⟨y, hy1, hymid, hyslope⟩ := (hm1.and (hhalf1.and hleft)).exists
  have hx : 0 < f x := pos_of_slope_pos hx0 hxslope h0
  have hy : f y < 0 := neg_of_slope_pos hy1 hyslope h1
  have hxy : x ≤ y := hxmid.le.trans hymid.le
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hxy hf.continuousOn ⟨hy.le, hx.le⟩
  exact ⟨c, ⟨hx0.trans_le hc.1, hc.2.trans_lt hy1⟩, hfc⟩

private theorem weakGround_value_momentum {a e : ℝ} (ha : 0 < a) (V : C(UnitAddCircle, ℝ))
    (u : frozenCircleGraph)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) =
      (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u)) :
    ∃ U P : C(UnitAddCircle, ℂ),
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = frozenCircleValue u ∧
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P = frozenCircleMomentum u ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
        (Complex.I * P (t : UnitAddCircle)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => P (s : UnitAddCircle))
        (-Complex.I * (((V (t : UnitAddCircle) - e) / a : ℝ) : ℂ) * U (t : UnitAddCircle)) t) := by
  let w := groundEigen_toWeakScalarFlux a e V u he
  obtain ⟨U, Q, hU, hQ, hUd, hQd⟩ := w.exists_continuous_system (fun _ => ha)
  let P := (a : ℂ)⁻¹ • Q
  refine ⟨U, P, hU, ?_, ?_, ?_⟩
  · change ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ ((a : ℂ)⁻¹ • Q) = frozenCircleMomentum u
    rw [map_smul, hQ]
    change (a : ℂ)⁻¹ • ((a : ℂ) • frozenCircleMomentum u) = frozenCircleMomentum u
    exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne') _
  · intro t
    simpa [P, constCircle, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm] using hUd t
  · intro t
    have h := (hQd t).const_mul ((a : ℂ)⁻¹)
    have hscalar : (a : ℂ)⁻¹ * (Complex.I * (-(0 : ℂ) * Q (t : UnitAddCircle) -
        (shiftedGroundPotential V e (t : UnitAddCircle) : ℂ) * U (t : UnitAddCircle))) =
        -Complex.I * (((V (t : UnitAddCircle) - e) / a : ℝ) : ℂ) * U (t : UnitAddCircle) := by
      simp only [shiftedGroundPotential, constCircle, ContinuousMap.add_apply,
        ContinuousMap.const_apply, Complex.ofReal_add, Complex.ofReal_neg, neg_zero, zero_mul, zero_sub]
      push_cast
      ring
    change HasDerivAt (fun s : ℝ => (a : ℂ)⁻¹ * Q (s : UnitAddCircle)) _ t
    exact hscalar ▸ h

private theorem weakGround_nonzero_seam {a e : ℝ} (V : C(UnitAddCircle, ℝ))
    (ha : 0 < a) (u : frozenCircleGraph) (hu : u ≠ 0)
    (hmin : ∀ z, e * ‖frozenCircleValue z‖^2 ≤ (inner ℂ z (circleGroundPencil a V z)).re)
    (he : ∀ v, inner ℂ v (circleGroundPencil a V u) =
      (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u))
    (U P : C(UnitAddCircle, ℂ))
    (hU : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = frozenCircleValue u)
    (hP : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P = frozenCircleMomentum u)
    (hUd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
      (Complex.I * P (t : UnitAddCircle)) t)
    (hPd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => P (s : UnitAddCircle))
      (-Complex.I * (((V (t : UnitAddCircle) - e) / a : ℝ) : ℂ) * U (t : UnitAddCircle)) t) :
    U 0 ≠ 0 := by
  intro h0
  let Y := Complex.I • P
  let A := constCircle 1
  let B : C(UnitAddCircle, ℝ) := ⟨fun z => (V z - e) / a, (V.continuous.sub continuous_const).div_const a⟩
  have hU' (t : ℝ) : HasDerivAt (fun s : ℝ => U (s : UnitAddCircle))
      ((A (t : UnitAddCircle) : ℂ) * Y (t : UnitAddCircle)) t := by
    simpa [A, constCircle, Y, smul_eq_mul] using hUd t
  have hY' (t : ℝ) : HasDerivAt (fun s : ℝ => Y (s : UnitAddCircle))
      ((B (t : UnitAddCircle) : ℂ) * U (t : UnitAddCircle)) t := by
    simpa [Y, B, smul_eq_mul, ← mul_assoc, Complex.I_mul_I] using (hPd t).const_mul Complex.I
  have hYne : Y 0 ≠ 0 := by
    intro hY0
    have hd0 (t : ℝ) : HasDerivAt (fun s : ℝ => (0 : C(UnitAddCircle, ℂ)) (s : UnitAddCircle))
        ((A (t : UnitAddCircle) : ℂ) * (0 : C(UnitAddCircle, ℂ)) (t : UnitAddCircle)) t := by
      simpa only [ContinuousMap.zero_apply, mul_zero] using hasDerivAt_const t (0 : ℂ)
    have he0 (t : ℝ) : HasDerivAt (fun s : ℝ => (0 : C(UnitAddCircle, ℂ)) (s : UnitAddCircle))
        ((B (t : UnitAddCircle) : ℂ) * (0 : C(UnitAddCircle, ℂ)) (t : UnitAddCircle)) t := by
      simpa only [ContinuousMap.zero_apply, mul_zero] using hasDerivAt_const t (0 : ℂ)
    obtain ⟨hUz, hYz⟩ := circleScalarSystem_unique A B U Y 0 0 hU' hY' hd0 he0 h0 hY0
    have hPz : P = 0 := by
      apply ContinuousMap.ext
      intro z
      have hz : Complex.I * P z = 0 := by simpa [Y, smul_eq_mul] using DFunLike.congr_fun hYz z
      exact (mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
    rw [hUz, map_zero] at hU
    rw [hPz, map_zero] at hP
    apply hu
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hU.symm
    · exact hP.symm
  let α := conj (Y 0)
  let Ur := α • U
  let Yr := α • Y
  let Pr := α • P
  have hYco : Yr 0 = (Complex.normSq (Y 0) : ℂ) := by
    change conj (Y 0) * Y 0 = _
    rw [mul_comm, Complex.mul_conj]
  have hur0 : Ur 0 = 0 := by simp [Ur, h0]
  have hur (t : ℝ) : HasDerivAt (fun s : ℝ => Ur (s : UnitAddCircle))
      ((A (t : UnitAddCircle) : ℂ) * Yr (t : UnitAddCircle)) t := by
    simpa [Ur, Yr, smul_eq_mul, mul_left_comm] using (hU' t).const_mul α
  have hyr (t : ℝ) : HasDerivAt (fun s : ℝ => Yr (s : UnitAddCircle))
      ((B (t : UnitAddCircle) : ℂ) * Ur (t : UnitAddCircle)) t := by
    simpa [Ur, Yr, smul_eq_mul, mul_left_comm] using (hY' t).const_mul α
  let conjM (F : C(UnitAddCircle, ℂ)) : C(UnitAddCircle, ℂ) :=
    ⟨fun z => conj (F z), Complex.continuous_conj.comp F.continuous⟩
  have hUc (t : ℝ) : HasDerivAt (fun s : ℝ => conjM Ur (s : UnitAddCircle))
      ((A (t : UnitAddCircle) : ℂ) * conjM Yr (t : UnitAddCircle)) t := by
    simpa [conjM, map_mul, Complex.star_def] using (hur t).star
  have hYc (t : ℝ) : HasDerivAt (fun s : ℝ => conjM Yr (s : UnitAddCircle))
      ((B (t : UnitAddCircle) : ℂ) * conjM Ur (t : UnitAddCircle)) t := by
    simpa [conjM, map_mul, Complex.star_def] using (hyr t).star
  have hUrReal : conjM Ur = Ur := (circleScalarSystem_unique A B (conjM Ur) (conjM Yr) Ur Yr
    hUc hYc hur hyr (by simp [conjM, hur0]) (by simp [conjM, hYco])).1
  let f (t : ℝ) := (Ur (t : UnitAddCircle)).re
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
  have hf' (t : ℝ) : HasDerivAt f (Yr (t : UnitAddCircle)).re t := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hur t)
    simpa [f, A, constCircle, Function.comp_def] using! h
  have hf0 : f 0 = 0 := by simp [f, hur0]
  have hf1 : f 1 = 0 := by simp [f, h1, hur0]
  have hdp : 0 < (Yr 0).re := by rw [hYco, Complex.ofReal_re]; exact Complex.normSq_pos.mpr hYne
  obtain ⟨c, hc, hfc⟩ := exists_interior_zero_of_positive_seam_deriv f hdp
    (Complex.continuous_re.comp (Ur.continuous.comp (AddCircle.continuous_mk' 1)))
    hf0 hf1 (by simpa using hf' 0) (by simpa only [h1] using hf' 1)
  have hurc : Ur (c : UnitAddCircle) = 0 := by
    have hreal := Complex.conj_eq_iff_re.mp (DFunLike.congr_fun hUrReal (c : UnitAddCircle))
    simpa [f, hfc] using hreal.symm
  have hru : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ Ur = frozenCircleValue (α • u) := by
    simp [Ur, hU]
  have hrp : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ Pr = frozenCircleMomentum (α • u) := by
    simp [Pr, hP]
  have hrd (t : ℝ) : HasDerivAt (fun s : ℝ => Ur (s : UnitAddCircle))
      (Complex.I * Pr (t : UnitAddCircle)) t := by
    simpa [Ur, Pr, smul_eq_mul, mul_left_comm] using (hUd t).const_mul α
  have hre (v : frozenCircleGraph) : inner ℂ v (circleGroundPencil a V (α • u)) =
      (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue (α • u)) := by
    rw [map_smul, map_smul]
    calc
      _ = α * inner ℂ v (circleGroundPencil a V u) := inner_smul_right v _ α
      _ = _ := by rw [he, inner_smul_right, mul_left_comm]
  have hp0 := weakGround_no_nodal_cut ha hc.1 hc.2 V (α • u) hmin hre Ur Pr hur0 hurc hrd hru hrp
  have hYrz : Yr 0 = 0 := by
    change α * (Complex.I * P 0) = 0
    rw [mul_left_comm]
    exact mul_eq_zero.mpr (Or.inr hp0)
  exact (ne_of_gt hdp) (by simp [hYrz])

/-- The normalized periodic Rayleigh bottom has a one-dimensional weak eigenspace. -/
theorem normalizedCircleGroundEnergy_simple {a : ℝ} (ha : 0 < a) (V : C(UnitAddCircle, ℝ)) :
    let e := normalizedCircleGroundEnergy a V
    ∃ u : frozenCircleGraph, ‖frozenCircleValue u‖ = 1 ∧
      (∀ v, inner ℂ v (circleGroundPencil a V u) =
        (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u)) ∧
      (∀ w : frozenCircleGraph, (∀ v, inner ℂ v (circleGroundPencil a V w) =
        (e : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue w)) →
        ∃ z : ℂ, w = z • u) := by
  let e := normalizedCircleGroundEnergy a V
  obtain ⟨u, hu, hmin, he⟩ := normalizedCircleGroundEnergy_attained ha V
  have hu_ne : u ≠ 0 := by
    intro hz
    rw [hz, map_zero, norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨U, P, hU, hP, hUd, hPd⟩ := weakGround_value_momentum ha V u he
  have hu0 := weakGround_nonzero_seam V ha u hu_ne hmin he U P hU hP hUd hPd
  refine ⟨u, hu, he, ?_⟩
  intro v hv
  obtain ⟨X, Y, hX, hY, _, _⟩ := weakGround_value_momentum ha V v hv
  let z := X 0 / U 0
  let w := v - z • u
  have hw (x : frozenCircleGraph) : inner ℂ x (circleGroundPencil a V w) =
      (e : ℂ) * inner ℂ (frozenCircleValue x) (frozenCircleValue w) := by
    have hs : inner ℂ x (z • circleGroundPencil a V u) =
        z * inner ℂ x (circleGroundPencil a V u) := inner_smul_right x _ z
    simp only [w, map_sub, map_smul, inner_sub_right, hs, inner_smul_right, he, hv]
    dsimp only [e]
    ring
  obtain ⟨S, T, hS, hT, hSd, hTd⟩ := weakGround_value_momentum ha V w hw
  have hseam : S = X - z • U := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    simp [hS, hX, hU, w]
  have hszero : S 0 = 0 := by
    simp only [hseam, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      z, div_mul_cancel₀ _ hu0, sub_self]
  refine ⟨z, sub_eq_zero.mp ?_⟩
  by_contra hwz
  exact weakGround_nonzero_seam V ha w hwz hmin hw S T hS hT hSd hTd hszero


/-- All normalized ground eigenvectors have the same kinetic energy. -/
theorem normalizedCircleGroundEnergy_unique_kinetic {a : ℝ} (ha : 0 < a)
    (V : C(UnitAddCircle, ℝ)) (u w : frozenCircleGraph)
    (hu : ‖frozenCircleValue u‖ = 1) (hw : ‖frozenCircleValue w‖ = 1)
    (hue : ∀ v, inner ℂ v (circleGroundPencil a V u) =
      (normalizedCircleGroundEnergy a V : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue u))
    (hwe : ∀ v, inner ℂ v (circleGroundPencil a V w) =
      (normalizedCircleGroundEnergy a V : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue w)) :
    ‖frozenCircleMomentum w‖^2 = ‖frozenCircleMomentum u‖^2 := by
  obtain ⟨g, hg, _, hs⟩ := normalizedCircleGroundEnergy_simple ha V
  have aux (x : frozenCircleGraph) (hx : ‖frozenCircleValue x‖ = 1)
      (hxe : ∀ v, inner ℂ v (circleGroundPencil a V x) =
        (normalizedCircleGroundEnergy a V : ℂ) * inner ℂ (frozenCircleValue v) (frozenCircleValue x)) :
      ‖frozenCircleMomentum x‖^2 = ‖frozenCircleMomentum g‖^2 := by
    obtain ⟨z, rfl⟩ := hs x hxe
    rw [map_smul, norm_smul, hg, mul_one] at hx
    rw [map_smul, norm_smul, hx, one_mul]
  exact (aux w hw hwe).trans (aux u hu hue).symm


end PeriodicAcoustic.Remark066
