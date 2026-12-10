import PeriodicAcoustic.R068FlatCoframeChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The dual of a smooth full-rank frame near a point admits a smooth
extension to the ambient coordinate plane. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Remark068

private def smoothReciprocal (δ t : ℝ) : ℝ :=
  t / (t^2 + expNegInvGlue (δ^2 - t^2))

private theorem smoothReciprocal_contDiff (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothReciprocal δ) := by
  have hD : ContDiff ℝ 1 (fun t : ℝ => t^2 + expNegInvGlue (δ^2 - t^2)) :=
    (contDiff_id.pow 2).add (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
  apply contDiff_id.div hD
  intro t
  apply ne_of_gt
  by_cases ht : t = 0
  · simp only [ht,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,zero_add]
    exact expNegInvGlue.pos_of_pos (by positivity)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (expNegInvGlue.nonneg _)

private theorem smoothReciprocal_eq_inv {δ t : ℝ} (h : δ^2 < t^2) :
    smoothReciprocal δ t = t⁻¹ := by
  have ht : t ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (not_lt_of_ge (sq_nonneg δ)) h
  rw [smoothReciprocal, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le),add_zero]
  field_simp [ht]

def frameDeterminant (V W : LocalPlane → LocalPlane) (x : LocalPlane) : ℝ :=
  (V x).1*(W x).2 - (V x).2*(W x).1

theorem frameDeterminant_ne_zero_of_spans (V W : LocalPlane → LocalPlane) (x : LocalPlane)
    (hSpan : ∀ u : LocalPlane, ∃ a b : ℝ, u = a • V x + b • W x) :
    frameDeterminant V W x ≠ 0 := by
  obtain ⟨a,b,he⟩ := hSpan (1,0)
  obtain ⟨c,d,hf⟩ := hSpan (0,1)
  have hDet (v w : LocalPlane) : (a•v+b•w).1*(c•v+d•w).2 -
      (a•v+b•w).2*(c•v+d•w).1 = (a*d-b*c)*(v.1*w.2-v.2*w.1) := by
    change (a*v.1+b*w.1)*(c*v.2+d*w.2)-(a*v.2+b*w.2)*(c*v.1+d*w.1) = _
    ring
  have h := hDet (V x) (W x)
  rw [← he,← hf] at h
  intro hn
  rw [frameDeterminant] at hn
  rw [hn,mul_zero] at h
  norm_num at h

/-- In a neighborhood where the determinant stays bounded away from zero,
Cramer's rule and the smooth extended reciprocal give the exact dual frame. -/
theorem exists_smooth_dual_coframe_near (V W : LocalPlane → LocalPlane)
    (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) (a : LocalPlane)
    (hDet : frameDeterminant V W a ≠ 0) :
    ∃ θ₁ θ₂ : LocalPlane → LocalPlane →L[ℝ] ℝ,
      ContDiff ℝ 1 θ₁ ∧ ContDiff ℝ 1 θ₂ ∧
      ∀ᶠ y in 𝓝 a, ((θ₁ y).prod (θ₂ y)) (V y) = (1,0) ∧
        ((θ₁ y).prod (θ₂ y)) (W y) = (0,1) := by
  let δ := |frameDeterminant V W a|/2
  have hδ : 0 < δ := div_pos (abs_pos.mpr hDet) (by norm_num)
  let d (x : LocalPlane) := frameDeterminant V W x
  have hd : ContDiff ℝ 1 d := by
    dsimp only [d,frameDeterminant]
    fun_prop
  let r (x : LocalPlane) := smoothReciprocal δ (d x)
  have hr : ContDiff ℝ 1 r := (smoothReciprocal_contDiff δ hδ).comp hd
  let e := ContinuousLinearMap.fst ℝ ℝ ℝ
  let f := ContinuousLinearMap.snd ℝ ℝ ℝ
  let θ₁ (y : LocalPlane) := ((W y).2 * r y) • e - ((W y).1 * r y) • f
  let θ₂ (y : LocalPlane) := ((V y).1 * r y) • f - ((V y).2 * r y) • e
  have hθ₁ : ContDiff ℝ 1 θ₁ := by dsimp only [θ₁]; fun_prop
  have hθ₂ : ContDiff ℝ 1 θ₂ := by dsimp only [θ₂]; fun_prop
  have hGap : δ^2 < d a^2 := by
    have hpos := sq_pos_of_ne_zero hDet
    dsimp only [δ,d]
    rw [div_pow,sq_abs]
    nlinarith
  have hN : ∀ᶠ y in 𝓝 a, δ^2 < d y^2 :=
    ((hd.pow 2).continuous.continuousAt) (Ioi_mem_nhds hGap)
  refine ⟨θ₁,θ₂,hθ₁,hθ₂,?_⟩
  filter_upwards [hN] with y hy
  have hR : r y = (d y)⁻¹ := smoothReciprocal_eq_inv hy
  have hn : d y ≠ 0 := by
    intro he
    rw [he] at hy
    nlinarith [sq_nonneg δ]
  have hA : (θ₁ y).prod (θ₂ y) (V y) =
      ((W y).2*r y*(V y).1-(W y).1*r y*(V y).2,
       (V y).1*r y*(V y).2-(V y).2*r y*(V y).1) := rfl
  have hB : (θ₁ y).prod (θ₂ y) (W y) =
      ((W y).2*r y*(W y).1-(W y).1*r y*(W y).2,
       (V y).1*r y*(W y).2-(V y).2*r y*(W y).1) := rfl
  rw [hA,hB,hR]
  constructor
  · ext
    · change (W y).2*(d y)⁻¹*(V y).1 - (W y).1*(d y)⁻¹*(V y).2 = 1
      field_simp [hn]
      dsimp only [d,frameDeterminant]
      ring
    · change (V y).1*(d y)⁻¹*(V y).2 - (V y).2*(d y)⁻¹*(V y).1 = 0
      ring
  · ext
    · change (W y).2*(d y)⁻¹*(W y).1 - (W y).1*(d y)⁻¹*(W y).2 = 0
      ring
    · change (V y).1*(d y)⁻¹*(W y).2 - (V y).2*(d y)⁻¹*(W y).1 = 1
      field_simp [hn]
      rfl

theorem smoothly_calibrated_chiral_flat_kinetic
    (V W : LocalPlane → LocalPlane) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (s : Set LocalPlane) (hOpen : IsOpen s)
    (hCommute : ∀ y ∈ s, ∀ p : LocalPlane,
      canonicalPoisson (chiralReal (linearMomentum V) (linearMomentum W))
        (chiralImag (linearMomentum V) (linearMomentum W)) (y,p) = 0)
    (Q : LocalPhase → ℝ) {c : ℝ} (hc : 0 < c)
    (hPos : ∀ y ∈ s, ∀ p : LocalPlane, p ≠ 0 → 0 < Q (y,p))
    (hKinetic : ∀ y ∈ s, ∀ p : LocalPlane,
      linearMomentum V (y,p)^2 + linearMomentum W (y,p)^2 = c * Q (y,p))
    {a : LocalPlane} (ha : a ∈ s) :
    ∃ F : OpenPartialHomeomorph LocalPlane LocalPlane, a ∈ F.source ∧
      ∀ᶠ y in 𝓝 a, ∀ p : LocalPlane,
        Q (y,pullbackCotangentPair (fderiv ℝ F y) p) = (p.1^2+p.2^2)/c := by
  have hFrame : ∀ p : LocalPlane, p ≠ 0 →
      0 < linearMomentum V (a,p)^2 + linearMomentum W (a,p)^2 := by
    intro p hp
    rw [hKinetic a ha]
    exact mul_pos hc (hPos a ha p hp)
  obtain ⟨θ₁,θ₂,hθ₁,hθ₂,hDual⟩ := exists_smooth_dual_coframe_near V W hV hW a
    (frameDeterminant_ne_zero_of_spans V W a (momentum_frame_spans_of_pos V W a hFrame))
  have hN := (show ∀ᶠ y in 𝓝 a, y ∈ s from hOpen.mem_nhds ha).and hDual
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hN
  have hSub (y : LocalPlane) (hy : y ∈ Metric.ball a r) := hBall hy
  obtain ⟨F,hSource,hEq⟩ := commuting_chiral_flat_kinetic θ₁ θ₂ V W hθ₁ hθ₂
    (Metric.ball a r) Metric.isOpen_ball (convex_ball _ _)
    (hV.differentiable one_ne_zero).differentiableOn (hW.differentiable one_ne_zero).differentiableOn
    (fun y hy => (hSub y hy).2.1) (fun y hy => (hSub y hy).2.2)
    (fun y hy => hCommute y (hSub y hy).1) Q hc
    (fun y hy => hPos y (hSub y hy).1) (fun y hy => hKinetic y (hSub y hy).1)
    (Metric.mem_ball_self hr)
  refine ⟨F,hSource,?_⟩
  filter_upwards [hEq] with y h
  rw [h.1.fderiv]
  exact h.2

end PeriodicAcoustic.Remark068
