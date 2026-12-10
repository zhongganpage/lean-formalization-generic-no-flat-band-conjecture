import PeriodicAcoustic.Class20CharacteristicLineMinimizer
import PeriodicAcoustic.Class20CharacteristicTangency

/-! The directional divisor has exactly two opposite tangencies on
the actual averaged characteristic oval. -/

noncomputable section

open Set
open scoped Interval

namespace PeriodicAcoustic.Class20

private def cross2 (x y : ℝ × ℝ) : ℝ := x.1*y.2-x.2*y.1

private theorem cross2_line (x u : ℝ × ℝ) (t : ℝ) :
    cross2 (x+t • u) u = cross2 x u := by
  change (x.1+t*u.1)*u.2-(x.2+t*u.2)*u.1 = x.1*u.2-x.2*u.1
  ring

private theorem averagedTransverseNorm_neg (a b c : ℝ → ℝ) (x : ℝ × ℝ) :
    averagedTransverseNorm a b c (-x) = averagedTransverseNorm a b c x := by
  unfold averagedTransverseNorm
  apply intervalIntegral.integral_congr
  intro t _
  change Real.sqrt (transverseQuadratic (a t) (b t) (c t) (-x)) =
    Real.sqrt (transverseQuadratic (a t) (b t) (c t) x)
  rw [show transverseQuadratic (a t) (b t) (c t) (-x) =
      transverseQuadratic (a t) (b t) (c t) x by
    simp only [transverseQuadratic,Prod.fst_neg,Prod.snd_neg]
    ring]

/-- The real directional derivative entering the characteristic divisor. -/
def opticalDirectionalDerivative (a b c : ℝ → ℝ) (x u : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => averagedTransverseNorm a b c (x+t • u)) 0

private theorem opticalDirectionalDerivative_line (a b c : ℝ → ℝ) (x u : ℝ × ℝ) (s : ℝ) :
    opticalDirectionalDerivative a b c (x+s • u) u =
      deriv (fun t : ℝ => averagedTransverseNorm a b c (x+t • u)) s := by
  let f (t : ℝ) := averagedTransverseNorm a b c (x+t • u)
  have he : (fun t : ℝ => averagedTransverseNorm a b c (x+s • u+t • u)) =
      fun t => f (t+s) := by
    funext t
    simp only [f,add_smul,add_assoc,add_comm t s]
  unfold opticalDirectionalDerivative
  rw [he,deriv_comp_add_const,zero_add]

private theorem opticalDirectionalDerivative_pos_smul (a b c : ℝ → ℝ) (x u : ℝ × ℝ)
    {l : ℝ} (hl : 0 < l) :
    opticalDirectionalDerivative a b c (l • x) u = opticalDirectionalDerivative a b c x u := by
  let f (t : ℝ) := averagedTransverseNorm a b c (x+t • u)
  have hLine (t : ℝ) : l • (x+(l⁻¹*t) • u) = l • x+t • u := by
    rw [smul_add,smul_smul,← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
  have he : (fun t : ℝ => averagedTransverseNorm a b c (l • x+t • u)) =
      fun t => l*f (l⁻¹*t) := by
    funext t
    rw [← hLine t,averagedTransverseNorm_smul_nonneg a b c _ hl.le]
  unfold opticalDirectionalDerivative
  rw [he,deriv_const_mul_field,deriv_comp_mul_left,mul_zero,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ hl.ne',one_mul]

private theorem opticalDirectionalDerivative_neg (a b c : ℝ → ℝ) (x u : ℝ × ℝ) :
    opticalDirectionalDerivative a b c (-x) u = -opticalDirectionalDerivative a b c x u := by
  let f (t : ℝ) := averagedTransverseNorm a b c (x+t • u)
  have hLine (t : ℝ) : -(x+(-t) • u) = -x+t • u := by simp [add_comm]
  have he : (fun t : ℝ => averagedTransverseNorm a b c (-x+t • u)) =
      fun t => f (-t) := by
    funext t
    rw [← hLine t,averagedTransverseNorm_neg]
  unfold opticalDirectionalDerivative
  rw [he,deriv_comp_neg,neg_zero]

private theorem opticalDirectionalDerivative_eq_fderiv (a b c : ℝ → ℝ) (x u : ℝ × ℝ)
    (hJ : DifferentiableAt ℝ (averagedTransverseNorm a b c) x) :
    opticalDirectionalDerivative a b c x u = fderiv ℝ (averagedTransverseNorm a b c) x u := by
  have hLine : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hF := hJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  exact hF.deriv

private theorem transverseDecomposition {x u y : ℝ × ℝ} (hCross : cross2 x u ≠ 0)
    (hY : cross2 y u ≠ 0) : ∃ l t : ℝ, l ≠ 0 ∧ y = l • x+t • u := by
  let l := cross2 y u/cross2 x u
  let t := cross2 x y/cross2 x u
  refine ⟨l,t,div_ne_zero hY hCross,Prod.ext ?_ ?_⟩
  · change y.1 = l*x.1+t*u.1
    dsimp only [l,t]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    apply (eq_div_iff hCross).mpr
    simp only [cross2]
    ring
  · change y.2 = l*x.2+t*u.2
    dsimp only [l,t]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    apply (eq_div_iff hCross).mpr
    simp only [cross2]
    ring

/-- All real characteristic divisor zeros for a fixed nonzero
transverse direction are exactly an opposite pair. -/
theorem exists_characteristicOval_opposite_tangencies
    (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hElliptic : ∀ t (z : ℝ × ℝ), z ≠ 0 → 0 < transverseQuadratic (a t) (b t) (c t) z)
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, D ≤ a t*c t-(b t)^2)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ,
      A*‖z‖^2 ≤ transverseQuadratic (a t) (b t) (c t) z ∧
      transverseQuadratic (a t) (b t) (c t) z ≤ B*‖z‖^2)
    (hDiff : ∀ z : ℝ × ℝ, z ≠ 0 → DifferentiableAt ℝ (averagedTransverseNorm a b c) z)
    {x u : ℝ × ℝ} (hu : u ≠ 0) (hCross : x.1*u.2-x.2*u.1 ≠ 0) :
    ∃ p : ℝ × ℝ, p ≠ -p ∧ ∀ y : ℝ × ℝ,
      (averagedTransverseNorm a b c y = 1 ∧ opticalDirectionalDerivative a b c y u = 0) ↔
        y = p ∨ y = -p := by
  obtain ⟨s,hS,hUnique⟩ := existsUnique_stationary_averagedTransverseLine a b c ha hb hc
    hA hB hD hElliptic hDet hQ hu hCross
  let J := averagedTransverseNorm a b c
  let z := x+s • u
  have hCross' : cross2 x u ≠ 0 := hCross
  have hz : z ≠ 0 := by
    intro he
    have h := cross2_line x u s
    change cross2 z u = cross2 x u at h
    rw [he] at h
    exact hCross' (by simpa [cross2] using h.symm)
  have hJz : 0 < J z := (mul_pos (Real.sqrt_pos.2 hA) (norm_pos_iff.mpr hz)).trans_le
    (averagedTransverseNorm_bounds a b c ha hb hc hA.le hB.le hQ z).1
  let p := (J z)⁻¹ • z
  have hpJ : J p = 1 := by
    change averagedTransverseNorm a b c ((J z)⁻¹ • z) = 1
    rw [averagedTransverseNorm_smul_nonneg a b c z (inv_pos.mpr hJz).le]
    exact inv_mul_cancel₀ hJz.ne'
  have hzH : opticalDirectionalDerivative a b c z u = 0 := by
    rw [show z = x+s • u from rfl,opticalDirectionalDerivative_line]
    exact hS
  have hpH : opticalDirectionalDerivative a b c p u = 0 := by
    change opticalDirectionalDerivative a b c ((J z)⁻¹ • z) u = 0
    rw [opticalDirectionalDerivative_pos_smul a b c z u (inv_pos.mpr hJz)]
    exact hzH
  have hJ0 : J 0 = 0 := by
    simpa only [zero_smul,zero_mul] using averagedTransverseNorm_smul_nonneg a b c z
      (l := 0) le_rfl
  have hp₀ : p ≠ 0 := by intro he; rw [he,hJ0] at hpJ; norm_num at hpJ
  have hpNeg : p ≠ -p := by
    intro he
    apply hp₀
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only [Prod.fst_neg,Prod.snd_neg] at h1 h2
    exact Prod.ext (by change p.1 = 0; linarith) (by change p.2 = 0; linarith)
  have hPos {y : ℝ × ℝ} (hyJ : J y = 1) (hyH : opticalDirectionalDerivative a b c y u = 0)
      {l t : ℝ} (hl : 0 < l) (hy : y = l • x+t • u) : y = p := by
    have he : y = l • (x+(t/l) • u) := by
      rw [hy,smul_add,smul_smul,mul_div_cancel₀ _ hl.ne']
    have hStationary := hyH
    rw [he,opticalDirectionalDerivative_pos_smul a b c _ u hl,
      opticalDirectionalDerivative_line] at hStationary
    have ht := hUnique _ hStationary
    have hYZ : y = l • z := by simpa only [z,ht] using he
    have hlEq : l = (J z)⁻¹ := by
      have h := hyJ
      rw [hYZ,show J (l • z) = l*J z from averagedTransverseNorm_smul_nonneg a b c z hl.le] at h
      exact ((eq_div_iff hJz.ne').mpr h).trans (one_div _)
    rw [hYZ,hlEq]
  refine ⟨p,hpNeg,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨hyJ,hyH⟩
    change J y = 1 at hyJ
    have hy₀ : y ≠ 0 := by intro he; rw [he,hJ0] at hyJ; norm_num at hyJ
    have hF := hDiff y hy₀
    have hTangent := (opticalDirectionalDerivative_eq_fderiv a b c y u hF).symm.trans hyH
    have hYcross := characteristicOval_tangent_cross_ne a b c hy₀ hu hyJ hF.hasFDerivAt hTangent
    obtain ⟨l,t,hl,hy⟩ := transverseDecomposition hCross' hYcross
    rcases lt_or_gt_of_ne hl with hl | hl
    · right
      have hN : -y = (-l) • x+(-t) • u := by rw [hy,neg_add,neg_smul,neg_smul]
      have hN1 : J (-y) = 1 := (averagedTransverseNorm_neg a b c y).trans hyJ
      have hN2 : opticalDirectionalDerivative a b c (-y) u = 0 := by
        rw [opticalDirectionalDerivative_neg,hyH,neg_zero]
      have h := hPos hN1 hN2 (neg_pos.mpr hl) hN
      simpa only [neg_neg] using congrArg Neg.neg h
    · exact Or.inl (hPos hyJ hyH hl hy)
  · rintro (rfl | rfl)
    · exact ⟨hpJ,hpH⟩
    · exact ⟨(averagedTransverseNorm_neg a b c p).trans hpJ,
        by rw [opticalDirectionalDerivative_neg,hpH,neg_zero]⟩

end PeriodicAcoustic.Class20
