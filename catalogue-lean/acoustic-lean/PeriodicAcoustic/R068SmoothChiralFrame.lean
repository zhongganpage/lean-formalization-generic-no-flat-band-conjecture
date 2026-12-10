import PeriodicAcoustic.R068SmoothChiralRoot
import PeriodicAcoustic.R068SmoothDualCoframe
import PeriodicAcoustic.R068ScalarFrame

/-! The complex chiral normal form yields two actual smooth linear
momenta, with the exact calibrated kinetic identity. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Remark068

def complexMomentumPair (V W : LocalPlane → LocalPlane) (q : LocalPhase) : ℂ :=
  (linearMomentum V q : ℂ) + (linearMomentum W q : ℂ)*Complex.I

theorem complexMomentumPair_norm_sq (V W : LocalPlane → LocalPlane) (q : LocalPhase) :
    ‖complexMomentumPair V W q‖^2 = linearMomentum V q ^ 2 + linearMomentum W q ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [complexMomentumPair,pow_two]

theorem complexMomentumPair_square (V W : LocalPlane → LocalPlane) (q : LocalPhase) :
    (complexMomentumPair V W q)^2 =
      (chiralReal (linearMomentum V) (linearMomentum W) q : ℂ) +
        (chiralImag (linearMomentum V) (linearMomentum W) q : ℂ) * Complex.I := by
  simp only [complexMomentumPair,chiralReal,chiralImag,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  linear_combination (linearMomentum W q : ℂ)^2 * Complex.I_sq

private theorem linearMomentum_smul_add (a b : LocalPlane → ℝ)
    (V W : LocalPlane → LocalPlane) (q : LocalPhase) :
    linearMomentum (fun y => a y • V y+b y • W y) q =
      a q.1*linearMomentum V q+b q.1*linearMomentum W q := by
  change (a q.1*(V q.1).1+b q.1*(W q.1).1)*q.2.1 +
    (a q.1*(V q.1).2+b q.1*(W q.1).2)*q.2.2 = _
  unfold linearMomentum
  ring

private theorem linearMomentum_smul_sub (a b : LocalPlane → ℝ)
    (V W : LocalPlane → LocalPlane) (q : LocalPhase) :
    linearMomentum (fun y => a y • V y-b y • W y) q =
      a q.1*linearMomentum V q-b q.1*linearMomentum W q := by
  change (a q.1*(V q.1).1-b q.1*(W q.1).1)*q.2.1 +
    (a q.1*(V q.1).2-b q.1*(W q.1).2)*q.2.2 = _
  unfold linearMomentum
  ring

/-- Either handedness of the pointwise chiral form gives a C¹ momentum
frame simultaneously on a neighborhood, with both its square and its
normalized kinetic symbol equal to the calibrated expressions. -/
theorem exists_smooth_chiral_momentum_frame_near
    (E F : LocalPlane → LocalPlane) (hE : ContDiff ℝ 1 E) (hF : ContDiff ℝ 1 F)
    (B : LocalPlane → ℂ) (hB : ContDiff ℝ 1 B) (a : LocalPlane) (hNe : B a ≠ 0)
    (σ : ℝ) (hσ : σ^2 = 1) :
    ∃ V W : LocalPlane → LocalPlane,
      ContDiff ℝ 1 V ∧ ContDiff ℝ 1 W ∧
      ∀ᶠ x in 𝓝 a, ∀ p : LocalPlane,
        (complexMomentumPair V W (x,p))^2 = B x *
          ((linearMomentum E (x,p) : ℂ) + (σ : ℂ) *
            (linearMomentum F (x,p) : ℂ) * Complex.I)^2 ∧
        kineticSymbol V W (x,p) = ‖B x‖ * kineticSymbol E F (x,p) := by
  obtain ⟨L,hL,hSq⟩ := exists_smooth_square_root_near_nonzero B hB a hNe
  let V (x : LocalPlane) := (L x).re • E x-(σ*(L x).im) • F x
  let W (x : LocalPlane) := (L x).im • E x+(σ*(L x).re) • F x
  have hRe : ContDiff ℝ 1 (fun x => (L x).re) := Complex.reCLM.contDiff.comp hL
  have hIm : ContDiff ℝ 1 (fun x => (L x).im) := Complex.imCLM.contDiff.comp hL
  have hσC : ContDiff ℝ 1 (fun _ : LocalPlane => σ) := contDiff_const
  have hV : ContDiff ℝ 1 V := (hRe.smul hE).sub ((hσC.mul hIm).smul hF)
  have hW : ContDiff ℝ 1 W := (hIm.smul hE).add ((hσC.mul hRe).smul hF)
  refine ⟨V,W,hV,hW,?_⟩
  filter_upwards [hSq] with x hx
  intro p
  have hZ : complexMomentumPair V W (x,p) = L x *
      ((linearMomentum E (x,p) : ℂ) +
        (σ : ℂ)*(linearMomentum F (x,p) : ℂ)*Complex.I) := by
    unfold complexMomentumPair
    dsimp only [V,W]
    rw [linearMomentum_smul_sub,linearMomentum_smul_add]
    conv_rhs => rw [← RCLike.re_add_im (L x)]
    simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
    linear_combination
      -((σ : ℂ)*((L x).im : ℂ)*(linearMomentum F (x,p) : ℂ))*Complex.I_sq
  constructor
  · rw [hZ,mul_pow,hx]
  · change linearMomentum V (x,p)^2+linearMomentum W (x,p)^2 =
      ‖B x‖*(linearMomentum E (x,p)^2+linearMomentum F (x,p)^2)
    rw [← complexMomentumPair_norm_sq,hZ,norm_mul,mul_pow,← norm_pow,hx]
    have he : ((linearMomentum E (x,p) : ℂ) +
        (σ : ℂ)*(linearMomentum F (x,p) : ℂ)*Complex.I) =
        (linearMomentum E (x,p) : ℂ) + ((σ * linearMomentum F (x,p) : ℝ) : ℂ)*Complex.I := by
      simp [Complex.ofReal_mul]
    rw [he,Complex.sq_norm,Complex.normSq_apply]
    have hRe' : ((linearMomentum E (x,p) : ℂ) +
        ((σ * linearMomentum F (x,p) : ℝ) : ℂ)*Complex.I).re = linearMomentum E (x,p) := by simp
    have hIm' : ((linearMomentum E (x,p) : ℂ) +
        ((σ * linearMomentum F (x,p) : ℝ) : ℂ)*Complex.I).im =
        σ * linearMomentum F (x,p) := by simp
    simp only [hRe',hIm',← pow_two,mul_pow,hσ,one_mul]

end PeriodicAcoustic.Remark068
