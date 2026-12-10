import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The twisted deck example of the catalogue. We work with the classical
positive Laplacian on the cover and unit-period transverse coordinates. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.ShearedDeck

def metric (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, t; 0, t, 1+t^2]

def frame (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, -t; 0, 0, 1]

def deckDifferential : Matrix (Fin 3) (Fin 3) ℝ := frame 1

theorem metric_det (t : ℝ) : (metric t).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [metric]; ring

theorem frame_orthonormal (t : ℝ) : (frame t)ᵀ * metric t * frame t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,metric,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem metric_deck_invariant (t : ℝ) :
    deckDifferentialᵀ * metric (t+1) * deckDifferential = metric t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deckDifferential,frame,metric,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem frame_divergence (t y₁ y₂ : ℝ) (j : Fin 3) :
    deriv (fun r : ℝ => frame (t+r) 0 j) 0 +
      deriv (fun r : ℝ => (fun _ : ℝ => frame t 1 j) (y₁+r)) 0 +
      deriv (fun r : ℝ => (fun _ : ℝ => frame t 2 j) (y₂+r)) 0 = 0 := by
  fin_cases j <;> simp [frame]

private def thetaTerm (n : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z - (Real.pi : ℂ)*(n : ℂ)^2)

private def theta (z : ℂ) : ℂ := ∑' n : ℤ, thetaTerm n z

private theorem thetaTerm_hasDerivAt (n : ℤ) (z : ℂ) :
    HasDerivAt (thetaTerm n) (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*thetaTerm n z) z := by
  rw [mul_comm]
  change HasDerivAt (fun w : ℂ => Complex.exp (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*w -
    (Real.pi : ℂ)*(n : ℂ)^2)) _ z
  simpa only [thetaTerm,mul_one,id_eq] using
    (((hasDerivAt_id z).const_mul (2*(Real.pi : ℂ)*Complex.I*(n : ℂ))).sub_const
      ((Real.pi : ℂ)*(n : ℂ)^2)).cexp

private theorem thetaTerm_norm_bound (n : ℤ) {z : ℂ} {R : ℝ} (hz : |z.im| ≤ R) :
    ‖thetaTerm n z‖ ≤ Real.exp ((2*Real.pi*R+1)^2/(4*Real.pi)) * Real.exp (-|(n : ℝ)|) := by
  rw [thetaTerm,Complex.norm_exp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*z-(Real.pi : ℂ)*(n : ℂ)^2).re =
      -2*Real.pi*(n : ℝ)*z.im-Real.pi*(n : ℝ)^2 := by
    norm_num [Complex.sub_re,Complex.mul_re,Complex.mul_im,pow_two]
  rw [hre]
  have hm : -(n : ℝ)*z.im ≤ |(n : ℝ)| * R := by
    calc
      _ ≤ |(-(n : ℝ))*z.im| := le_abs_self _
      _ = |(n : ℝ)| * |z.im| := by rw [abs_mul,abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  let c := 2*Real.pi*R+1
  have hs : c * |(n : ℝ)| - Real.pi * |(n : ℝ)|^2 ≤ c^2/(4*Real.pi) := by
    have hpos := Real.pi_pos
    apply (le_div_iff₀ (by positivity : 0 < 4*Real.pi)).mpr
    nlinarith only [sq_nonneg (2*Real.pi*|(n : ℝ)|-c)]
  have hmp := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*Real.pi)
  rw [sq_abs] at hs
  dsimp [c] at hs
  nlinarith only [hmp,hs]

private theorem summable_int_abs_pow_exp_neg (m : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ)|^m * Real.exp (-|(n : ℝ)|)) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul m (r := 1) zero_lt_one
  apply Summable.of_nat_of_neg <;>
    simpa only [Int.cast_neg,abs_neg,Int.cast_natCast,Nat.abs_cast,neg_mul,one_mul] using h

private theorem summable_thetaTerm (z : ℂ) : Summable (fun n : ℤ => thetaTerm n z) := by
  let C := Real.exp ((2*Real.pi*|z.im|+1)^2/(4*Real.pi))
  apply Summable.of_norm_bounded (g := fun n : ℤ => C * Real.exp (-|(n : ℝ)|))
  · have hu := summable_int_abs_pow_exp_neg 0
    simpa only [pow_zero,one_mul] using hu.mul_left C
  · intro n
    exact thetaTerm_norm_bound n le_rfl

private theorem differentiable_theta : Differentiable ℂ theta := by
  intro z
  let R := |z.im|+1
  let C := (2*Real.pi) * Real.exp ((2*Real.pi*R+1)^2/(4*Real.pi))
  let U := Metric.ball z 1
  have hbound (w : ℂ) (hw : w ∈ U) : |w.im| ≤ R := by
    calc
      |w.im| = |(w-z).im+z.im| := by rw [Complex.sub_im,sub_add_cancel]
      _ ≤ |(w-z).im|+|z.im| := abs_add_le _ _
      _ ≤ _ := by
        have hw' : ‖w-z‖ ≤ 1 := by
          rw [← dist_eq_norm]
          exact (Metric.mem_ball.mp hw).le
        have h := (Complex.abs_im_le_norm (w-z)).trans hw'
        linarith only [h]
  have hsum : Summable (fun n : ℤ => C * (|(n : ℝ)| * Real.exp (-|(n : ℝ)|))) := by
    simpa only [pow_one] using (summable_int_abs_pow_exp_neg 1).mul_left C
  have hb (n : ℤ) (w : ℂ) (hw : w ∈ U) :
      ‖2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*thetaTerm n w‖ ≤
        C * (|(n : ℝ)| * Real.exp (-|(n : ℝ)|)) := by
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast]
    norm_num
    calc
      _ ≤ 2*Real.pi*|(n : ℝ)| *
          (Real.exp ((2*Real.pi*R+1)^2/(4*Real.pi)) * Real.exp (-|(n : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (thetaTerm_norm_bound n (hbound w hw)) (by positivity)
      _ = _ := by dsimp [C]; ring
  exact (hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n w _ => thetaTerm_hasDerivAt n w) hb (Metric.mem_ball_self zero_lt_one)
    (summable_thetaTerm z) (Metric.mem_ball_self zero_lt_one)).differentiableAt

private theorem theta_period (z : ℂ) : theta (z+1) = theta z := by
  unfold theta
  apply tsum_congr
  intro n
  have h : (2 : ℂ)*(Real.pi : ℂ)*Complex.I*(n : ℂ)*(z+1) - (Real.pi : ℂ)*(n : ℂ)^2 =
      (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*z-(Real.pi : ℂ)*(n : ℂ)^2) +
        (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by ring
  rw [thetaTerm,thetaTerm,h,Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

private def baseExponent (t y₁ : ℝ) : ℂ :=
  -(Real.pi : ℂ) * (t : ℂ)^2 + 2 * (Real.pi : ℂ) * Complex.I * (y₁ : ℂ)

private def thetaArgument (k t y₂ : ℝ) : ℂ :=
  ((k / (2 * Real.pi) + y₂ : ℝ) : ℂ) - (t : ℂ) * Complex.I

/-- The explicit sum of shifted oscillator ground states, expressed using
the Jacobi theta function on the fixed upper-half-plane parameter `I`. -/
def wave (k t y₁ y₂ : ℝ) : ℂ :=
  Complex.exp (baseExponent t y₁) * theta (thetaArgument k t y₂)

def gaussianTerm (k : ℝ) (n : ℤ) (t y₁ y₂ : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) - (n : ℂ))^2 + Complex.I *
    ((k : ℂ) * (n : ℂ) + 2 * (Real.pi : ℂ) * ((y₁ : ℂ) + (n : ℂ) * (y₂ : ℂ))))

private theorem gaussianTerm_eq_thetaTerm (k t y₁ y₂ : ℝ) (n : ℤ) :
    gaussianTerm k n t y₁ y₂ = Complex.exp (baseExponent t y₁) * thetaTerm n (thetaArgument k t y₂) := by
  rw [gaussianTerm,thetaTerm,← Complex.exp_add]
  congr 1
  unfold baseExponent thetaArgument
  push_cast
  field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  ring_nf
  simp [Complex.I_sq]

theorem hasSum_gaussianTerm (k t y₁ y₂ : ℝ) :
    HasSum (fun n : ℤ => gaussianTerm k n t y₁ y₂) (wave k t y₁ y₂) := by
  simp_rw [gaussianTerm_eq_thetaTerm k t y₁ y₂]
  exact (summable_thetaTerm _).hasSum.mul_left _

theorem wave_eq_tsum (k t y₁ y₂ : ℝ) :
    wave k t y₁ y₂ = ∑' n : ℤ, gaussianTerm k n t y₁ y₂ :=
  (hasSum_gaussianTerm k t y₁ y₂).tsum_eq.symm

theorem wave_period_y₁ (k t y₁ y₂ : ℝ) : wave k t (y₁+1) y₂ = wave k t y₁ y₂ := by
  unfold wave
  have h : baseExponent t (y₁+1) = baseExponent t y₁ + 2 * (Real.pi : ℂ) * Complex.I := by
    unfold baseExponent
    push_cast
    ring
  rw [h,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem wave_period_y₂ (k t y₁ y₂ : ℝ) : wave k t y₁ (y₂+1) = wave k t y₁ y₂ := by
  unfold wave
  have h : thetaArgument k t (y₂+1) = thetaArgument k t y₂ + 1 := by
    unfold thetaArgument
    push_cast
    ring
  rw [h,theta_period]

/-- The deck pullback is the axial Bloch character for every real phase. -/
theorem wave_deck_character (k t y₁ y₂ : ℝ) :
    wave k (t+1) (y₁-y₂) y₂ = Complex.exp ((k : ℂ) * Complex.I) * wave k t y₁ y₂ := by
  simp_rw [wave_eq_tsum]
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  apply tsum_congr
  intro n
  simp only [Equiv.coe_addRight,gaussianTerm,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem positive_theta_zero : 0 < (theta 0).re := by
  have he (n : ℤ) : (thetaTerm n 0).re = Real.exp (-Real.pi * (n : ℝ)^2) := by
    have hx : 0-(Real.pi : ℂ)*(n : ℂ)^2 = ↑(-Real.pi * (n : ℝ)^2) := by
      push_cast
      ring
    simp only [thetaTerm,mul_zero,hx,← Complex.ofReal_exp,Complex.ofReal_re]
  have hs := summable_thetaTerm 0
  change 0 < Complex.reCLM (∑' n : ℤ, thetaTerm n 0)
  rw [Complex.reCLM.map_tsum hs]
  change 0 < ∑' n : ℤ, (thetaTerm n 0).re
  simp_rw [he]
  have hsum := Complex.reCLM.summable hs
  change Summable (fun n : ℤ => (thetaTerm n 0).re) at hsum
  simp_rw [he] at hsum
  exact hsum.tsum_pos (fun n => Real.exp_nonneg _) 0 (Real.exp_pos _)

theorem wave_nonzero (k : ℝ) : wave k 0 0 (-k/(2*Real.pi)) ≠ 0 := by
  have hz : thetaArgument k 0 (-k/(2*Real.pi)) = 0 := by
    unfold thetaArgument
    push_cast
    ring
  rw [wave,hz]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  intro h
  exact (ne_of_gt positive_theta_zero) (by rw [h,Complex.zero_re])

private def line (a b c d e r : ℂ) : ℂ :=
  Complex.exp (a*r^2+b*r+c) * theta (d+e*r)

private def lineFirst (a b c d e r : ℂ) : ℂ :=
  Complex.exp (a*r^2+b*r+c) *
    ((2*a*r+b)*theta (d+e*r) + e*deriv theta (d+e*r))

private def lineSecond (a b c d e r : ℂ) : ℂ :=
  Complex.exp (a*r^2+b*r+c) *
    ((2*a+(2*a*r+b)^2)*theta (d+e*r) +
      2*(2*a*r+b)*e*deriv theta (d+e*r) + e^2*deriv (deriv theta) (d+e*r))

private theorem hasDerivAt_lineExponent (a b c r : ℂ) :
    HasDerivAt (fun w : ℂ => a*w^2+b*w+c) (2*a*r+b) r := by
  have h : HasDerivAt (fun w : ℂ => a*w^2+b*w+c) (a*(2*r)+b) r := by
    simpa only [Pi.add_apply,Nat.cast_ofNat,show (2 : ℕ)-1 = 1 by decide,pow_one,id_eq,mul_one] using
      (((hasDerivAt_pow 2 r).const_mul a).add ((hasDerivAt_id r).const_mul b)).add_const c
  rw [show 2*a*r+b = a*(2*r)+b by ring]
  exact h

private theorem hasDerivAt_lineArgument (d e r : ℂ) :
    HasDerivAt (fun w : ℂ => d+e*w) e r := by
  simpa only [mul_one,id_eq] using ((hasDerivAt_id r).const_mul e).const_add d

private theorem hasDerivAt_line (a b c d e r : ℂ) :
    HasDerivAt (line a b c d e) (lineFirst a b c d e r) r := by
  have he : HasDerivAt (fun w : ℂ => Complex.exp (a*w^2+b*w+c))
      (Complex.exp (a*r^2+b*r+c)*(2*a*r+b)) r := (hasDerivAt_lineExponent a b c r).cexp
  have hf0 : HasDerivAt theta (deriv theta (d+e*r)) (d+e*r) :=
    (differentiable_theta (d+e*r)).hasDerivAt
  have hf := hf0.comp r (hasDerivAt_lineArgument d e r)
  have hh := he.mul hf
  change HasDerivAt (line a b c d e)
    ((Complex.exp (a*r^2+b*r+c)*(2*a*r+b))*theta (d+e*r) +
      Complex.exp (a*r^2+b*r+c)*(deriv theta (d+e*r)*e)) r at hh
  convert hh using 1
  unfold lineFirst
  ring

private theorem hasDerivAt_lineFirst (a b c d e r : ℂ) :
    HasDerivAt (lineFirst a b c d e) (lineSecond a b c d e r) r := by
  have he : HasDerivAt (fun w : ℂ => Complex.exp (a*w^2+b*w+c))
      (Complex.exp (a*r^2+b*r+c)*(2*a*r+b)) r := (hasDerivAt_lineExponent a b c r).cexp
  have hf0 : HasDerivAt theta (deriv theta (d+e*r)) (d+e*r) :=
    (differentiable_theta (d+e*r)).hasDerivAt
  have hff0 : HasDerivAt (deriv theta) (deriv (deriv theta) (d+e*r)) (d+e*r) :=
    (differentiable_theta.deriv (d+e*r)).hasDerivAt
  have hf := hf0.comp r (hasDerivAt_lineArgument d e r)
  have hff := hff0.comp r (hasDerivAt_lineArgument d e r)
  have hs : HasDerivAt (fun w : ℂ => 2*a*w+b) (2*a) r := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id r).const_mul (2*a)).add_const b
  have hh := he.mul ((hs.mul hf).add (hff.const_mul e))
  change HasDerivAt (lineFirst a b c d e)
    ((Complex.exp (a*r^2+b*r+c)*(2*a*r+b))*
        ((2*a*r+b)*theta (d+e*r)+e*deriv theta (d+e*r)) +
      Complex.exp (a*r^2+b*r+c)*((2*a)*theta (d+e*r)+(2*a*r+b)*(deriv theta (d+e*r)*e)+
        e*(deriv (deriv theta) (d+e*r)*e))) r at hh
  convert hh using 1
  unfold lineSecond
  ring

private def secondAtZero (f : ℝ → ℂ) : ℂ := deriv (deriv f) 0

private theorem secondAtZero_line (a b c d e : ℂ) :
    secondAtZero (fun r : ℝ => line a b c d e (r : ℂ)) = lineSecond a b c d e 0 := by
  have hfirst : deriv (fun r : ℝ => line a b c d e (r : ℂ)) =
      fun r : ℝ => lineFirst a b c d e (r : ℂ) := by
    funext r
    exact (hasDerivAt_line a b c d e (r : ℂ)).comp_ofReal.deriv
  rw [secondAtZero,hfirst]
  exact (hasDerivAt_lineFirst a b c d e ((0 : ℝ) : ℂ)).comp_ofReal.deriv

private theorem wave_axialLine (k t y₁ y₂ : ℝ) :
    (fun r : ℝ => wave k (t+r) y₁ y₂) = fun r : ℝ =>
      line (-(Real.pi : ℂ)) (-2*(Real.pi : ℂ)*(t : ℂ)) (baseExponent t y₁)
        (thetaArgument k t y₂) (-Complex.I) (r : ℂ) := by
  funext r
  unfold wave line baseExponent thetaArgument
  push_cast
  congr 2 <;> ring

private theorem wave_firstTransverseLine (k t y₁ y₂ : ℝ) :
    (fun r : ℝ => wave k t (y₁+r) y₂) = fun r : ℝ =>
      line 0 (2*(Real.pi : ℂ)*Complex.I) (baseExponent t y₁)
        (thetaArgument k t y₂) 0 (r : ℂ) := by
  funext r
  unfold wave line baseExponent thetaArgument
  push_cast
  congr 2 <;> ring

private theorem wave_horizontalLine (k t y₁ y₂ : ℝ) :
    (fun r : ℝ => wave k t (y₁-t*r) (y₂+r)) = fun r : ℝ =>
      line 0 (-2*(Real.pi : ℂ)*Complex.I*(t : ℂ)) (baseExponent t y₁)
        (thetaArgument k t y₂) 1 (r : ℂ) := by
  funext r
  unfold wave line baseExponent thetaArgument
  push_cast
  congr 2 <;> ring

/-- The frame consists of `∂t`, `∂y₁`, and `∂y₂ - t ∂y₁`. These fields
have zero divergence in the displayed metric, whose volume density is one.
Their negative sum of squares is the positive Laplacian. Each square is
written as a second derivative on the corresponding frame line. -/
def positiveLaplacian (f : ℝ → ℝ → ℝ → ℂ) (t y₁ y₂ : ℝ) : ℂ :=
  -secondAtZero (fun r => f (t+r) y₁ y₂)
  -secondAtZero (fun r => f t (y₁+r) y₂)
  -secondAtZero (fun r => f t (y₁-t*r) (y₂+r))

theorem wave_eigenvalue (k t y₁ y₂ : ℝ) :
    positiveLaplacian (wave k) t y₁ y₂ =
      (4*(Real.pi : ℂ)^2+2*(Real.pi : ℂ))*wave k t y₁ y₂ := by
  unfold positiveLaplacian
  rw [wave_axialLine,wave_firstTransverseLine,wave_horizontalLine]
  simp only [secondAtZero_line,lineSecond,wave,mul_zero,add_zero,zero_mul,zero_add,
    one_pow,one_mul,neg_sq,Complex.I_sq]
  ring_nf
  simp [Complex.I_sq]

theorem wave_smooth (k : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => wave k p.1 p.2.1 p.2.2) := by
  have ht : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => (p.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => ((k/(2*Real.pi)+p.2.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_snd.comp contDiff_snd))
  unfold wave
  apply ContDiff.mul
  · unfold baseExponent
    exact Complex.contDiff_exp.comp ((contDiff_const.mul (ht.pow 2)).add (contDiff_const.mul h₁))
  · have htheta : ContDiff ℝ ⊤ theta := contDiff_iff_contDiffAt.mpr fun z =>
      ((differentiable_theta.analyticAt z).restrictScalars : AnalyticAt ℝ theta z).contDiffAt
    apply htheta.comp
    unfold thetaArgument
    exact h₂.sub (ht.mul contDiff_const)

/-- In the sheared-period cover a smooth nonzero Bloch wave satisfies the
same exact eigenvalue for every real axial character. -/
theorem exists_wave_at_flat_energy (k : ℝ) :
    ∃ u : ℝ → ℝ → ℝ → ℂ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) ∧
      u 0 0 (-k/(2*Real.pi)) ≠ 0 ∧
      (∀ t y₁ y₂, u t (y₁+1) y₂ = u t y₁ y₂) ∧
      (∀ t y₁ y₂, u t y₁ (y₂+1) = u t y₁ y₂) ∧
      (∀ t y₁ y₂, u (t+1) (y₁-y₂) y₂ = Complex.exp ((k : ℂ)*Complex.I) * u t y₁ y₂) ∧
      (∀ t y₁ y₂, positiveLaplacian u t y₁ y₂ = (4*(Real.pi : ℂ)^2+2*(Real.pi : ℂ))*u t y₁ y₂) :=
  ⟨wave k,wave_smooth k,wave_nonzero k,wave_period_y₁ k,wave_period_y₂ k,
    wave_deck_character k,wave_eigenvalue k⟩

end PeriodicAcoustic.ShearedDeck
