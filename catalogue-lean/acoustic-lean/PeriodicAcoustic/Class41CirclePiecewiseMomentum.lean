import Mathlib.Analysis.Fourier.AddCircle

/-! For circle states pieced together on a finite partition, continuity of
the values cancels all internal boundary terms in the Fourier momentum
identity. Piecewise derivatives do not have to match at the nodes. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval ENNReal

namespace PeriodicAcoustic.Class41

/-- Exact partition decomposition of a physical circle integral. The
factor T is from the normalized Haar convention. -/
theorem circlePartition_integral {T : ℝ} [hT : Fact (0 < T)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : AddCircle T → Y) (x : ℕ → ℝ) (N : ℕ) (hEnd : x N = x 0+T)
    (hint : ∀ j < N, IntervalIntegrable (fun t : ℝ => f (t : AddCircle T)) volume (x j) (x (j+1))) :
    (∑ j ∈ Finset.range N, ∫ t in x j..x (j+1), f (t : AddCircle T)) =
      T • ∫ z, f z ∂(@AddCircle.haarAddCircle T hT) := by
  rw [intervalIntegral.sum_integral_adjacent_intervals hint,hEnd,AddCircle.intervalIntegral_preimage,
    AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,ENNReal.toReal_ofReal hT.out.le]

private theorem sum_adjacent_boundary (u : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (u (j+1)-u j)) = u N-u 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    abel

/-- A weak integration-by-parts identity on one interval. The derivatives
are assumed only inside the interval and the trace appears at both ends. -/
theorem interval_shiftedMomentum_fourierBoundary {T : ℝ} [Fact (0 < T)]
    {a c : ℝ} (hac : a ≤ c) (β : ℝ) (n : ℤ)
    (f g : ℝ → ℂ) (hf : ContinuousOn f (Icc a c))
    (hg : IntervalIntegrable g volume a c)
    (hder : ∀ t ∈ Ioo a c, HasDerivAt f (Complex.I*(g t-(β:ℂ)*f t)) t) :
    let w (t : ℝ) := fourier (-n) (t : AddCircle T)
    let ω := 2*Real.pi*(n:ℝ)/T+β
    Complex.I*((∫ t in a..c, w t*g t)-(ω:ℂ)*(∫ t in a..c, w t*f t)) = w c*f c-w a*f a := by
  dsimp only
  let w (t : ℝ) := fourier (-n) (t : AddCircle T)
  let ω := 2*Real.pi*(n:ℝ)/T+β
  have hw : Continuous w := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' T)
  have hIf : IntervalIntegrable (fun t => w t*f t) volume a c :=
    (hw.continuousOn.mul hf).intervalIntegrable_of_Icc hac
  have hIg : IntervalIntegrable (fun t => w t*g t) volume a c :=
    hg.continuousOn_mul (uIcc_of_le hac ▸ hw.continuousOn)
  have hId : IntervalIntegrable (fun t => Complex.I*(w t*g t-(ω:ℂ)*(w t*f t))) volume a c :=
    (hIg.sub (hIf.const_mul _)).const_mul _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac (hw.continuousOn.mul hf)
    (fun t ht => show HasDerivAt (fun t => w t*f t)
      (Complex.I*(w t*g t-(ω:ℂ)*(w t*f t))) t from by
        have h := (hasDerivAt_fourier_neg T n t).mul (hder t ht)
        change HasDerivAt (fun t => w t*f t)
          ((-2*(Real.pi:ℂ)*Complex.I*(n:ℂ)/(T:ℂ)*w t)*f t+
            w t*(Complex.I*(g t-(β:ℂ)*f t))) t at h
        convert h using 1
        dsimp only [ω]
        push_cast
        ring) hId
  rwa [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hIg (hIf.const_mul _),
    intervalIntegral.integral_const_mul] at hFTC

/-- A continuous periodic state whose shifted derivative is the specified
piecewise state on the open cells satisfies the actual Fourier graph relation.
No differentiability is imposed at the partition points. -/
theorem circleFourierCoeff_shiftedMomentum_of_piecewise {T : ℝ} [hT : Fact (0 < T)]
    (β : ℝ) (F G : AddCircle T → ℂ) (hF : Continuous F) (x : ℕ → ℝ) (N : ℕ)
    (hEnd : x N = x 0+T) (hOrder : ∀ j < N, x j ≤ x (j+1))
    (hG : ∀ j < N, IntervalIntegrable (fun t : ℝ => G (t : AddCircle T)) volume (x j) (x (j+1)))
    (hder : ∀ j < N, ∀ t ∈ Ioo (x j) (x (j+1)),
      HasDerivAt (fun y : ℝ => F (y : AddCircle T))
        (Complex.I*(G (t : AddCircle T)-(β:ℂ)*F (t : AddCircle T))) t) (n : ℤ) :
    fourierCoeff G n = ((2*Real.pi*(n:ℝ)/T+β : ℝ) : ℂ)*fourierCoeff F n := by
  let w := fourier (T := T) (-n)
  let f (z : AddCircle T) := w z*F z
  let g (z : AddCircle T) := w z*G z
  let ω := 2*Real.pi*(n:ℝ)/T+β
  have hw : Continuous (fun t : ℝ => w (t : AddCircle T)) :=
    (map_continuous w).comp (AddCircle.continuous_mk' T)
  have hFc : Continuous (fun t : ℝ => F (t : AddCircle T)) :=
    hF.comp (AddCircle.continuous_mk' T)
  have hIf (j : ℕ) (_ : j < N) : IntervalIntegrable (fun t : ℝ => f (t : AddCircle T))
      volume (x j) (x (j+1)) := (hw.mul hFc).intervalIntegrable _ _
  have hIg (j : ℕ) (hj : j < N) : IntervalIntegrable (fun t : ℝ => g (t : AddCircle T))
      volume (x j) (x (j+1)) := (hG j hj).continuousOn_mul hw.continuousOn
  have hb (j : ℕ) (hj : j ∈ Finset.range N) :
      Complex.I*((∫ t in x j..x (j+1), g (t : AddCircle T))-
        (ω:ℂ)*(∫ t in x j..x (j+1), f (t : AddCircle T))) =
          f (x (j+1) : AddCircle T)-f (x j : AddCircle T) :=
    interval_shiftedMomentum_fourierBoundary (T := T) (hOrder j (Finset.mem_range.mp hj)) β n
      _ _ hFc.continuousOn (hG j (Finset.mem_range.mp hj)) (hder j (Finset.mem_range.mp hj))
  have hsum := Finset.sum_congr rfl hb
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib] at hsum
  have hboundary := sum_adjacent_boundary (fun j => f (x j : AddCircle T)) N
  rw [Finset.sum_sub_distrib,hEnd,AddCircle.coe_add_period,sub_self] at hboundary
  rw [circlePartition_integral g x N hEnd hIg,circlePartition_integral f x N hEnd hIf,hboundary] at hsum
  have hzero := (mul_eq_zero.mp hsum).resolve_left Complex.I_ne_zero
  have hEq := sub_eq_zero.mp hzero
  simp only [Complex.real_smul] at hEq
  change (T:ℂ)*fourierCoeff G n = (ω:ℂ)*((T:ℂ)*fourierCoeff F n) at hEq
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hT.out.ne')
  rwa [mul_left_comm]

end PeriodicAcoustic.Class41
