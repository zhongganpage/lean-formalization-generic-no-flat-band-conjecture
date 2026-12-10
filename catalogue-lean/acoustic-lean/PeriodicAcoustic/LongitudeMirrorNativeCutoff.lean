import PeriodicAcoustic.Class21CoefficientDecay
import PeriodicAcoustic.Class70StripPhysicalFourier
import PeriodicAcoustic.LowModeMass
import PeriodicAcoustic.CoordinateReflection
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact native Fourier cutoffs for a small independently centered cosine stretch. -/

noncomputable section

open UnitAddTorus MeasureTheory Set Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic

namespace LongitudeMirror

private theorem shiftLength_eq (n : Index) : Class21.totalShiftLength n =
    ∑ j : Fin 3, |(n j : ℝ)| := by
  rw [Fin.sum_univ_succ]
  rfl

private theorem cutoff_le_length (J : ℕ) {n : Index} (hn : n ∉ modeCube J) :
    (J : ℝ) ≤ Class21.totalShiftLength n := by
  obtain ⟨j, hj⟩ : ∃ j, n j ∉ Finset.Icc (-(J : ℤ)) (J : ℤ) := by
    simpa only [modeCube, Fintype.mem_piFinset, not_forall] using hn
  have h : (J : ℤ) ≤ |n j| := by
    rw [Finset.mem_Icc, ← abs_le] at hj
    exact (lt_of_not_ge hj).le
  rw [shiftLength_eq]
  exact (show (J : ℝ) ≤ |(n j : ℝ)| by exact_mod_cast h).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (n k : ℝ)) (Finset.mem_univ j))

/-- The exact Fourier cube truncation has an exponentially small tail
in a fixed strictly narrower native coefficient norm. -/
theorem weighted_fourier_cutoff_tail {q M : ℝ} (hq : 0 < q) (hM : 0 ≤ M)
    (b : Index → ℂ) (hb : ∀ n, ‖b n‖ ≤ M * Real.exp (-(3 * q * Class21.totalShiftLength n))) :
    ∃ C ≥ 0, ∀ J : ℕ,
      let tail := fun n => if n ∈ modeCube J then 0 else
        Real.exp (q * Class21.totalShiftLength n) * ‖b n‖
      Summable tail ∧ (∑' n, tail n) ≤ C * Real.exp (-(q * (J : ℝ))) := by
  let G := fun n => Real.exp (-(q * Class21.totalShiftLength n))
  have hG : Summable G := Class21.summable_exp_totalShiftLength q hq
  have hGn (n : Index) : 0 ≤ G n := Real.exp_nonneg _
  refine ⟨M * ∑' n, G n, mul_nonneg hM (tsum_nonneg hGn), ?_⟩
  intro J tail
  let d := M * Real.exp (-(q * (J : ℝ)))
  have hd : 0 ≤ d := mul_nonneg hM (Real.exp_nonneg _)
  have hTail (n : Index) : 0 ≤ tail n := by
    dsimp only [tail]
    split <;> positivity
  have hLe (n : Index) : tail n ≤ d * G n := by
    dsimp only [tail]
    split_ifs with hn
    · exact mul_nonneg hd (hGn n)
    · have hcut := cutoff_le_length J hn
      have h := Real.exp_le_exp.mpr (show -(q * Class21.totalShiftLength n) ≤ -(q * (J : ℝ)) from
        neg_le_neg (mul_le_mul_of_nonneg_left hcut hq.le))
      calc
        _ ≤ Real.exp (q * Class21.totalShiftLength n) *
            (M * Real.exp (-(3 * q * Class21.totalShiftLength n))) := by gcongr; exact hb n
        _ = M * (Real.exp (-(q * Class21.totalShiftLength n)) * G n) := by
          dsimp only [G]
          rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        _ ≤ d * G n := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hM) (hGn n)
  have hs := (hG.mul_left d).of_nonneg_of_le hTail hLe
  refine ⟨hs, (hs.tsum_le_tsum hLe (hG.mul_left d)).trans_eq ?_⟩
  rw [tsum_mul_left]
  dsimp [d]
  ring

/-- A degree of order `1 + log N` makes the exact tail at most `C/N^p`,
with any prescribed positive power and a fixed positive strip margin. -/
theorem logarithmic_native_cutoff_size (q : ℝ) (hq : 0 < q) (p : ℕ) :
    ∃ K > 0, ∀ N : ℝ, 1 ≤ N → ∃ J : ℕ, 1 ≤ J ∧
      (J : ℝ) ≤ K * (1 + Real.log N) ∧ Real.exp (-(q * (J : ℝ))) ≤ (N ^ p)⁻¹ := by
  let r := (p : ℝ) / q
  have hr : 0 ≤ r := by positivity
  refine ⟨2 + r, by positivity, fun N hN => ?_⟩
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hL := Real.log_nonneg hN
  let t := 1 + r * Real.log N
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let J := ⌈t⌉₊
  have hJ : t ≤ (J : ℝ) := Nat.le_ceil _
  have ht₁ : 1 ≤ t := le_add_of_nonneg_right (mul_nonneg hr hL)
  have hj₁ : 1 ≤ J := by
    exact_mod_cast ht₁.trans hJ
  have hJupper : (J : ℝ) ≤ (2 + r) * (1 + Real.log N) := by
    apply (Nat.ceil_lt_add_one ht).le.trans
    dsimp [t]
    nlinarith
  refine ⟨J, hj₁, hJupper, ?_⟩
  have hqp : q * r = (p : ℝ) := by dsimp [r]; field_simp
  have h := mul_le_mul_of_nonneg_left hJ hq.le
  have hE : -(q * (J : ℝ)) ≤ -((p : ℝ) * Real.log N) := by
    dsimp only [t] at h
    rw [mul_add, mul_one, ← mul_assoc, hqp] at h
    linarith
  calc
    _ ≤ Real.exp (-((p : ℝ) * Real.log N)) := Real.exp_le_exp.mpr hE
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hNp]

private local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] circleHaarMeasureSpace

private def nativeCosine (z : ℂ) : ℂ := Complex.cos (2 * Real.pi * z)

private theorem nativeCosine_translate (z : ℂ) : nativeCosine (z + 1) = nativeCosine z := by
  unfold nativeCosine
  rw [mul_add, mul_one, Complex.cos_add_two_pi]

private theorem nativeCosine_bound {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖nativeCosine z‖ ≤ Real.exp (2 * Real.pi) := by
  let y := 2 * (Real.pi : ℂ) * z
  have hRe : (y * Complex.I).re = -(2 * Real.pi * z.im) := by
    simp [y, Complex.mul_re, Complex.mul_im]
  have h₁ : ‖Complex.exp (y * Complex.I)‖ ≤ Real.exp (2 * Real.pi) := by
    rw [Complex.norm_exp, hRe]
    exact Real.exp_le_exp.mpr (by nlinarith [neg_abs_le z.im, Real.pi_pos])
  have h₂ : ‖Complex.exp (-(y * Complex.I))‖ ≤ Real.exp (2 * Real.pi) := by
    rw [Complex.norm_exp, Complex.neg_re, hRe, neg_neg]
    exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self z.im, Real.pi_pos])
  change ‖Complex.cos y‖ ≤ _
  rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [← neg_mul] at h₂
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans (by linarith)

/-- An analytic extension of the native multiplier supplied by the source
with a fixed positive strip, independent of the two carrier scales. -/
def nativeStretchSquare (d : ℝ) (z : Fin 3 → ℂ) : ℂ :=
  ((1 + (d : ℂ) * (3 + nativeCosine (z 0) + nativeCosine (z 1)) * nativeCosine (z 2))⁻¹) ^ 2

private theorem nativeStretch_square_base_lower (d : ℝ) (hd : 0 ≤ d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2)
    (z : Fin 3 → ℂ) (hz : ∀ i, |(z i).im| ≤ 1) :
    1 / 2 ≤ ‖1 + (d : ℂ) * (3 + nativeCosine (z 0) + nativeCosine (z 1)) * nativeCosine (z 2)‖ := by
  have hC (j : Fin 3) := nativeCosine_bound (hz j)
  let u := (d : ℂ) * (3 + nativeCosine (z 0) + nativeCosine (z 1)) * nativeCosine (z 2)
  have hU : ‖u‖ ≤ 1 / 2 := by
    dsimp only [u]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    apply le_trans ?_ hs
    gcongr
    · have hTri := (norm_add_le (3 + nativeCosine (z 0)) (nativeCosine (z 1))).trans
        (add_le_add (norm_add_le (3 : ℂ) (nativeCosine (z 0))) le_rfl)
      norm_num at hTri
      linarith [hC 0, hC 1]
    · exact hC 2
  have htri := norm_sub_le (1 + u) u
  rw [add_sub_cancel_right, norm_one] at htri
  change 1 / 2 ≤ ‖1 + u‖
  linarith

/-- The continuous centered multiplier on the original native torus. -/
def nativeCenteredStretch (d : ℝ) (x : Cell) : ℂ :=
  (((1 + d * (3 + (fourier 1 (x 0)).re + (fourier 1 (x 1)).re) *
    (fourier 1 (x 2)).re)⁻¹) ^ 2 : ℝ)

private theorem real_nativeCosine (t : ℝ) : nativeCosine (t : ℂ) =
    ((fourier 1 (t : UnitAddCircle)).re : ℂ) := by
  have he : (fourier 1 (t : UnitAddCircle)) = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [he, Complex.exp_mul_I]
  unfold nativeCosine
  rw [← show (((2 * Real.pi * t : ℝ) : ℂ)) = 2 * ↑Real.pi * ↑t from by push_cast; rfl]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero]

/-- The actual three-variable coefficients of the native inverse square have
exponential decay in all three labels with a fixed positive width. -/
theorem native_centered_stretch_fourier_decay (d : ℝ) (hd : 0 ≤ d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2)
    (n : Index) :
    ‖mFourierCoeff (nativeCenteredStretch d) n‖ ≤
      4 * Real.exp (-(Real.pi * Class21.totalShiftLength n)) := by
  have hNonzero (z : Fin 3 → ℂ) (hz : ∀ i, |(z i).im| ≤ 1) :
      1 + (d : ℂ) * (3 + nativeCosine (z 0) + nativeCosine (z 1)) * nativeCosine (z 2) ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (nativeStretch_square_base_lower d hd hs z hz))
  have hReal (t : Phase) : nativeStretchSquare d (Class70.stripHeightLift 0 t) =
      nativeCenteredStretch d (torusProjection t) := by
    simp only [nativeStretchSquare, Class70.stripHeightLift, Pi.zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero, nativeCenteredStretch, torusProjection, real_nativeCosine]
    push_cast
    norm_num
  have hRealNZ (x : Cell) : 1 + d * (3 + (fourier 1 (x 0)).re + (fourier 1 (x 1)).re) *
      (fourier 1 (x 2)).re ≠ 0 := by
    have hBounds (i : Fin 3) : |(fourier 1 (x i)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
    have hsum : |3 + (fourier 1 (x 0)).re + (fourier 1 (x 1)).re| ≤ 5 := by
      obtain ⟨ha₀, ha₁⟩ := abs_le.mp (hBounds 0)
      obtain ⟨hb₀, hb₁⟩ := abs_le.mp (hBounds 1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have he : 1 ≤ Real.exp (2 * Real.pi) := Real.one_le_exp (by positivity)
    have hds : d * 5 ≤ 1 / 2 := by
      have hsmall : d * 5 ≤ d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) := by
        calc
          _ ≤ d * (3 + 2 * Real.exp (2 * Real.pi)) := by gcongr; linarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity) he
      exact hsmall.trans hs
    have habs : |d * (3 + (fourier 1 (x 0)).re + (fourier 1 (x 1)).re) *
        (fourier 1 (x 2)).re| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hd]
      calc
        _ ≤ d * 5 * 1 := by gcongr; first | exact hsum | exact hBounds 2
        _ ≤ _ := by simpa using hds
    exact (by linarith [(abs_le.mp habs).1] : 0 < 1 + d *
      (3 + (fourier 1 (x 0)).re + (fourier 1 (x 1)).re) * (fourier 1 (x 2)).re).ne'
  have hContinuous : Continuous (nativeCenteredStretch d) := by
    unfold nativeCenteredStretch
    apply Complex.continuous_ofReal.comp
    apply Continuous.pow
    apply Continuous.inv₀ _ hRealNZ
    fun_prop
  have hA : AnalyticOnNhd ℂ (nativeStretchSquare d) (Class70.coordinateStrip (fun _ => 1)) := by
    intro z hz
    have hWave (j : Fin 3) : AnalyticAt ℂ (fun z : Fin 3 → ℂ => nativeCosine (z j)) z :=
      Complex.analyticAt_cos.comp (analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt z))
    exact ((analyticAt_const.add ((analyticAt_const.mul
      ((analyticAt_const.add (hWave 0)).add (hWave 1))).mul (hWave 2))).inv
      (hNonzero z (fun i => (hz i).le))).pow 2
  have hPer (i : Fin 3) (z : Fin 3 → ℂ) : nativeStretchSquare d (z + Pi.single i 1) =
      nativeStretchSquare d z := by
    let e : Fin 3 → ℂ := Pi.single i 1
    change nativeStretchSquare d (z + e) = _
    have hWave (j : Fin 3) : nativeCosine (z j + e j) = nativeCosine (z j) := by
      by_cases h : i = j
      · subst j
        simp [e, nativeCosine_translate]
      · simp [e, Pi.single_eq_of_ne (Ne.symm h)]
    simp only [nativeStretchSquare, Pi.add_apply, hWave]
  have hM (z : Fin 3 → ℂ) (hz : ∀ i, |(z i).im| ≤ (1 / 2 : ℝ)) :
      ‖nativeStretchSquare d z‖ ≤ 4 := by
    have hL := nativeStretch_square_base_lower d hd hs z (fun i => (hz i).trans (by norm_num))
    unfold nativeStretchSquare
    rw [norm_pow, norm_inv]
    have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hInv := (inv_le_inv₀ (hHalf.trans_le hL) hHalf).mpr hL
    exact (pow_le_pow_left₀ (by positivity) hInv 2).trans_eq (by norm_num)
  have h := Class70.norm_mFourierCoeff_le_of_coordinateStrip _ hContinuous _ hReal
    (fun _ => 1) (fun _ => 1 / 2) 4 (fun _ => by norm_num) (fun _ => by norm_num) hA
    (fun i z _ => hPer i z) hM n
  rw [shiftLength_eq, Finset.mul_sum]
  convert h using 3
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact cube truncation of the literal profile achieves any prescribed
inverse power in the positive native width `π/3`. -/
theorem native_centered_stretch_logarithmic_tail (d : ℝ) (hd : 0 ≤ d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2) (p : ℕ) :
    ∃ K > 0, ∃ C ≥ 0, ∀ N : ℝ, 1 ≤ N → ∃ J : ℕ, 1 ≤ J ∧ (J : ℝ) ≤ K * (1 + Real.log N) ∧
      let tail := fun n => if n ∈ modeCube J then 0 else
        Real.exp (Real.pi / 3 * Class21.totalShiftLength n) * ‖mFourierCoeff (nativeCenteredStretch d) n‖
      Summable tail ∧ (∑' n, tail n) ≤ C * (N ^ p)⁻¹ := by
  have hq : 0 < Real.pi / 3 := by positivity
  obtain ⟨K, hK, hcut⟩ := logarithmic_native_cutoff_size _ hq p
  have hb (n : Index) : ‖mFourierCoeff (nativeCenteredStretch d) n‖ ≤
      4 * Real.exp (-(3 * (Real.pi / 3) * Class21.totalShiftLength n)) := by
    rw [show 3 * (Real.pi / 3) = Real.pi by ring]
    exact native_centered_stretch_fourier_decay d hd hs n
  obtain ⟨C, hC, htail⟩ := weighted_fourier_cutoff_tail hq (by norm_num : 0 ≤ (4 : ℝ)) _ hb
  refine ⟨K, hK, C, hC, fun N hN => ?_⟩
  obtain ⟨J, hJ, hJK, hdecay⟩ := hcut N hN
  exact ⟨J, hJ, hJK, (htail J).1, (htail J).2.trans (mul_le_mul_of_nonneg_left hdecay hC)⟩

private theorem nativeCenteredStretch_reflect (d : ℝ) (j : Fin 3) (x : Cell) :
    nativeCenteredStretch d (coordinateReflection j x) = nativeCenteredStretch d x := by
  have hWave (i : Fin 3) : (fourier 1 (coordinateReflection j x i)).re = (fourier 1 (x i)).re := by
    by_cases h : i = j
    · rw [coordinateReflection, ite_eq_left h]
      simp only [fourier_apply, one_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_re]
    · simp [coordinateReflection, h]
  simp only [nativeCenteredStretch, hWave]

/-- Fourier coefficients preserve the even native longitude symmetry. -/
theorem native_centered_stretch_fourier_even (d : ℝ) (j : Fin 3) (n : Index) :
    mFourierCoeff (nativeCenteredStretch d) (coordinateReflection j n) =
      mFourierCoeff (nativeCenteredStretch d) n := by
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  rw [← coordinateReflection_integral j (fun x => mFourier (-n) x * nativeCenteredStretch d x)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [mFourier_coordinateReflection, nativeCenteredStretch_reflect]
  have hneg : -coordinateReflection j n = coordinateReflection j (-n) := by
    funext i
    by_cases h : i = j <;> simp [coordinateReflection, h]
  rw [hneg]

/-- The two independent carrier scales satisfy the finite no-alias condition
at any logarithmic degree whenever `Q log N / N` tends to zero. -/
theorem eventual_no_alias_of_log_separation {ι : Type*} {l : Filter ι}
    (Q N J : ι → ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hN : Tendsto (fun i => (N i : ℝ)) l atTop)
    (hJ : ∀ᶠ i in l, (J i : ℝ) ≤ K * (1 + Real.log (N i)))
    (hsep : Tendsto (fun i => (Q i : ℝ) * Real.log (N i) / (N i : ℝ)) l (𝓝 0)) :
    ∀ᶠ i in l, (Q i : ℤ) * ((J i : ℤ) + 1) < (N i : ℤ) := by
  have hNlarge := (tendsto_atTop.mp hN) (Real.exp 1)
  have hSmall : Tendsto (fun i => (2 * (K + 1)) * ((Q i : ℝ) * Real.log (N i) / (N i : ℝ))) l (𝓝 0) := by
    simpa only [mul_zero] using hsep.const_mul (2 * (K + 1))
  filter_upwards [hNlarge, hJ, hSmall.eventually_lt_const zero_lt_one] with i hNi hJi hSi
  have hpos := (Real.exp_pos 1).trans_le hNi
  have hlog : 1 ≤ Real.log (N i : ℝ) := by
    simpa using Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (Real.exp_pos 1))
      (Set.mem_Ioi.mpr hpos) hNi
  have h₁ : (J i : ℝ) + 1 ≤ (K + 1) * (2 * Real.log (N i)) := by
    have hm := mul_le_mul_of_nonneg_left (show 1 + Real.log (N i : ℝ) ≤
      2 * Real.log (N i : ℝ) by linarith) hK
    linarith only [hJi, hm, hlog]
  have h₂ : (Q i : ℝ) * (((J i : ℝ) + 1) / (N i : ℝ)) < 1 := by
    apply lt_of_le_of_lt ?_ hSi
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hpos).mpr
    calc
      _ ≤ (Q i : ℝ) * ((K + 1) * (2 * Real.log (N i))) :=
        mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
      _ = _ := by ring
  rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul] at h₂
  exact_mod_cast h₂

end LongitudeMirror

end PeriodicAcoustic

