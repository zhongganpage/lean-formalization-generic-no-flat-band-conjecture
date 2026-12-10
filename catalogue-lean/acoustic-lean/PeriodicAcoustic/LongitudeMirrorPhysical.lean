import PeriodicAcoustic.LongitudeMirror
import PeriodicAcoustic.LongitudeMirrorNativeCutoff
import PeriodicAcoustic.SmoothFourierDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Ordinary averaging of the literal native Fourier cube and physical layer product. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.LongitudeMirror

set_option maxHeartbeats 900000

attribute [local instance] circleHaarMeasureSpace
private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
private local instance : Fact (0 < (2 * Real.pi)) := ⟨by positivity⟩

private def unitCenteredInverseSquareStretch (c : ℝ) (w : UnitAddCircle) : ℂ :=
  ((((1 + c * (fourier 1 w).re)⁻¹) ^ 2 : ℝ) : ℂ)

private theorem normalized_first_coefficient (c : ℝ) (e : ℤ) :
    fourierCoeff (unitCenteredInverseSquareStretch c) e =
      fourierCoeff (centeredInverseSquareStretch c) e := by
  let F := fun θ : ℝ => (fourier (-e) (θ : AddCircle (2 * Real.pi))) •
    centeredInverseSquareStretch c (θ : AddCircle (2 * Real.pi))
  have hChar (n : ℤ) (t : ℝ) :
      fourier n (t : UnitAddCircle) = fourier n ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [fourier_coe_apply, fourier_coe_apply]
    push_cast
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hπ]
  have hFn (x : ℝ) : fourier (-e) (x : UnitAddCircle) •
      unitCenteredInverseSquareStretch c (x : UnitAddCircle) = F (2 * Real.pi * x) := by
    simp only [F, unitCenteredInverseSquareStretch, centeredInverseSquareStretch, hChar]
    rw [one_div, inv_pow]
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(1 / 2 : ℝ)), fourierCoeff_eq_intervalIntegral _ _ (-Real.pi)]
  change (1 / 1 : ℝ) • (∫ x in -(1 / 2 : ℝ)..-(1 / 2 : ℝ) + 1,
      fourier (-e) (x : UnitAddCircle) • unitCenteredInverseSquareStretch c (x : UnitAddCircle)) =
    (1 / (2 * Real.pi) : ℝ) • (∫ θ in -Real.pi..-Real.pi + 2 * Real.pi, F θ)
  simp_rw [hFn]
  rw [div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_smul,
    intervalIntegral.integral_comp_mul_left F (by positivity : 2 * Real.pi ≠ 0)]
  rw [show 2 * Real.pi * -(1 / 2 : ℝ) = -Real.pi by ring,
    show 2 * Real.pi * (-(1 / 2 : ℝ) + 1) = -Real.pi + 2 * Real.pi by ring, one_div]

private def ordinaryAmplitude (d : ℝ) (u : Fin 2 → UnitAddCircle) : ℝ :=
  d * (3 + (fourier 1 (u 0)).re + (fourier 1 (u 1)).re)

private theorem ordinary_amplitude_bounds (d : ℝ) (hd : 0 < d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2)
    (u : Fin 2 → UnitAddCircle) : 0 < ordinaryAmplitude d u ∧ ordinaryAmplitude d u ≤ 1 / 2 := by
  have hC (i : Fin 2) : |(fourier 1 (u i)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
  obtain ⟨h0, h0'⟩ := abs_le.mp (hC 0)
  obtain ⟨h1, h1'⟩ := abs_le.mp (hC 1)
  have hE : 1 ≤ Real.exp (2 * Real.pi) := Real.one_le_exp (by positivity)
  refine ⟨mul_pos hd (by linarith), ?_⟩
  calc
    _ ≤ d * (3 + 2 * Real.exp (2 * Real.pi)) := by
      unfold ordinaryAmplitude
      apply mul_le_mul_of_nonneg_left _ hd.le
      linarith
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) hE).trans hs

private theorem continuous_amplitude (d : ℝ) : Continuous (ordinaryAmplitude d) := by
  unfold ordinaryAmplitude
  fun_prop

private theorem native_centered_continuous (d : ℝ) (hd : 0 < d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2) :
    Continuous (nativeCenteredStretch d) := by
  have hp (x : Cell) : 0 < 1 + d * (3 + (fourier 1 (x 0)).re + (fourier 1 (x 1)).re) *
      (fourier 1 (x 2)).re := by
    let u : Fin 2 → UnitAddCircle := ![x 0, x 1]
    obtain ⟨ha, ha'⟩ := ordinary_amplitude_bounds d hd hs u
    have hR : -1 ≤ (fourier 1 (x 2)).re := (abs_le.mp
      ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)).1
    change 0 < 1 + ordinaryAmplitude d u * (fourier 1 (x 2)).re
    linarith [mul_le_mul_of_nonneg_left hR ha.le]
  unfold nativeCenteredStretch
  apply Complex.continuous_ofReal.comp
  apply Continuous.pow
  apply Continuous.inv₀ _ (fun x => (hp x).ne')
  fun_prop

/-- The actual pure-longitude coefficients are ordinary averages of the
native one-dimensional section coefficients, by Haar Fubini. -/
theorem native_fourier_pure_longitude_eq_ordinary_average (d : ℝ) (hd : 0 < d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2) (e : ℤ) :
    mFourierCoeff (nativeCenteredStretch d) (Pi.single 2 e) =
      ∫ u : Fin 2 → UnitAddCircle, fourierCoeff (centeredInverseSquareStretch (ordinaryAmplitude d u)) e := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  let ν := Measure.pi (fun _ : Fin 2 => μ)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin 3 => μ)) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (n := 2) (α := fun _ => UnitAddCircle) (fun _ => μ) 2
  let n : Index := Pi.single 2 e
  let F := fun x : Cell => mFourier (-n) x * nativeCenteredStretch d x
  have hFC : Continuous F := (mFourier (-n)).continuous.mul (native_centered_continuous d hd hs)
  have hF : Integrable F (Measure.pi (fun _ : Fin 3 => μ)) :=
    hFC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  change (∫ x, F x ∂Measure.pi (fun _ : Fin 3 => μ)) = ∫ u, _ ∂ν
  rw [← hE.symm.integral_comp E.symm.measurableEmbedding F]
  change (∫ z, (F ∘ E.symm) z ∂μ.prod ν) = _
  rw [integral_prod_symm _ ((hE.symm.integrable_comp_emb E.symm.measurableEmbedding).mpr hF)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  dsimp only
  rw [← normalized_first_coefficient]
  unfold fourierCoeff
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  dsimp only [Function.comp_apply]
  have he0 : E.symm (w,u) 0 = u 0 := by
    change Fin.insertNth (α := fun _ : Fin 3 => UnitAddCircle) 2 w u ((2 : Fin 3).succAbove 0) = _
    rw [Fin.insertNth_apply_succAbove]
  have he1 : E.symm (w,u) 1 = u 1 := by
    change Fin.insertNth (α := fun _ : Fin 3 => UnitAddCircle) 2 w u ((2 : Fin 3).succAbove 1) = _
    rw [Fin.insertNth_apply_succAbove]
  have he2 : E.symm (w,u) 2 = w := by simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp [F, n, mFourier, Fin.prod_univ_three, he0, he1, he2, nativeCenteredStretch,
    unitCenteredInverseSquareStretch, ordinaryAmplitude]

private theorem integrate_poly_weights {α : Type*} (S : Finset α) (label : α → ℤ)
    (h : α → UnitAddCircle → ℂ) (hh : ∀ i, Continuous (h i)) (z : UnitAddCircle) :
    (∫ u : UnitAddCircle, longitudePolynomial S label (fun i => h i u) z) =
      longitudePolynomial S label (fun i => ∫ u : UnitAddCircle, h i u) z := by
  unfold longitudePolynomial
  rw [integral_finsetSum S (f := fun i u => h i u * fourier (label i) z)
    (fun i _ => ((hh i).mul_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_mul_const]

private theorem integral_longitudePolynomial_id (L : ℤ) (hL : 0 ≤ L) (weight : ℤ → ℂ) :
    (∫ z : UnitAddCircle, longitudePolynomial (Finset.Icc (-L) L) id weight z) = weight 0 := by
  have hI (j : ℤ) : (∫ z : UnitAddCircle, fourier j z) = if j = 0 then 1 else 0 := by
    have h := congrFun (fourierCoeff_fourier (T := 1) j) 0
    unfold fourierCoeff at h
    change (∫ z : AddCircle (1 : ℝ), fourier j z ∂AddCircle.haarAddCircle) = _
    by_cases hn : j = 0
    · simp [hn]
    · simpa [fourier_zero, Pi.single_apply, hn, Ne.symm hn] using h
  simp only [longitudePolynomial, id_eq]
  rw [integral_finsetSum (Finset.Icc (-L) L)
    (f := fun i z => weight i * fourier i z)
    (fun i _ => ((fourier i).continuous.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul, hI, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_Icc.mpr ⟨by linarith, hL⟩)]
  · simp
  · intro i _ hi
    simp [hi]

private theorem continuous_longitudePolynomial (S : Finset ℤ) (label : ℤ → ℤ) (weight : ℤ → ℂ) :
    Continuous (longitudePolynomial S label weight) := by
  unfold longitudePolynomial
  exact continuous_finsetSum _ fun i _ => (fourier (label i)).continuous.const_mul _

/-- This is the exact native Fourier cube, evaluated after the independent
physical multiplication of the longitude label by `Q`. -/
def literalNativeMediumCube (b : Index → ℂ) (Q L : ℤ) (w₀ : ℝ)
    (t x z : UnitAddCircle) : ℂ :=
  let I := Finset.Icc (-L) L
  longitudePolynomial I (fun j => Q * j) (fun j =>
    longitudePhase (-(j : ℝ) * w₀) * longitudePolynomial I id
      (fun a => longitudePolynomial I id (fun c => b ![a,c,j]) x) t) z

/-- The exact Haar mean keeps both zero ordinary labels of the literal cube. -/
theorem literalNativeMediumCube_ordinary_mean (b : Index → ℂ) (Q L : ℤ) (hL : 0 ≤ L)
    (w₀ : ℝ) (z : UnitAddCircle) :
    (∫ t : UnitAddCircle, ∫ x : UnitAddCircle, literalNativeMediumCube b Q L w₀ t x z) =
      longitudePolynomial (Finset.Icc (-L) L) (fun j => Q * j)
        (fun j => b (Pi.single 2 j) * longitudePhase (-(j : ℝ) * w₀)) z := by
  let S := Finset.Icc (-L) L
  have h_inner (t : UnitAddCircle) : (∫ x : UnitAddCircle, literalNativeMediumCube b Q L w₀ t x z) =
      longitudePolynomial S (fun j => Q * j) (fun j => longitudePhase (-(j : ℝ) * w₀) *
        longitudePolynomial S id (fun a => b ![a,0,j]) t) z := by
    unfold literalNativeMediumCube
    dsimp only
    rw [integrate_poly_weights]
    · congr 1
      funext j
      rw [integral_const_mul, integrate_poly_weights]
      · simp only [integral_longitudePolynomial_id _ hL, S]
      · exact fun a => continuous_longitudePolynomial _ _ _
    · intro j
      apply Continuous.const_mul
      unfold longitudePolynomial
      exact continuous_finsetSum _ fun a _ => (continuous_longitudePolynomial _ _ _).mul_const _
  simp_rw [h_inner]
  rw [integrate_poly_weights]
  · congr 1
    funext j
    rw [integral_const_mul, integral_longitudePolynomial_id _ hL, mul_comm]
    congr 2
    funext i
    fin_cases i <;> simp
  · exact fun j => (continuous_longitudePolynomial _ _ _).const_mul _

private theorem native_pure_longitude_is_real (d : ℝ) (j : ℤ) :
    mFourierCoeff (nativeCenteredStretch d) (Pi.single 2 j) =
      ((mFourierCoeff (nativeCenteredStretch d) (Pi.single 2 j)).re : ℂ) := by
  have hconj := mFourierCoeff_conj_of_real
    (fun x => (((1 + d * (3 + (fourier 1 (x 0)).re + (fourier 1 (x 1)).re) *
      (fourier 1 (x 2)).re)⁻¹) ^ 2 : ℝ)) (Pi.single (2 : Fin 3) j)
  change conj (mFourierCoeff (nativeCenteredStretch d) (Pi.single 2 j)) =
    mFourierCoeff (nativeCenteredStretch d) (-Pi.single 2 j) at hconj
  have he : -Pi.single (2 : Fin 3) j = coordinateReflection 2 (Pi.single 2 j) := by
    funext i
    fin_cases i <;> simp [coordinateReflection]
  rw [he, native_centered_stretch_fourier_even] at hconj
  have hIm := congrArg Complex.im hconj
  rw [Complex.conj_im] at hIm
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

private theorem native_first_pair_strict_negative (d : ℝ) (hd : 0 < d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2) :
    ∃ r : ℝ, r < 0 ∧ ∀ e : ℤ, e = 1 ∨ e = -1 →
      mFourierCoeff (nativeCenteredStretch d) (Pi.single 2 e) = (r : ℂ) := by
  let Ω := Fin 2 → UnitAddCircle
  let c := ordinaryAmplitude d
  have h₀ (u : Ω) := (ordinary_amplitude_bounds d hd hs u).1
  have h₁ (u : Ω) : c u < 1 := (ordinary_amplitude_bounds d hd hs u).2.trans_lt (by norm_num)
  have hInt : Integrable (fun u : Ω => ∫ θ in -Real.pi..Real.pi,
      Real.cos θ / (1 + c u * Real.cos θ) ^ 2) := by
    have hC : Continuous fun p : Ω × ℝ => Real.cos p.2 / (1 + c p.1 * Real.cos p.2) ^ 2 := by
      apply Continuous.div (Real.continuous_cos.comp continuous_snd)
      · exact (continuous_const.add (((continuous_amplitude d).comp continuous_fst).mul
          (Real.continuous_cos.comp continuous_snd))).pow 2
      · intro p
        have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos p.2) (h₀ p.1).le
        exact (pow_pos (by linarith [h₁ p.1] : 0 < 1 + c p.1 * Real.cos p.2) 2).ne'
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hC (-Real.pi) Real.pi).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨r, hr, he⟩ := averaged_centered_inverse_square_fourier_first
    (volume : Measure Ω) (IsProbabilityMeasure.ne_zero _) c h₀ h₁ hInt
  refine ⟨r, hr, fun e h => ?_⟩
  rw [native_fourier_pure_longitude_eq_ordinary_average d hd hs]
  exact he e h

/-- The physical tensor with the exact Fourier cube multiplier and the
independent centered active cosine has no common longitude mirror. -/
theorem literal_native_cube_has_no_longitude_mirror (d : ℝ) (hd : 0 < d)
    (hs : d * (3 + 2 * Real.exp (2 * Real.pi)) * Real.exp (2 * Real.pi) ≤ 1 / 2)
    {Q N L : ℤ} (hQ : 0 < Q) (hN : Q * (L + 1) < N) (hL : 1 ≤ L)
    {w₀ : ℝ} (hw₀ : Irrational w₀) {a b : ℝ} (hb : b ≠ 0)
    (S : Finset ℤ) (hS : 0 ∈ S) (D : ℤ → ℝ) (hD : 0 < D 0) :
    let active := longitudePolynomial ({-1, 0, 1} : Finset ℤ) (fun n => N * n)
      (fun n => if n = 0 then (a : ℂ) else (b : ℂ))
    let medium := literalNativeMediumCube (mFourierCoeff (nativeCenteredStretch d)) Q L w₀
    let longitude := longitudePolynomial S (fun n => N * n) (fun n => (D n : ℂ))
    ¬ ∃ z₀ : ℝ, (∀ z : UnitAddCircle, active (↑(2 * z₀) - z) = active z) ∧
      ∀ t x z : UnitAddCircle, medium t x (↑(2 * z₀) - z) * longitude (↑(2 * z₀) - z) =
        medium t x z * longitude z := by
  dsimp only
  intro h
  obtain ⟨r, hr, he⟩ := native_first_pair_strict_negative d hd hs
  let m (j : ℤ) := (mFourierCoeff (nativeCenteredStretch d) (Pi.single 2 j)).re
  have h₁ : m 1 = r := by simpa [m] using congrArg Complex.re (he 1 (Or.inl rfl))
  have h₂ : m (-1) = r := by simpa [m] using congrArg Complex.re (he (-1) (Or.inr rfl))
  apply no_common_mirror_for_layer_product hQ hN hL hw₀ hb S hS D hD m
    (h₁.trans h₂.symm) (h₁.trans_ne hr.ne)
  obtain ⟨z₀, hz, H⟩ := h
  refine ⟨z₀, hz, fun z => ?_⟩
  have hMean (w : UnitAddCircle) :
      (∫ t : UnitAddCircle, ∫ x : UnitAddCircle,
        literalNativeMediumCube (mFourierCoeff (nativeCenteredStretch d)) Q L w₀ t x w) =
      longitudePolynomial (Finset.Icc (-L) L) (fun j => Q * j)
        (fun j => (m j : ℂ) * longitudePhase (-(j : ℝ) * w₀)) w := by
    rw [literalNativeMediumCube_ordinary_mean _ _ _ (by omega : 0 ≤ L)]
    congr 1
    funext j
    exact congrArg (fun c : ℂ => c * longitudePhase (-(j : ℝ) * w₀)) (native_pure_longitude_is_real d j)
  have Havg := congrArg (fun F : UnitAddCircle → UnitAddCircle → ℂ => ∫ t, ∫ x, F t x)
    (funext fun t => funext fun x => H t x z)
  simp_rw [integral_mul_const, hMean] at Havg
  exact Havg

end PeriodicAcoustic.LongitudeMirror

