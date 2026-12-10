import PeriodicAcoustic.Class70GaugeStripCaps

/-! Express the differentiated half-density using logarithmic derivatives.
The scalar symbol then extends wherever the complex density is zero-free. -/

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class70

def densityLogMomentum (q : (Fin 3 → ℂ) → ℂ) (i : Fin 3) (z : Fin 3 → ℂ) : ℂ :=
  holomorphicMomentum i q z/(2*q z)

def densityLogFlux (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (i : Fin 3) (z : Fin 3 → ℂ) : ℂ :=
  ∑ j, B z i j*densityLogMomentum q j z

def zeroFreeGaugeAnalyticSymbol
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (z : Fin 3 → ℂ) : ℂ :=
  (-(E : ℂ))/q z - ∑ i, (holomorphicMomentum i (densityLogFlux q B i) z+
    densityLogMomentum q i z*densityLogFlux q B i z)

theorem analyticOnNhd_densityLogMomentum
    (q : (Fin 3 → ℂ) → ℂ) (i : Fin 3) (U : Set (Fin 3 → ℂ))
    (hq : AnalyticOnNhd ℂ q U) (hq₀ : ∀ z ∈ U, q z ≠ 0) :
    AnalyticOnNhd ℂ (densityLogMomentum q i) U := by
  intro z hz
  exact (analyticOnNhd_holomorphicMomentum i q U hq z hz).div
    (analyticAt_const.mul (hq z hz)) (mul_ne_zero (by norm_num) (hq₀ z hz))

theorem analyticOnNhd_densityLogFlux
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (i : Fin 3) (U : Set (Fin 3 → ℂ))
    (hq : AnalyticOnNhd ℂ q U) (hq₀ : ∀ z ∈ U, q z ≠ 0)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) U) :
    AnalyticOnNhd ℂ (densityLogFlux q B i) U := by
  intro z hz
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (hB i j z hz).mul (analyticOnNhd_densityLogMomentum q j U hq hq₀ z hz)

theorem analyticOnNhd_zeroFreeGaugeAnalyticSymbol
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (U : Set (Fin 3 → ℂ))
    (hq : AnalyticOnNhd ℂ q U) (hq₀ : ∀ z ∈ U, q z ≠ 0)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) U) :
    AnalyticOnNhd ℂ (zeroFreeGaugeAnalyticSymbol q B E) U := by
  have hH (i : Fin 3) := analyticOnNhd_densityLogFlux q B i U hq hq₀ hB
  intro z hz
  exact (analyticAt_const.div (hq z hz) (hq₀ z hz)).sub
    (Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticOnNhd_holomorphicMomentum i (densityLogFlux q B i) U (hH i) z hz).add
        ((analyticOnNhd_densityLogMomentum q i U hq hq₀ z hz).mul (hH i z hz)))

private theorem holomorphicMomentum_congr_nhds (i : Fin 3) {f g : (Fin 3 → ℂ) → ℂ}
    {z : Fin 3 → ℂ} (h : f =ᶠ[𝓝 z] g) :
    holomorphicMomentum i f z = holomorphicMomentum i g z := by
  unfold holomorphicMomentum
  rw [h.fderiv_eq]

private theorem holomorphicMomentum_fun_mul (i : Fin 3) {f g : (Fin 3 → ℂ) → ℂ}
    {z : Fin 3 → ℂ} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    holomorphicMomentum i (fun y => f y*g y) z =
      f z*holomorphicMomentum i g z+g z*holomorphicMomentum i f z := by
  simp only [holomorphicMomentum,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]
  ring

theorem zeroFreeGaugeAnalyticSymbol_eq_stretchedGaugeAnalyticSymbol
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (U : Set (Fin 3 → ℂ)) (hU : IsOpen U)
    (hq : AnalyticOnNhd ℂ q U) (hRe : ∀ z ∈ U, 0 < (q z).re)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) U)
    (z : Fin 3 → ℂ) (hz : z ∈ U) :
    zeroFreeGaugeAnalyticSymbol q B E z = stretchedGaugeAnalyticSymbol q B E z := by
  let f := analyticHalfDensity q
  let flux (i : Fin 3) (y : Fin 3 → ℂ) := ∑ j, B y i j*holomorphicMomentum j f y
  obtain ⟨hf,hf₀⟩ := analyticHalfDensity_analytic_nonzero q U hq hRe
  have hq₀ (y : Fin 3 → ℂ) (hy : y ∈ U) : q y ≠ 0 := by
    intro h
    have hp := hRe y hy
    rw [h,Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have hSq (y : Fin 3 → ℂ) (hy : y ∈ U) : (f y)^2 = q y := by
    change (q y ^ (1/2 : ℂ))^2 = q y
    rw [pow_two,← Complex.cpow_add _ _ (hq₀ y hy)]
    norm_num
  have hL (i : Fin 3) (y : Fin 3 → ℂ) (hy : y ∈ U) :
      densityLogMomentum q i y = holomorphicMomentum i f y/f y := by
    have hEq : (fun t => f t*f t) =ᶠ[𝓝 y] q := by
      filter_upwards [hU.mem_nhds hy] with t ht
      exact (pow_two _).symm.trans (hSq t ht)
    have hD := (hf y hy).differentiableAt
    have hP := (holomorphicMomentum_congr_nhds i hEq).symm.trans (holomorphicMomentum_fun_mul i hD hD)
    unfold densityLogMomentum
    rw [show holomorphicMomentum i q y = _ from hP,← hSq y hy]
    field_simp [hf₀ y hy]
    ring
  have hF (i : Fin 3) (y : Fin 3 → ℂ) (hy : y ∈ U) :
      flux i y = f y*densityLogFlux q B i y := by
    simp only [flux,densityLogFlux,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hL j y hy]
    have hfNe : f y ≠ 0 := hf₀ y hy
    field_simp [hfNe]
  have hTerm (i : Fin 3) :
      holomorphicMomentum i (flux i) z/f z =
        holomorphicMomentum i (densityLogFlux q B i) z+densityLogMomentum q i z*densityLogFlux q B i z := by
    have hEq : flux i =ᶠ[𝓝 z] fun y => f y*densityLogFlux q B i y := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hF i y hy
    have hD := (analyticOnNhd_densityLogFlux q B i U hq hq₀ hB z hz).differentiableAt
    rw [holomorphicMomentum_congr_nhds i hEq,
      holomorphicMomentum_fun_mul i (f := f) (hf z hz).differentiableAt hD,hL i z hz]
    have hfNe : f z ≠ 0 := hf₀ z hz
    field_simp [hfNe]
  change (-(E : ℂ))/q z - ∑ i, _ = (-(E : ℂ))/(f z)^2 - (∑ i, holomorphicMomentum i (flux i) z)/f z
  rw [hSq z hz,Finset.sum_div]
  exact congrArg (fun S : ℂ => (-(E : ℂ))/q z-S)
    (Finset.sum_congr rfl fun i _ => (hTerm i).symm)

private theorem holomorphicMomentum_lattice_add
    (F : (Fin 3 → ℂ) → ℂ) (w : Fin 3 → ℝ)
    (hF : AnalyticOnNhd ℂ F (coordinateStrip w))
    (hPer : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      F (z+(fun j => (n j : ℂ))) = F z)
    (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) (i : Fin 3) :
    holomorphicMomentum i F (z+(fun j => (n j : ℂ))) = holomorphicMomentum i F z := by
  let c : Fin 3 → ℂ := fun j => (n j : ℂ)
  have hz' : z+c ∈ coordinateStrip w := by
    intro j
    simpa only [c,Pi.add_apply,Complex.add_im,Complex.intCast_im,add_zero] using hz j
  have hAdd : HasFDerivAt (fun y : Fin 3 → ℂ => y+c) (ContinuousLinearMap.id ℂ _) z := by
    simpa only [id_eq] using (hasFDerivAt_id (𝕜 := ℂ) z).add_const c
  have hd : HasFDerivAt (fun y : Fin 3 → ℂ => F (y+c)) (fderiv ℂ F (z+c)) z := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using
      ((hF _ hz').differentiableAt.hasFDerivAt).comp z hAdd
  have hEq : F =ᶠ[𝓝 z] fun y => F (y+c) := by
    filter_upwards [((isOpen_coordinateStrip w).mem_nhds hz)] with y hy
    exact (hPer y n hy).symm
  change -Complex.I * fderiv ℂ F (z+c) (Pi.single i 1) = -Complex.I * fderiv ℂ F z (Pi.single i 1)
  rw [(hd.congr_of_eventuallyEq hEq).fderiv]

theorem zeroFreeGaugeAnalyticSymbol_lattice_add
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (w : Fin 3 → ℝ) (hq : AnalyticOnNhd ℂ q (coordinateStrip w))
    (hq₀ : ∀ z ∈ coordinateStrip w, q z ≠ 0)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) (coordinateStrip w))
    (hqP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → q (z+(fun j => (n j : ℂ))) = q z)
    (hBP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → B (z+(fun j => (n j : ℂ))) = B z)
    (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
    zeroFreeGaugeAnalyticSymbol q B E (z+(fun j => (n j : ℂ))) = zeroFreeGaugeAnalyticSymbol q B E z := by
  have hL (i : Fin 3) (y : Fin 3 → ℂ) (m : Fin 3 → ℤ) (hy : y ∈ coordinateStrip w) :
      densityLogMomentum q i (y+(fun j => (m j : ℂ))) = densityLogMomentum q i y := by
    simp only [densityLogMomentum,hqP y m hy,holomorphicMomentum_lattice_add q w hq hqP y m hy]
  have hH (i : Fin 3) (y : Fin 3 → ℂ) (m : Fin 3 → ℤ) (hy : y ∈ coordinateStrip w) :
      densityLogFlux q B i (y+(fun j => (m j : ℂ))) = densityLogFlux q B i y := by
    simp only [densityLogFlux,hBP y m hy,hL _ y m hy]
  have hHA (i : Fin 3) := analyticOnNhd_densityLogFlux q B i _ hq hq₀ hB
  simp only [zeroFreeGaugeAnalyticSymbol,hqP z n hz,hH _ z n hz,hL _ z n hz,
    holomorphicMomentum_lattice_add _ w (hHA _) (hH _) z n hz]

end PeriodicAcoustic.Class70
