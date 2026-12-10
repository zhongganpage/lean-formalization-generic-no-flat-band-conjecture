import PeriodicAcoustic.Class70PrimitiveGaugeTransfer
import PeriodicAcoustic.Class70ZeroFreeGauge
import PeriodicAcoustic.Class70GaugeRealRestriction

/-! The exact primitive gauge term extends to the same fixed zero-free
strips used in the inverse-quadratic principal estimate. -/

noncomputable section

open UnitAddTorus Set Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class70

open Class66

def complexPrimitiveMatchingFactor (N : ℕ) (α : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  1+(((N : ℝ)^2 : ℝ) : ℂ)*α z

def complexPrimitiveNormalizedField (N : ℕ) (α : (Fin 3 → ℂ) → ℂ)
    (G : ℂ → Fin 2 → Fin 2 → ℂ) (z : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  Fin.cases (Fin.cases (1-(complexPrimitiveMatchingFactor N α z)⁻¹) (fun _ => 0))
    (fun i => Fin.cases 0 (G (z 0) i)) i j

theorem exists_primitiveGaugeSymbol_analytic_bound
    (αreal : Cell → ℝ) (hαPos : ∀ x, 0 < αreal x)
    (Greal : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (α : (Fin 3 → ℂ) → ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
    (w v ρ : Fin 3 → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρv : ∀ i, ρ i < v i) (hvw : ∀ i, v i < w i)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hα₀ : ∀ z ∈ coordinateStrip w, α z ≠ 0)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      α (z+(fun i => (n i : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) {z : ℂ | |z.im| < w 0})
    (hGP : ∀ z : ℂ, |z.im| < w 0 → ∀ n : ℤ, G (z+(n : ℂ)) = G z)
    (hGR : ∀ (t : ℝ) i j, G t i j = (Greal t i j : ℂ)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E : ℝ,
      let S := zeroFreeGaugeAnalyticSymbol (complexPrimitiveMatchingFactor N α)
        (complexPrimitiveNormalizedField N α G) E
      AnalyticOnNhd ℂ S (coordinateStrip v) ∧
        (∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip v → S (z+(fun i => (n i : ℂ))) = S z) ∧
        (∀ x : Phase, S (complexPhasePoint x) = primitiveGaugeSymbol N αreal Greal E (torusProjection x)) ∧
        ∃ M > 0, ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) → ‖S z‖ ≤ M := by
  let u (z : Fin 3 → ℂ) := (α z)⁻¹
  have hu : AnalyticOnNhd ℂ u (coordinateStrip w) := fun z hz => (hα z hz).inv (hα₀ z hz)
  have huP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
      u (z+(fun i => (n i : ℂ))) = u z := by
    change (α (z+(fun i => (n i : ℂ))))⁻¹ = (α z)⁻¹
    rw [hαP z n hz]
  obtain ⟨M,hM,hCap⟩ := exists_norm_le_closed_coordinateStrip u w v hvw hu.continuousOn huP
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 1 M)
  refine ⟨N₀,fun N hN E => ?_⟩
  have hNR : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := (le_max_left _ _).trans (hN₀.le.trans hNR)
  have hNM : M < (N : ℝ) := ((le_max_right _ _).trans_lt hN₀).trans_le hNR
  have hN₂ : M < (N : ℝ)^2 := by
    nlinarith only [hNM,mul_nonneg (sub_nonneg.mpr hN₁) (zero_le_one.trans hN₁)]
  let C : ℂ := (((N : ℝ)^2 : ℝ) : ℂ)
  let q := complexPrimitiveMatchingFactor N α
  let B := complexPrimitiveNormalizedField N α G
  have hC : ‖C‖ = (N : ℝ)^2 := by
    dsimp only [C]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (N : ℝ))]
  have hV (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip v) : z ∈ coordinateStrip w :=
    fun i => (hz i).trans (hvw i)
  have hq : AnalyticOnNhd ℂ q (coordinateStrip v) := fun z hz =>
    analyticAt_const.add (analyticAt_const.mul (hα z (hV z hz)))
  have hq₀ (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip v) : q z ≠ 0 := by
    have hDen : C+u z ≠ 0 := by
      intro he
      have hTriangle := norm_sub_norm_le C (-u z)
      rw [sub_neg_eq_add,norm_neg,hC,he,norm_zero] at hTriangle
      have hM' := hCap z (fun i => (hz i).le)
      linarith only [hTriangle,hM',hN₂]
    have he : C+u z = q z*u z := by
      change C+(α z)⁻¹ = (1+C*α z)*(α z)⁻¹
      rw [add_mul,one_mul,mul_assoc,mul_inv_cancel₀ (hα₀ z (hV z hz)),mul_one,add_comm]
    intro hzQ
    exact hDen (by rw [he,hzQ,zero_mul])
  have hqP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip v) :
      q (z+(fun i => (n i : ℂ))) = q z := by
    change 1+C*α (z+(fun i => (n i : ℂ))) = 1+C*α z
    rw [hαP z n (hV z hz)]
  have hB (i j : Fin 3) : AnalyticOnNhd ℂ (fun z => B z i j) (coordinateStrip v) := by
    intro z hz
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact analyticAt_const.sub ((hq z hz).inv (hq₀ z hz))
    · exact analyticAt_const
    · exact analyticAt_const
    · have hCoord : AnalyticAt ℂ (fun y : Fin 3 → ℂ => y 0) z :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)).analyticAt z
      exact (hG i j _ (hV z hz 0)).comp (f := fun y : Fin 3 → ℂ => y 0) (x := z) hCoord
  have hBP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip v) :
      B (z+(fun i => (n i : ℂ))) = B z := by
    funext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · change 1-(q (z+(fun i => (n i : ℂ))))⁻¹ = 1-(q z)⁻¹
      rw [hqP z n hz]
    · rfl
    · rfl
    · change G (z 0+(n 0 : ℂ)) i j = G (z 0) i j
      rw [hGP _ (hV z hz 0)]
  have hqReal (x : Phase) :
      q (complexPhasePoint x) = ((1+(N : ℝ)^2*αreal (torusProjection x) : ℝ) : ℂ) := by
    change 1+C*α (complexPhasePoint x) = _
    rw [hαR x,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
  have hRealPos (x : Cell) : 0 < 1+(N : ℝ)^2*αreal x := by
    have hp := hαPos x
    positivity
  let U := coordinateStrip v ∩ {z | 0 < (q z).re}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem ((isOpen_coordinateStrip v).mem_nhds hz.1)
      ((Complex.continuous_re.continuousAt.comp (hq z hz.1).continuousAt) (Ioi_mem_nhds hz.2))
  have hRU (x : Phase) : complexPhasePoint x ∈ U := by
    refine ⟨fun i => ?_,?_⟩
    · simpa only [complexPhasePoint,Complex.ofReal_im,abs_zero] using (hρ i).trans_lt (hρv i)
    · change 0 < (q (complexPhasePoint x)).re
      rw [hqReal,Complex.ofReal_re]
      exact hRealPos _
  have hUsub : U ⊆ coordinateStrip v := inter_subset_left
  let f := matchedHalfDensity (primitiveScaledProfile N αreal) 1
  have hFreal (x : Phase) : analyticHalfDensity q (complexPhasePoint x) =
      (f (torusProjection x) : ℂ) := by
    rw [analyticHalfDensity,hqReal]
    change (((1+(N : ℝ)^2*αreal (torusProjection x) : ℝ) : ℂ)^(1/2 : ℂ)) = _
    simp only [f,matchedHalfDensity,primitiveScaledProfile,one_mul]
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (hRealPos _).le,Complex.ofReal_div]
    simp only [Complex.ofReal_one,Complex.ofReal_ofNat]
  have hBreal (x : Phase) (i j : Fin 3) :
      B (complexPhasePoint x) i j = (primitiveNormalizedField N αreal Greal (torusProjection x) i j : ℂ) := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · change 1-(q (complexPhasePoint x))⁻¹ = ((1-(1+(N : ℝ)^2*αreal (torusProjection x))⁻¹ : ℝ) : ℂ)
      rw [hqReal,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv]
    · exact Complex.ofReal_zero.symm
    · exact Complex.ofReal_zero.symm
    · exact hGR (x 0) i j
  let S := zeroFreeGaugeAnalyticSymbol q B E
  have hS := analyticOnNhd_zeroFreeGaugeAnalyticSymbol q B E _ hq hq₀ hB
  have hSP := zeroFreeGaugeAnalyticSymbol_lattice_add q B E v hq hq₀ hB hqP hBP
  refine ⟨hS,hSP,fun x => ?_,exists_norm_le_closed_coordinateStrip S v ρ hρv hS.continuousOn hSP⟩
  have hqU := hq.mono hUsub
  have hBU (i j : Fin 3) := (hB i j).mono hUsub
  have hRe (z : Fin 3 → ℂ) (hz : z ∈ U) : 0 < (q z).re := hz.2
  change S (complexPhasePoint x) = _
  rw [show S (complexPhasePoint x) = _ from
    zeroFreeGaugeAnalyticSymbol_eq_stretchedGaugeAnalyticSymbol q B E U hU hqU hRe hBU _ (hRU x)]
  exact stretchedGaugeAnalyticSymbol_eq_physical_at_real q B f
    (primitiveNormalizedField N αreal Greal) E U hRU hqU hRe hBU hFreal hBreal x

end PeriodicAcoustic.Class70
