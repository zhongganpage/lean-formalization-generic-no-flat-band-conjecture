import PeriodicAcoustic.Class42LayeredFastMatrixClearance
import PeriodicAcoustic.Class39OpticalMultiplier
import PeriodicAcoustic.Class41LayeredShiftClearance

/-! Joining slow and fast physical compressions at the same phase.
The energy cutoff and winding degree carry separate eventual filters. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class38 Class39 Class41 Class43

theorem finiteOmittedAxialMatrix_add
    (N : ℕ) (rows : Finset ℤ) (A B : AxialBlockFamily) :
    finiteOmittedAxialMatrix N rows (A+B) =
      finiteOmittedAxialMatrix N rows A + finiteOmittedAxialMatrix N rows B := by
  unfold finiteOmittedAxialMatrix
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · simp only [projectedAxialBlock,Pi.add_apply,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
  · exact (add_zero _).symm

theorem finiteOmittedAxialMatrix_add_profiles
    (N : ℕ) (s : ℂ) (rows : Finset ℤ)
    (d₀ U₀ d₁ U₁ : Cell → ℝ) (hd₀ : Continuous d₀) (hU₀ : Continuous U₀)
    (hd₁ : Continuous d₁) (hU₁ : Continuous U₁)
    (hd : Continuous (d₀+d₁)) (hU : Continuous (U₀+U₁)) :
    finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks s (axialProfileMultiplier (d₀+d₁) hd) (axialProfileMultiplier (U₀+U₁) hU)) =
      finiteOmittedAxialMatrix N rows (class39OmittedBlocks s (axialProfileMultiplier d₀ hd₀)
        (axialProfileMultiplier U₀ hU₀)) +
      finiteOmittedAxialMatrix N rows (class39OmittedBlocks s (axialProfileMultiplier d₁ hd₁)
        (axialProfileMultiplier U₁ hU₁)) := by
  have hdadd : axialProfileMultiplier (d₀+d₁) hd =
      axialProfileMultiplier d₀ hd₀ + axialProfileMultiplier d₁ hd₁ :=
    axialProfileMultiplier_add d₀ d₁ hd₀ hd₁ hd
  have hUadd : axialProfileMultiplier (U₀+U₁) hU =
      axialProfileMultiplier U₀ hU₀ + axialProfileMultiplier U₁ hU₁ :=
    axialProfileMultiplier_add U₀ U₁ hU₀ hU₁ hU
  rw [hdadd,hUadd]
  rw [← finiteOmittedAxialMatrix_add]
  congr 1
  funext r m
  simp only [class39OmittedBlocks, Pi.add_apply, smul_add]
  abel

/-- The large-energy slow exceptional set is chosen before selecting
the fast phase. The threshold is independent of the winding degree. -/
theorem eventually_exists_layeredSlowFastOmittedMatrix_clearance
    (F B : UnitAddCircle → ℝ)
    {a : ℝ} (ha : 0 < a) (hBa : ∀ z, a ≤ B z) (hFa : ∀ z, a ≤ F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (N : ℕ) (s : ℂ) (rows : Finset ℤ) {L δ : ℝ} (_hL : 0 ≤ L)
    (d₀ U₀ : Cell → ℝ) (hd₀ : Continuous d₀) (hU₀ : Continuous U₀)
    (d₁ U₁ : ℕ → Cell → ℝ) (hd₁ : ∀ i, Continuous (d₁ i)) (hU₁ : ∀ i, Continuous (U₁ i))
    (hd : ∀ i, Continuous (d₀+d₁ i)) (hU : ∀ i, Continuous (U₀+U₁ i))
    (hSlow :
      let G := layeredTransverseMatrix B 0 F
      let K := finiteOmittedAxialMatrix N rows (class39OmittedBlocks s (axialProfileMultiplier d₀ hd₀)
        (axialProfileMultiplier U₀ hU₀))
      ∀ᶠ E : ℝ in atTop, ∃ bad : Set (ℝ × ℝ), MeasurableSet bad ∧
        volume bad ≤ ENNReal.ofReal ((2*Real.pi)^2/2) ∧
        ∀ p ≥ 0, ∀ (hell : RealElliptic (stationaryField (fun _ => p) G 0) a),
          E+L < p*(2*Real.pi)^2 →
          ∀ b ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi), b ∉ bad →
            let χ := finitePaddedShellProjection rows
              (fun r => (paddedTransverseRowShell G hG hGsym p ha hell ![b.1,b.2] 0 E L r).starProjection)
            ‖χ.comp (K.comp χ)‖ ≤ δ/2)
    (hFast :
      let G := layeredTransverseMatrix B 0 F
      ∀ᶠ i : ℕ in atTop, ∀ E ≥ 0, ∀ p ≥ 0,
        ∀ (hell : RealElliptic (stationaryField (fun _ => p) G 0) a),
        E+L < p*(2*Real.pi)^2 →
        ∀ bad : Set (ℝ × ℝ), MeasurableSet bad →
          volume bad ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
        ∃ b : ℝ × ℝ, b ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi) ∧ b ∉ bad ∧
          let χ := finitePaddedShellProjection rows
            (fun r => (paddedTransverseRowShell G hG hGsym p ha hell ![b.1,b.2] 0 E L r).starProjection)
          let K := finiteOmittedAxialMatrix N rows (class39OmittedBlocks s (axialProfileMultiplier (d₁ i) (hd₁ i))
            (axialProfileMultiplier (U₁ i) (hU₁ i)))
          ‖χ.comp (K.comp χ)‖ ≤ δ/2) :
    let G := layeredTransverseMatrix B 0 F
    ∀ᶠ z : ℝ × ℕ in (atTop : Filter ℝ) ×ˢ (atTop : Filter ℕ), ∀ E ∈ Ici z.1,
      ∃ (b : TransversePhase) (p : ℝ) (hell : RealElliptic (stationaryField (fun _ => p) G 0) a),
        let χ := finitePaddedShellProjection rows
          (fun r => (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L r).starProjection)
        let K := finiteOmittedAxialMatrix N rows
          (class39OmittedBlocks s (axialProfileMultiplier (d₀+d₁ z.2) (hd z.2))
            (axialProfileMultiplier (U₀+U₁ z.2) (hU z.2)))
        ‖χ.comp (K.comp χ)‖ ≤ δ := by
  dsimp only at hSlow hFast ⊢
  obtain ⟨T,hT⟩ := eventually_atTop.mp hSlow
  have hT' : ∀ᶠ T' : ℝ in atTop, max T 0 ≤ T' := eventually_ge_atTop _
  have hPair := hT'.prod_mk hFast
  filter_upwards [hPair] with z hz
  intro E hE
  have hE' : z.1 ≤ E := hE
  have hTE : T ≤ E := (le_max_left T 0).trans (hz.1.trans hE')
  have hEn : 0 ≤ E := (le_max_right T 0).trans (hz.1.trans hE')
  obtain ⟨bad,hbad,hArea,hSmall⟩ := hT E hTE
  obtain ⟨p,hp,hell,hPad⟩ := exists_layeredPadding_above_shell B F ha hBa hFa E L
  obtain ⟨b,hb,hOut,hFsmall⟩ := hz.2 E hEn p hp hell hPad bad hbad hArea
  have hSsmall := hSmall p hp hell hPad b hb hOut
  refine ⟨![b.1,b.2],p,hell,?_⟩
  rw [finiteOmittedAxialMatrix_add_profiles N s rows d₀ U₀ (d₁ z.2) (U₁ z.2)
      hd₀ hU₀ (hd₁ z.2) (hU₁ z.2) (hd z.2) (hU z.2),
    ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
  exact (norm_add_le _ _).trans ((add_le_add hSsmall hFsmall).trans (by linarith))

end PeriodicAcoustic.Class42
