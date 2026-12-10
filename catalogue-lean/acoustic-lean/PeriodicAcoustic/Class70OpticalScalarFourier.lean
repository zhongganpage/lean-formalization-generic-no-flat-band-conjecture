import PeriodicAcoustic.Class70OpticalPhysicalScalarBound
import PeriodicAcoustic.Class70PhysicalScalarFourier
import PeriodicAcoustic.Class70ZeroFreeGauge

/-! The actual fixed-energy scalar from the independent-profile optical
change has a finite weighted Fourier norm at fixed angular widths. -/

noncomputable section

open UnitAddTorus Set MeasureTheory
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

def independentOpticalPhysicalSymbol
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)} (D : AngularOpticalDisplacement C)
    (αreal : Cell → ℝ) (B : Field) (E : ℝ) (x : Cell) : ℂ :=
  let f := independentOpticalHalfDensity D αreal
  (-(E : ℂ))/(αreal (displacementMap D.inverse x) : ℂ) -
    (∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ)

theorem exists_independentOpticalPhysicalSymbol_anisotropic_norm
    (αreal : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (hαPos : ∀ x, 0 < αreal x)
    {C : ∀ j, AxialOpticalChart (independentOpticalJacobian u j)}
    (D : AngularOpticalDisplacement C)
    {A : Fin 2 → ℂ → ℂ} {a c : Fin 2 → ℝ}
    (O : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (c j))
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hA₀ : ∀ j z, z ∈ opticalStrip (a j) → A j z ≠ 0)
    (hAP : ∀ j z, z ∈ opticalStrip (a j) → ∀ n : ℤ, A j (z+(n : ℂ)) = A j z)
    (hAR : ∀ j (t : ℝ), A j t = (independentOpticalJacobian u j t : ℂ))
    (hJ : ∀ j (t : ℝ), 0 < independentOpticalJacobian u j t)
    (α : (Fin 3 → ℂ) → ℂ) (r : ℝ) (hr : 0 < r) (hc : ∀ j, 0 < c j)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip (angularStripWidths r a)))
    (hα₀ : ∀ z ∈ coordinateStrip (angularStripWidths r a), α z ≠ 0)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      α (z+(fun j => (n j : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (B : Fin 2 → ℂ → ℂ) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hB : ∀ j, AnalyticOnNhd ℂ (B j) (opticalStrip a₀))
    (hBP : ∀ j z, z ∈ opticalStrip a₀ → ∀ n : ℤ, B j (z+(n : ℂ)) = B j z)
    (hBR : ∀ j (t : ℝ), B j t = (b j t : ℂ))
    (Rreal : Field) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip (angularStripWidths r a)))
    (hRP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      R (z+(fun j => (n j : ℂ))) = R z)
    (hRR : ∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ)) :
    ∃ s > 0, ∀ N : ℕ, 0 < N → ∃ w₀ > 0, w₀ ≤ a₀/(N : ℝ) ∧
      ∀ (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ), 0 < δ →
      η₀+δ ≤ Real.pi*w₀ → (∀ j, η j+δ ≤ Real.pi*s) → ∀ E : ℝ,
      let V := independentOpticalPhysicalSymbol D αreal (perturbedOpticalReference D αreal b u N Rreal) E
      Continuous V ∧ Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖mFourierCoeff V n‖) := by
  let G (j : Fin 2) := (O j).inverse
  let q := complexIndependentOpticalDensity A G α
  let α' := α ∘ complexAngularLift G
  have hG (j : Fin 2) := (O j).inverse_analyticOnNhd
  have hGP (j : Fin 2) := (O j).inverse_add_int
  have hMaps (j : Fin 2) := (O j).inverse_into
  have hMap := mapsTo_complexAngularLift G r a c hMaps
  obtain ⟨s₁,hs₁,hScalar⟩ := exists_independentOpticalSymbol_uniformAngularStrip
    αreal u hαPos D O hA hA₀ hAP hAR hJ α r hr hc hα hα₀ hαP hαR B a₀ ha₀ hB hBP R hR hRP
  obtain ⟨s₂,hs₂,m,hm,hSub,hq,hqLower,hqP⟩ := exists_commonPositiveOpticalDensityStrip
    D O hA hA₀ hAP hAR hJ α αreal hαPos r hr hc hα hαP hαR
  let s := min s₁ s₂
  have hs : 0 < s := lt_min hs₁ hs₂
  refine ⟨s,hs,fun N hN => ?_⟩
  obtain ⟨w₁,hw₁,hw₁N,hS₁⟩ := hScalar N hN
  let w₀ := min w₁ s₂
  have hw₀ : 0 < w₀ := lt_min hw₁ hs₂
  have hw₀N : w₀ ≤ a₀/(N : ℝ) := (min_le_left _ _).trans hw₁N
  let w := angularStripWidths w₀ (fun _ => s)
  let ρ := angularStripWidths (w₀/2) (fun _ => s/2)
  have hρ (i : Fin 3) : 0 ≤ ρ i := Fin.cases (half_pos hw₀).le (fun _ => (half_pos hs).le) i
  have hρw (i : Fin 3) : ρ i < w i := Fin.cases (half_lt_self hw₀) (fun _ => half_lt_self hs) i
  have hw₁' (i : Fin 3) : w i ≤ angularStripWidths w₁ (fun _ => s₁) i :=
    Fin.cases (min_le_left _ _) (fun _ => min_le_left _ _) i
  have hw₂ : coordinateStrip w ⊆ coordinateStrip (fun _ => s₂) := by
    intro z hz i
    exact (hz i).trans_le (show w i ≤ s₂ from Fin.cases (min_le_right _ _) (fun _ => min_le_right _ _) i)
  have hwC := hw₂.trans hSub
  have hqW : AnalyticOnNhd ℂ q (coordinateStrip w) := hq.mono hw₂
  have hqPos (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : 0 < (q z).re :=
    hm.trans_le (hqLower z (hw₂ hz))
  have hqNe (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : q z ≠ 0 := by
    intro he
    have h := hqPos z hz
    rw [he,Complex.zero_re] at h
    exact (lt_irrefl 0) h
  let B' (z : Fin 3 → ℂ) (i j : Fin 3) :=
    complexIndependentOpticalReference B u N z i j+independentOpticalPrincipalError α R A G z i j
  let Bphys := perturbedOpticalReference D αreal b u N Rreal
  have hB' (i j : Fin 3) : AnalyticOnNhd ℂ (fun z => B' z i j) (coordinateStrip w) := by
    intro z hz
    exact (analyticOnNhd_complexIndependentOpticalReference B u hN a₀ w hw₀N hB i j z hz).add
      (analyticOnNhd_independentOpticalPrincipalError A G r a c hA hG hMaps α R hα hα₀ hR
        i j z (hwC hz))
  have hB'P (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
      B' (z+(fun i => (n i : ℂ))) = B' z := by
    funext i j
    change complexIndependentOpticalReference B u N (z+(fun k => (n k : ℂ))) i j+
      independentOpticalPrincipalError α R A G (z+(fun k => (n k : ℂ))) i j = _
    rw [complexIndependentOpticalReference_lattice_add B u hN a₀ w hw₀N hBP z hz n,
      independentOpticalPrincipalError_lattice_add A G r a c hMaps hAP hGP α R hαP hRP
        z (hwC hz) n i j]
  have hα'P (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
      α' (z+(fun i => (n i : ℂ))) = α' z := by
    change α (complexAngularLift G _) = α (complexAngularLift G z)
    rw [complexAngularLift_add_int G r c hGP z (hwC hz) n,hαP _ n (hMap (hwC hz))]
  have hU (x : Phase) : complexPhasePoint x ∈ coordinateStrip w := by
    intro i
    simpa only [complexPhasePoint,Complex.ofReal_im,abs_zero] using (hρ i).trans_lt (hρw i)
  have hαreal' (x : Phase) :
      α' (complexPhasePoint x) = (αreal (displacementMap D.inverse (torusProjection x)) : ℂ) := by
    change α (complexAngularLift (fun j => (O j).inverse) (complexPhasePoint x)) = _
    rw [complexAngularLift_agrees_real D O x,hαR,displacementLift_descends]
  have hBreal' (x : Phase) (i j : Fin 3) :
      B' (complexPhasePoint x) i j = (Bphys (torusProjection x) i j : ℂ) := by
    simp only [B',Bphys,perturbedOpticalReference,Complex.ofReal_add,
      complexIndependentOpticalReference_agrees_real B b u N hBR x i j]
    exact congrArg (fun e : ℂ => (independentOpticalReference b u N (torusProjection x) i j : ℂ)+e)
      (independentOpticalPrincipalError_agrees_real D O hAR α R αreal Rreal hαR hRR x i j)
  refine ⟨w₀,hw₀,hw₀N,fun η₀ η δ hδ hη₀ hη E => ?_⟩
  let S := independentOpticalAnalyticSymbol q α' B' E
  let V := independentOpticalPhysicalSymbol D αreal Bphys E
  obtain ⟨hS,M,hM,hCap⟩ := hS₁ E
  have hSW : AnalyticOnNhd ℂ S (coordinateStrip w) := hS.mono (fun _ hz i => (hz i).trans_le (hw₁' i))
  have hCap' (z : Fin 3 → ℂ) (hz : ∀ i, |(z i).im| ≤ ρ i) : ‖S z‖ ≤ M := by
    apply hCap z
    intro i
    exact (hz i).trans (show ρ i ≤ angularStripWidths (w₁/2) (fun _ => s₁/2) i from
      Fin.cases (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
        (fun _ => div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two) i)
  have hS' (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) :
      S z = zeroFreeGaugeAnalyticSymbol q B' 0 z-(E : ℂ)/α' z := by
    change stretchedGaugeAnalyticSymbol q B' 0 z-(E : ℂ)/α' z = _
    rw [zeroFreeGaugeAnalyticSymbol_eq_stretchedGaugeAnalyticSymbol q B' 0 _
      (isOpen_coordinateStrip w) hqW hqPos hB' z hz]
  have hSP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
      S (z+(fun i => (n i : ℂ))) = S z := by
    have hz' : z+(fun i => (n i : ℂ)) ∈ coordinateStrip w := by
      intro i
      simpa only [Pi.add_apply,Complex.add_im,Complex.intCast_im,add_zero] using hz i
    rw [hS' _ hz',hS' z hz,hα'P z n hz,
      zeroFreeGaugeAnalyticSymbol_lattice_add q B' 0 w hqW hqNe hB'
        (fun y k hy => hqP y k (hw₂ hy)) hB'P z n hz]
  have hSR (x : Phase) : S (complexPhasePoint x) = V (torusProjection x) :=
    independentOpticalAnalyticSymbol_eq_physical_at_real q α' B'
      (independentOpticalHalfDensity D αreal) (αreal ∘ displacementMap D.inverse) Bphys E
      (coordinateStrip w) hU hqW hqPos hB'
      (independentOpticalHalfDensity_agrees_complex D O hAR hJ α αreal hαPos hαR) hBreal' hαreal' x
  have hη₀' : η₀+δ ≤ (2*Real.pi)*ρ 0 := hη₀.trans_eq (by change _ = (2*Real.pi)*(w₀/2); ring)
  have hη' (j : Fin 2) : η j+δ ≤ (2*Real.pi)*ρ j.succ :=
    (hη j).trans_eq (by change _ = (2*Real.pi)*(s/2); ring)
  obtain ⟨K,_,hFinal⟩ := exists_physicalScalar_anisotropicNorm_bound w ρ η₀ η δ hδ hρ hρw hη₀' hη'
  obtain ⟨hV,hSum,_⟩ := hFinal S V M hM.le hSW hSP hSR hCap'
  exact ⟨hV,hSum⟩

/-- Transfer a real-phase omission for the exact normalized scalar
pencil back to the original additive perturbation. -/
theorem noFlatOn_independentProfilePerturbation_of_opticalOmissions
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hα : ContDiff ℝ ∞ (α ∘ torusProjection)) (hαPos : ∀ x, 0 < α x)
    (hb : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => b j t)) (huPos : ∀ j z, 0 < u j z)
    {C : ∀ j, AxialOpticalChart (independentOpticalJacobian u j)}
    (D : AngularOpticalDisplacement C) (R : Field)
    (hR : ∀ x i j, R x i j = R x j i)
    (hRsm : ∀ i j, SmoothPeriodicScalar (fun x => (normalizedAngularPrincipalError D α R x i j : ℂ)))
    (I : Set ℝ)
    (hOmit : ∀ E ∈ I, ∀ W : CellL2 →L[ℂ] CellL2,
      (∀ v, ∀ᵐ x ∂(volume : Measure Cell),
        W v x = independentOpticalPhysicalSymbol D α (perturbedOpticalReference D α b u N R) E x*v x) →
      ∃ k, ¬ PresentWithPotential (perturbedOpticalReference D α b u N R) W k 0) :
    NoFlatOn (independentProfileField α b u N+R) I := by
  intro E hE
  obtain ⟨W,hGauge,hSymbol⟩ := independentProfile_perturbation_present_iff_opticalReference
    α b u N hα hαPos hb huPos D R E hR hRsm
  obtain ⟨k,hk⟩ := hOmit E hE W hSymbol
  exact ⟨k,fun hp => hk ((hGauge k).mp hp)⟩

end PeriodicAcoustic.Class70
