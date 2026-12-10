import PeriodicAcoustic.Class70OpticalAnalyticInputs
import PeriodicAcoustic.Class70OpticalCommonDensity

/-! At every energy, the actual perturbed weak fiber reduces to the
normalized reference with a holomorphic scalar on fixed angular widths. -/

noncomputable section

open UnitAddTorus MeasureTheory Filter Set
open scoped ContDiff Matrix BigOperators

namespace PeriodicAcoustic.Class70

attribute [local instance] circleHaarMeasureSpace

theorem complexIndependentOpticalReference_lattice_add
    (B : Fin 2 → ℂ → ℂ) (u : Fin 2 → UnitAddCircle → ℝ) {N : ℕ} (hN : 0 < N)
    (a : ℝ) (w : Fin 3 → ℝ) (hWidth : w 0 ≤ a/(N : ℝ))
    (hB : ∀ j z, z ∈ opticalStrip a → ∀ n : ℤ, B j (z+(n : ℂ)) = B j z)
    (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) (n : Fin 3 → ℤ) :
    complexIndependentOpticalReference B u N (z+(fun i => (n i : ℂ))) =
      complexIndependentOpticalReference B u N z := by
  have hScaled : (N : ℂ)*z 0 ∈ opticalStrip a :=
    abs_lt.mp (Class22.natScale_im_abs_lt_of_im_abs_lt_div hN ((hz 0).trans_le hWidth))
  have hScale : (N : ℂ)*(z 0+(n 0 : ℂ)) = (N : ℂ)*z 0+(((N : ℤ)*n 0 : ℤ) : ℂ) := by
    simp only [mul_add,Int.cast_mul,Int.cast_natCast]
  unfold complexIndependentOpticalReference
  apply congrArg Matrix.diagonal
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change B j ((N : ℂ)*(z 0+(n 0 : ℂ)))/(independentOpticalLength u j : ℂ)^2 = _
    rw [hScale,hB j _ hScaled,Fin.cases_succ]

/-- The admissible angular width is selected from the optical charts
and their half-density before any axial winding or energy is chosen. -/
theorem exists_analyticOpticalPerturbation_pencil
    (αreal : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ)
    (hαreal : ContDiff ℝ ∞ (αreal ∘ torusProjection)) (hαPos : ∀ x, 0 < αreal x)
    (hb : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => b j t)) (huPos : ∀ j z, 0 < u j z)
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
    (hBR : ∀ j (t : ℝ), B j t = (b j t : ℂ))
    (Rreal : Field) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (hRS : ∀ x i j, Rreal x i j = Rreal x j i)
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip (angularStripWidths r a)))
    (hRR : ∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ)) :
    ∃ s > 0, ∀ N : ℕ, 0 < N →
      ∃ w₀ > 0, w₀ ≤ a₀/(N : ℝ) ∧ ∀ E : ℝ,
      ∃ S : (Fin 3 → ℂ) → ℂ, ∃ W : CellL2 →L[ℂ] CellL2,
        AnalyticOnNhd ℂ S (coordinateStrip (angularStripWidths w₀ (fun _ => s))) ∧
        (∀ k, Present (independentProfileField αreal b u N+Rreal) k E ↔
          PresentWithPotential (perturbedOpticalReference D αreal b u N Rreal) W k 0) ∧
        ∀ v, ∀ᵐ x ∂(volume : Measure Cell), ∀ y : Phase, torusProjection y = x →
          W v x = S (complexPhasePoint y)*v x := by
  let G (j : Fin 2) := (O j).inverse
  let q := complexIndependentOpticalDensity A G α
  let α' := α ∘ complexAngularLift G
  have hG (j : Fin 2) := (O j).inverse_analyticOnNhd
  have hMaps (j : Fin 2) := (O j).inverse_into
  have hMap := mapsTo_complexAngularLift G r a c hMaps
  obtain ⟨s,hs,m,hm,hSub,hq,hqBound,_hqP⟩ := exists_commonPositiveOpticalDensityStrip
    D O hA hA₀ hAP hAR hJ α αreal hαPos r hr hc hα hαP hαR
  have hRsm := normalizedAngularPrincipalError_smooth_of_analytic
    D O hA hAR α αreal r hr hc hα hα₀ hαR Rreal R hR hRR
  refine ⟨s,hs,fun N hN => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let w₀ := min s (a₀/(N : ℝ))
  have hw₀ : 0 < w₀ := lt_min hs (div_pos ha₀ hNR)
  let w := angularStripWidths w₀ (fun _ => s)
  have hw (j : Fin 3) : 0 < w j := Fin.cases hw₀ (fun _ => hs) j
  have hwS : coordinateStrip w ⊆ coordinateStrip (fun _ => s) := by
    intro z hz i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hz 0).trans_le (min_le_left _ _)
    · exact hz j.succ
  let B' (z : Fin 3 → ℂ) (i j : Fin 3) :=
    complexIndependentOpticalReference B u N z i j+independentOpticalPrincipalError α R A G z i j
  let Bphys := perturbedOpticalReference D αreal b u N Rreal
  have hα' : AnalyticOnNhd ℂ α' (coordinateStrip w) := by
    intro z hz
    have hz' := hSub (hwS hz)
    exact (hα _ (hMap hz')).comp (analyticOnNhd_complexAngularLift G r c hG _ hz')
  have hα'₀ (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : α' z ≠ 0 :=
    hα₀ _ (hMap (hSub (hwS hz)))
  have hB' (i j : Fin 3) : AnalyticOnNhd ℂ (fun z => B' z i j) (coordinateStrip w) := by
    intro z hz
    exact (analyticOnNhd_complexIndependentOpticalReference B u hN a₀ w
      (min_le_right _ _) hB i j z hz).add
        (analyticOnNhd_independentOpticalPrincipalError A G r a c hA hG hMaps α R hα hα₀ hR
          i j z (hSub (hwS hz)))
  have hqW : AnalyticOnNhd ℂ q (coordinateStrip w) := hq.mono hwS
  have hqPos (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : 0 < (q z).re :=
    hm.trans_le (hqBound z (hwS hz))
  have hU (x : Phase) : complexPhasePoint x ∈ coordinateStrip w := by
    intro i
    simpa only [complexPhasePoint,Complex.ofReal_im,abs_zero] using hw i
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
  refine ⟨w₀,hw₀,min_le_right _ _,fun E => ?_⟩
  obtain ⟨W,hP,hSym⟩ := independentProfile_perturbation_present_iff_opticalReference
    αreal b u N hαreal hαPos hb huPos D Rreal E hRS hRsm
  let S := independentOpticalAnalyticSymbol q α' B' E
  refine ⟨S,W,analyticOnNhd_independentOpticalAnalyticSymbol q α' B' E _ hqW hqPos
    hα' hα'₀ hB',hP,fun v => ?_⟩
  filter_upwards [hSym v] with x hx
  intro y hy
  rw [← hy] at hx ⊢
  rw [hx]
  exact congrArg (fun t : ℂ => t*v (torusProjection y))
    (independentOpticalAnalyticSymbol_eq_physical_at_real q α' B'
      (independentOpticalHalfDensity D αreal) (αreal ∘ displacementMap D.inverse) Bphys E
      (coordinateStrip w) hU hqW hqPos hB'
      (independentOpticalHalfDensity_agrees_complex D O hAR hJ α αreal hαPos hαR)
      hBreal' hαreal' y).symm

end PeriodicAcoustic.Class70

