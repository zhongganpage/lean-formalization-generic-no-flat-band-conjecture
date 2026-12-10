import PeriodicAcoustic.Class70OpticalPreparedPencil

/-! The actual optical scalar correction is bounded at each energy on
smaller complex strips whose angular widths are independent of the winding. -/

noncomputable section

open UnitAddTorus Set

namespace PeriodicAcoustic.Class70

theorem exists_independentOpticalSymbol_uniformAngularStrip
    (αreal : Cell → ℝ) (u : Fin 2 → UnitAddCircle → ℝ) (hαPos : ∀ x, 0 < αreal x)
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
    (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip (angularStripWidths r a)))
    (hRP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      R (z+(fun j => (n j : ℂ))) = R z) :
    let G (j : Fin 2) := (O j).inverse
    let q := complexIndependentOpticalDensity A G α
    let α' := α ∘ complexAngularLift G
    let B' (N : ℕ) (z : Fin 3 → ℂ) (i j : Fin 3) :=
      complexIndependentOpticalReference B u N z i j+independentOpticalPrincipalError α R A G z i j
    ∃ s > 0, ∀ N : ℕ, 0 < N → ∃ w₀ > 0, w₀ ≤ a₀/(N : ℝ) ∧
      ∀ E : ℝ, let S := independentOpticalAnalyticSymbol q α' (B' N) E
        AnalyticOnNhd ℂ S (coordinateStrip (angularStripWidths w₀ (fun _ => s))) ∧
        ∃ M > 0, ∀ z : Fin 3 → ℂ,
          (∀ j, |(z j).im| ≤ angularStripWidths (w₀/2) (fun _ => s/2) j) → ‖S z‖ ≤ M := by
  intro G q α' B'
  have hG (j : Fin 2) := (O j).inverse_analyticOnNhd
  have hGP (j : Fin 2) := (O j).inverse_add_int
  have hMaps (j : Fin 2) := (O j).inverse_into
  have hMap := mapsTo_complexAngularLift G r a c hMaps
  have hαAnalytic : AnalyticOnNhd ℂ α' (coordinateStrip (angularStripWidths r c)) := by
    intro z hz
    exact (hα _ (hMap hz)).comp (analyticOnNhd_complexAngularLift G r c hG z hz)
  have hα'P (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip (angularStripWidths r c)) :
      α' (z+(fun i => (n i : ℂ))) = α' z := by
    change α (complexAngularLift G _) = α (complexAngularLift G z)
    rw [complexAngularLift_add_int G r c hGP z hz n,hαP _ n (hMap hz)]
  have hα'R (x : Phase) : 0 < (α' (complexPhasePoint x)).re := by
    change 0 < (α (complexAngularLift (fun j => (O j).inverse) (complexPhasePoint x))).re
    rw [complexAngularLift_agrees_real D O x,hαR,Complex.ofReal_re]
    exact hαPos _
  have hc' (j : Fin 3) : 0 < angularStripWidths r c j := Fin.cases hr hc j
  obtain ⟨t,ht,mα,hmα,hSubα,hLowerα⟩ := exists_positive_real_part_coordinateStrip
    (angularStripWidths r c) hc' α' hαAnalytic hα'P hα'R
  obtain ⟨v,hv,mq,hmq,hSubq,hq,hLowerq,hqP⟩ := exists_commonPositiveOpticalDensityStrip
    D O hA hA₀ hAP hAR hJ α αreal hαPos r hr hc hα hαP hαR
  let s := min t v
  have hs : 0 < s := lt_min ht hv
  refine ⟨s,hs,fun N hN => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let w₀ := min s (a₀/(N : ℝ))
  have hw₀ : 0 < w₀ := lt_min hs (div_pos ha₀ hNR)
  let w := angularStripWidths w₀ (fun _ => s)
  let ρ := angularStripWidths (w₀/2) (fun _ => s/2)
  have hHalf (j : Fin 3) : ρ j < w j := Fin.cases (half_lt_self hw₀) (fun _ => half_lt_self hs) j
  have hwS : coordinateStrip w ⊆ coordinateStrip (fun _ => s) := by
    intro z hz i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hz 0).trans_le (min_le_left _ _)
    · exact hz j.succ
  have hwT : coordinateStrip w ⊆ coordinateStrip (fun _ => t) :=
    fun _ hz i => (hwS hz i).trans_le (min_le_left _ _)
  have hwV : coordinateStrip w ⊆ coordinateStrip (fun _ => v) :=
    fun _ hz i => (hwS hz i).trans_le (min_le_right _ _)
  have hwC := hwV.trans hSubq
  have hqW : AnalyticOnNhd ℂ q (coordinateStrip w) := hq.mono hwV
  have hqPos (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : 0 < (q z).re :=
    hmq.trans_le (hLowerq z (hwV hz))
  have hαW := hαAnalytic.mono (hwT.trans hSubα)
  have hαBound (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : mα ≤ (α' z).re :=
    hLowerα z (hwT hz)
  have hαNe (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) : α' z ≠ 0 := by
    intro he
    have h := hαBound z hz
    rw [he,Complex.zero_re] at h
    exact hmα.not_ge h
  have hB' (i j : Fin 3) : AnalyticOnNhd ℂ (fun z => B' N z i j) (coordinateStrip w) := by
    intro z hz
    exact (analyticOnNhd_complexIndependentOpticalReference B u hN a₀ w
      (min_le_right _ _) hB i j z hz).add
        (analyticOnNhd_independentOpticalPrincipalError A G r a c hA hG hMaps α R hα hα₀ hR
          i j z (hwC hz))
  have hB'P (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
      B' N (z+(fun i => (n i : ℂ))) = B' N z := by
    funext i j
    change complexIndependentOpticalReference B u N (z+(fun k => (n k : ℂ))) i j+
      independentOpticalPrincipalError α R A G (z+(fun k => (n k : ℂ))) i j = _
    rw [complexIndependentOpticalReference_lattice_add B u hN a₀ w
      (min_le_right _ _) hBP z hz n,
      independentOpticalPrincipalError_lattice_add A G r a c hMaps hAP hGP α R hαP hRP
        z (hwC hz) n i j]
  refine ⟨w₀,hw₀,min_le_right _ _,fun E => ?_⟩
  exact ⟨analyticOnNhd_independentOpticalAnalyticSymbol q α' (B' N) E _ hqW hqPos hαW hαNe hB',
    exists_independentOpticalAnalyticSymbol_strip_bound q α' (B' N) E w ρ hHalf
      hqW hqPos hB' (fun z n hz => hqP z n (hwV hz)) hB'P mα hmα hαBound⟩

end PeriodicAcoustic.Class70
