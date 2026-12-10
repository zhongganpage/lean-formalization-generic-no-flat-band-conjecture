import PeriodicAcoustic.Class71WeightedHorizontalForm

/-! Positive horizontal tensors and the optimal stationary weight
admit exact continuous square factors. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class71

open Class43

attribute [local instance] circleHaarMeasureSpace

def opticalSqrtProfile (w : C(Cell,ℝ)) : C(Cell,ℝ) :=
  ⟨fun x => Real.sqrt (w x), w.continuous.sqrt⟩

def opticalInvProfile (w : C(Cell,ℝ)) (hw : ∀ x, w x ≠ 0) : C(Cell,ℝ) :=
  ⟨fun x => (w x)⁻¹, w.continuous.inv₀ hw⟩

theorem opticalSqrtProfile_sq (w : C(Cell,ℝ)) (hw : ∀ x, 0 ≤ w x) :
    opticalSqrtProfile w * opticalSqrtProfile w = w := by
  ext x
  exact Real.mul_self_sqrt (hw x)

theorem opticalInvSqrtProfile_mul (w : C(Cell,ℝ)) (hw : ∀ x, 0 < w x) :
    opticalInvProfile (opticalSqrtProfile w) (fun x => (Real.sqrt_pos.2 (hw x)).ne') *
      opticalSqrtProfile w = 1 := by
  ext x
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hw x)).ne'

def stationaryOpticalWeight (bbar ρ₀ : C(Cell,ℝ)) (hρ₀ : ∀ x, 0 < ρ₀ x) : C(Cell,ℝ) :=
  ⟨fun x => bbar x / ρ₀ x,bbar.continuous.div ρ₀.continuous (fun x => (hρ₀ x).ne')⟩

theorem stationaryOpticalWeight_pos (bbar ρ₀ : C(Cell,ℝ))
    (hbbar : ∀ x, 0 < bbar x) (hρ₀ : ∀ x, 0 < ρ₀ x) (x : Cell) :
    0 < stationaryOpticalWeight bbar ρ₀ hρ₀ x := div_pos (hbbar x) (hρ₀ x)

theorem stationaryOpticalWeight_mul (bbar ρ₀ : C(Cell,ℝ)) (hρ₀ : ∀ x, 0 < ρ₀ x) :
    stationaryOpticalWeight bbar ρ₀ hρ₀ * ρ₀ = bbar := by
  ext x
  exact div_mul_cancel₀ _ (hρ₀ x).ne'

theorem stationaryOpticalWeight_stationary (bbar ρ₀ : C(Cell,ℝ))
    (hbbar : AxiallyStationary bbar) (hs : AxiallyStationary ρ₀) (hρ₀ : ∀ x, 0 < ρ₀ x) :
    AxiallyStationary (stationaryOpticalWeight bbar ρ₀ hρ₀) := by
  intro x t
  change bbar (x+coordinateShift 0 t)/ρ₀ (x+coordinateShift 0 t) = bbar x/ρ₀ x
  rw [hbbar,hs]

theorem stationaryOpticalWeight_contDiff (bbar ρ₀ : C(Cell,ℝ))
    (hb : ContDiff ℝ ∞ (bbar ∘ torusProjection)) (hρ : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection))
    (hρ₀ : ∀ x, 0 < ρ₀ x) :
    ContDiff ℝ ∞ (stationaryOpticalWeight bbar ρ₀ hρ₀ ∘ torusProjection) :=
  hb.div hρ (fun x => (hρ₀ (torusProjection x)).ne')

theorem opticalHorizontalCholesky_diag_pos (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hpos : ∀ x (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (v i * v j))
    (x : Cell) : 0 < G 0 0 x := by
  have hvec : (![1,0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h' := congrFun h 0
    norm_num at h'
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_zero,zero_add,add_zero]
    using hpos x ![1,0] hvec

private theorem opticalHorizontalCholesky_residual_pos (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hs : ∀ i j, G i j = G j i)
    (hpos : ∀ x (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (v i * v j))
    (x : Cell) :
    0 < G 1 1 x - (G 0 1 x)^2 / G 0 0 x := by
  let v : Fin 2 → ℝ := ![-G 0 1 x / G 0 0 x,1]
  have hv : v ≠ 0 := by
    intro h
    have h' := congrFun h 1
    norm_num [v] at h'
  have h := hpos x v hv
  have ha := opticalHorizontalCholesky_diag_pos G hpos x
  have he :
      (∑ i, ∑ j, G i j x * (v i * v j)) = G 1 1 x - (G 0 1 x)^2 / G 0 0 x := by
    simp only [v,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,one_mul]
    rw [hs 1 0]
    field_simp [ha.ne']
    ring
  exact he ▸ h

private def opticalHorizontalCholesky_upperRight (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hpos : ∀ x (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (v i * v j)) : C(Cell,ℝ) :=
  ⟨fun x => G 0 1 x / Real.sqrt (G 0 0 x),
    (G 0 1).continuous.div (G 0 0).continuous.sqrt
      (fun x => (Real.sqrt_pos.2 (opticalHorizontalCholesky_diag_pos G hpos x)).ne')⟩

def opticalHorizontalCholesky (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hpos : ∀ x (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (v i * v j))
    (i j : Fin 2) : C(Cell,ℝ) :=
  let f := opticalHorizontalCholesky_upperRight G hpos
  if i = 0 then
    if j = 0 then opticalSqrtProfile (G 0 0) else f
  else
    if j = 0 then 0 else opticalSqrtProfile (G 1 1 - f*f)

theorem opticalHorizontalCholesky_factor (G : Fin 2 → Fin 2 → C(Cell,ℝ)) (hs : ∀ i j, G i j = G j i)
    (hpos : ∀ x (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (v i * v j))
    (j k : Fin 2) :
    G j k = ∑ i, opticalHorizontalCholesky G hpos i j * opticalHorizontalCholesky G hpos i k := by
  ext x
  have ha := opticalHorizontalCholesky_diag_pos G hpos x
  have hS := Real.sqrt_pos.2 ha
  have hdiv : G 0 1 x / Real.sqrt (G 0 0 x) * (G 0 1 x / Real.sqrt (G 0 0 x)) =
      (G 0 1 x)^2 / G 0 0 x := by
    rw [← pow_two,div_pow,Real.sq_sqrt ha.le]
  have hres : 0 ≤ G 1 1 x - G 0 1 x / Real.sqrt (G 0 0 x) * (G 0 1 x / Real.sqrt (G 0 0 x)) := by
    rw [hdiv]
    exact (opticalHorizontalCholesky_residual_pos G hs hpos x).le
  fin_cases j <;> fin_cases k
  · simpa [Fin.sum_univ_two,opticalHorizontalCholesky,opticalSqrtProfile]
      using (Real.mul_self_sqrt ha.le).symm
  · simp [Fin.sum_univ_two,opticalHorizontalCholesky,opticalSqrtProfile,opticalHorizontalCholesky_upperRight,
      hS.ne',mul_comm (Real.sqrt (G 0 0 x))]
  · change G 1 0 x = (∑ i, opticalHorizontalCholesky G hpos i 1 *
      opticalHorizontalCholesky G hpos i 0) x
    rw [hs 1 0]
    simp [opticalHorizontalCholesky,opticalSqrtProfile,opticalHorizontalCholesky_upperRight,hS.ne']
  · simp [Fin.sum_univ_two,opticalHorizontalCholesky,opticalSqrtProfile,opticalHorizontalCholesky_upperRight,
      Real.mul_self_sqrt hres]

end PeriodicAcoustic.Class71
