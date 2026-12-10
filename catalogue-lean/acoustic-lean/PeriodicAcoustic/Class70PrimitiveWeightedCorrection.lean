import PeriodicAcoustic.Class70PrimitivePeriod
import PeriodicAcoustic.Class70StripWeightedNorm
import PeriodicAcoustic.Class70StripCompactBounds

/-! The normalized primitive tensor differs from its layered reference
by an inverse-quadratic error in the analytic Fourier norm. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

def primitiveLayeredReference (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) : Field :=
  fun x => layeredBlock 1 0 (G (x 0))

theorem exists_primitiveAxialCorrection_anisotropic_bound
    (αreal : Cell → ℝ) (hαCont : Continuous αreal) (hαRealPos : ∀ x, 0 < αreal x)
    (α : (Fin 3 → ℂ) → ℂ) (w v ρ : Fin 3 → ℝ)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hα₀ : ∀ z ∈ coordinateStrip w, α z ≠ 0)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      α (z+(fun i => (n i : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (stripHeightLift 0 x) = (αreal (torusProjection x) : ℂ))
    (hρ : ∀ i, 0 ≤ ρ i) (hρv : ∀ i, ρ i < v i) (hvw : ∀ i, v i < w i)
    (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hη₀ : η₀+δ ≤ (2*Real.pi)*ρ 0) (hη : ∀ j, η j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ N₀ : ℕ, ∃ K ≥ 0, ∀ N ≥ N₀,
      let c := mFourierCoeff (fun x : Cell => (-((1+(N : ℝ)^2*αreal x)⁻¹) : ℝ) : Cell → ℂ)
      Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖c n‖) ∧
        anisotropicAnalyticNorm η₀ η c ≤ K/(N : ℝ)^2 := by
  let u (z : Fin 3 → ℂ) := (α z)⁻¹
  have hu : AnalyticOnNhd ℂ u (coordinateStrip w) := fun z hz => (hα z hz).inv (hα₀ z hz)
  have huP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
      u (z+(fun i => (n i : ℂ))) = u z := by
    change (α (z+(fun i => (n i : ℂ))))⁻¹ = (α z)⁻¹
    rw [hαP z n hz]
  obtain ⟨M,hM,hCap⟩ := exists_norm_le_closed_coordinateStrip u w v hvw hu.continuousOn huP
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 1 (2*M))
  obtain ⟨L,hL,hNorm⟩ := exists_anisotropicAnalyticNorm_le_of_coordinateStrip v ρ η₀ η δ
    hδ hρ hρv hη₀ hη
  refine ⟨N₀,2*M*L,by positivity,fun N hN => ?_⟩
  have hNR : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := (le_max_left _ _).trans (hN₀.le.trans hNR)
  have hN₂ : 2*M ≤ (N : ℝ)^2 := by
    have h : 2*M ≤ (N : ℝ) := (le_max_right _ _).trans (hN₀.le.trans hNR)
    nlinarith only [h,hN₁,mul_nonneg (sub_nonneg.mpr hN₁) (zero_le_one.trans hN₁)]
  let C : ℂ := (((N : ℝ)^2 : ℝ) : ℂ)
  have hC : ‖C‖ = (N : ℝ)^2 := by
    dsimp only [C]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (N : ℝ))]
  have hV (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip v) : z ∈ coordinateStrip w :=
    fun i => (hz i).trans (hvw i)
  have hDen (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip v) :
      (N : ℝ)^2/2 ≤ ‖C+u z‖ := by
    have hTriangle := norm_sub_norm_le C (-u z)
    rw [sub_neg_eq_add,norm_neg,hC] at hTriangle
    have hM' := hCap z (fun i => (hz i).le)
    linarith only [hTriangle,hM',hN₂]
  have hDen₀ (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip v) : C+u z ≠ 0 := by
    have hNPos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN₁
    exact norm_pos_iff.mp ((half_pos (sq_pos_of_pos hNPos)).trans_le (hDen z hz))
  let F (z : Fin 3 → ℂ) := -u z/(C+u z)
  have hF : AnalyticOnNhd ℂ F (coordinateStrip v) := by
    intro z hz
    exact (hu z (hV z hz)).neg.div (analyticAt_const.add (hu z (hV z hz))) (hDen₀ z hz)
  have hFP (i : Fin 3) (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip v) :
      F (z+Pi.single i 1) = F z := by
    let n : Fin 3 → ℤ := Pi.single i 1
    have he : (fun j => (n j : ℂ)) = Pi.single i 1 := by
      funext j
      by_cases hj : j = i <;> simp [n,hj]
    change -u (z+Pi.single i 1)/(C+u (z+Pi.single i 1)) = _
    rw [← he,huP z n (hV z hz)]
  have hFC (z : Fin 3 → ℂ) (hz : ∀ i, |(z i).im| ≤ ρ i) :
      ‖F z‖ ≤ 2*M/(N : ℝ)^2 := by
    have hz' : z ∈ coordinateStrip v := fun i => (hz i).trans_lt (hρv i)
    have hM' := hCap z (fun i => (hz' i).le)
    have hNPos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN₁
    change ‖-u z/(C+u z)‖ ≤ _
    rw [norm_div,norm_neg]
    calc
      _ ≤ M/((N : ℝ)^2/2) := div_le_div₀ hM.le hM' (half_pos (sq_pos_of_pos hNPos)) (hDen z hz')
      _ = _ := by ring
  let g (x : Cell) := ((-((1+(N : ℝ)^2*αreal x)⁻¹) : ℝ) : ℂ)
  have hOne (x : Cell) : 0 < 1+(N : ℝ)^2*αreal x := by
    have h := hαRealPos x
    positivity
  have hg : Continuous g := Complex.continuous_ofReal.comp
    (((continuous_const.add (continuous_const.mul hαCont)).inv₀ (fun x => (hOne x).ne')).neg)
  have hFR (x : Phase) : F (stripHeightLift 0 x) = g (torusProjection x) := by
    have hαpos := hαRealPos (torusProjection x)
    have hx : stripHeightLift 0 x ∈ coordinateStrip v := by
      intro i
      rw [stripHeightLift_im,Pi.zero_apply,abs_zero]
      exact (hρ i).trans_lt (hρv i)
    have hNonzero : (αreal (torusProjection x) : ℂ) ≠ 0 := by exact_mod_cast hαpos.ne'
    have he1 : (1 : ℂ)+C*(αreal (torusProjection x) : ℂ) ≠ 0 := by
      dsimp only [C]
      exact_mod_cast (hOne (torusProjection x)).ne'
    have he2 : C+(αreal (torusProjection x) : ℂ)⁻¹ ≠ 0 := by
      simpa only [u,hαR x] using hDen₀ _ hx
    change -(α (stripHeightLift 0 x))⁻¹/(C+(α (stripHeightLift 0 x))⁻¹) = _
    rw [hαR x]
    simp only [g,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_mul]
    change -(αreal (torusProjection x) : ℂ)⁻¹/(C+(αreal (torusProjection x) : ℂ)⁻¹) =
      -(1+C*(αreal (torusProjection x) : ℂ))⁻¹
    field_simp [hNonzero,he1,he2]
    ring
  obtain ⟨hSum,hBound⟩ := hNorm g hg F (2*M/(N : ℝ)^2) (by positivity) hFR hF hFP hFC
  exact ⟨hSum,hBound.trans_eq (by ring)⟩

theorem exists_primitiveNormalizedField_anisotropic_bound
    (αreal : Cell → ℝ) (hαCont : Continuous αreal) (hαRealPos : ∀ x, 0 < αreal x)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (α : (Fin 3 → ℂ) → ℂ) (w v ρ : Fin 3 → ℝ)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hα₀ : ∀ z ∈ coordinateStrip w, α z ≠ 0)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      α (z+(fun i => (n i : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (stripHeightLift 0 x) = (αreal (torusProjection x) : ℂ))
    (hρ : ∀ i, 0 ≤ ρ i) (hρv : ∀ i, ρ i < v i) (hvw : ∀ i, v i < w i)
    (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hη₀ : η₀+δ ≤ (2*Real.pi)*ρ 0) (hη : ∀ j, η j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ N₀ : ℕ, ∃ K ≥ 0, ∀ N ≥ N₀, ∀ i j : Fin 3,
      let c := mFourierCoeff (fun x : Cell =>
        ((primitiveNormalizedField N αreal G x i j-primitiveLayeredReference G x i j : ℝ) : ℂ))
      Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖c n‖) ∧
        anisotropicAnalyticNorm η₀ η c ≤ K/(N : ℝ)^2 := by
  obtain ⟨N₀,K,hK,hBound⟩ := exists_primitiveAxialCorrection_anisotropic_bound
    αreal hαCont hαRealPos α w v ρ hα hα₀ hαP hαR hρ hρv hvw η₀ η δ hδ hη₀ hη
  refine ⟨N₀,K,hK,fun N hN i j => ?_⟩
  have hZ (n : Index) : mFourierCoeff (fun _ : Cell => (0 : ℂ)) n = 0 := by
    simp [mFourierCoeff]
  have hZero :
      Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖mFourierCoeff (fun _ : Cell => (0 : ℂ)) n‖) ∧
        anisotropicAnalyticNorm η₀ η (mFourierCoeff (fun _ : Cell => (0 : ℂ))) ≤ K/(N : ℝ)^2 := by
    simp only [hZ,norm_zero,mul_zero,summable_zero,anisotropicAnalyticNorm,tsum_zero,true_and]
    positivity
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [primitiveNormalizedField,primitiveLayeredReference,layeredBlock,Fin.cases_zero,
      sub_right_comm (1 : ℝ) _ 1,sub_self,zero_sub] using hBound N hN
  all_goals
    simpa only [primitiveNormalizedField,primitiveLayeredReference,layeredBlock,Fin.cases_zero,
      Fin.cases_succ,sub_self,Complex.ofReal_zero] using hZero

end PeriodicAcoustic.Class70
