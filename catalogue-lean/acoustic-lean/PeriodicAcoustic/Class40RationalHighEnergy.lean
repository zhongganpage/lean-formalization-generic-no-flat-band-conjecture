import PeriodicAcoustic.Class40RationalCover
import PeriodicAcoustic.Class40ClosedSlopeChartPotential
import PeriodicAcoustic.Class40ZeroSlopeHighEnergy
import PeriodicAcoustic.WholeSpacePotentialLinearCovariance

/-! The high-energy omission theorem for rational closed slopes, in the
original four-derivative axial norm. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem transverseQuadratic_pos_of_floor (C : Matrix (Fin 2) (Fin 2) ℝ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (x : TransversePhase) (hx : x ≠ 0) : 0 < transverseQuadratic C x := by
  apply lt_of_lt_of_le (mul_pos hc₀ ?_) (hC x)
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h => hx (funext fun i => by fin_cases i <;> assumption)
    simpa only [h0,zero_pow (by decide : 2 ≠ 0),zero_add] using sq_pos_of_ne_zero h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)

/-- A rational slope can be removed on a marked torus cover, with no
change to the energy or to the axial derivative bounds. -/
theorem flatWithPotential_iff_rationalSlopeCover
    (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    (α : Cell → ℝ) (hα : Continuous α) (hαpos : ∀ x, 0 < α x)
    (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCpos : ∀ (z : TransversePhase), z ≠ 0 → 0 < transverseQuadratic C z)
    (V : Cell → ℝ) (hVc : Continuous V) (hV : BoundedPotential V) (E : ℝ) :
    (∀ k : Phase, PresentWithPotential (stationaryField α (fun _ => C) (rationalSlope q b))
      (potentialOperator V hV) k E) ↔
      ∀ k : Phase, PresentWithPotential
        (stationaryField (α ∘ rationalSlopeCoverCell q b)
          (scaleTransverseTensor (fun _ => C) ((q : ℝ)⁻¹^2)) 0)
        (potentialOperator (V ∘ rationalSlopeCoverCell q b)
          (continuous_boundedPotential (hVc.comp (rationalSlopeCoverCell_continuous q b)))) k E := by
  let F := rationalSlopeCoverCell q b
  let G := scaleTransverseTensor (fun _ => C) ((q : ℝ)⁻¹^2)
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq
  have hR := sq_pos_of_pos (inv_pos.mpr hqreal)
  have hGpos (y : TransverseCell) (z : TransversePhase) (hz : z ≠ 0) :
      0 < ∑ i, ∑ j, G y i j*(z i*z j) := by
    have he : (∑ i, ∑ j, G y i j*(z i*z j)) = ((q : ℝ)⁻¹^2)*transverseQuadratic C z := by
      simp only [G,scaleTransverseTensor,transverseQuadratic,Finset.mul_sum,mul_assoc]
    rw [he]
    exact mul_pos hR (hCpos z hz)
  have hA := stationaryField_continuous α (fun _ => C) (rationalSlope q b) hα
    (fun _ _ => continuous_const)
  have hB := stationaryField_continuous (α ∘ F) G 0
    (hα.comp (rationalSlopeCoverCell_continuous q b)) (fun _ _ => continuous_const)
  obtain ⟨a,ha,hellA⟩ := (positiveField_iff_uniform hA).mp
    (stationaryField_positive _ _ _ hαpos (fun _ => hCpos))
  obtain ⟨d,hd,hellB⟩ := (positiveField_iff_uniform hB).mp
    (stationaryField_positive _ G 0 (fun x => hαpos (F x)) hGpos)
  exact EuclideanLinearChart.flatWithPotential_iff_of_linear_cover
    (rationalSlopeCoverChart_conductivity q hq b α C)
    (continuous_boundedField hA) (continuous_boundedField hB) a d ha hd hellA hellB
    V (V ∘ F) hV (continuous_boundedPotential (hVc.comp (rationalSlopeCoverCell_continuous q b)))
    (fun x => (congrArg V (rationalSlopeCoverCell_chart q hq b x)).symm) E

theorem exists_highEnergy_smallError_of_rational_slope
    (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded 4 B α)
    (V : Cell → ℝ) (hVc : Continuous V) (hV : BoundedPotential V) (htrans : TransverseFunction V) :
    ∃ ε > 0, ∀ᶠ E : ℝ in atTop, ∀ (p : Cell → ℝ),
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α+p) (fun _ => C) (rationalSlope q b))
        (potentialOperator V hV) k E := by
  let F := rationalSlopeCoverCell q b
  let R : ℝ := (q : ℝ)⁻¹^2
  let C' : Matrix (Fin 2) (Fin 2) ℝ := fun i j => R*C i j
  let W := V ∘ F
  let hW := continuous_boundedPotential (hVc.comp (rationalSlopeCoverCell_continuous q b))
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq
  have hR : 0 < R := sq_pos_of_pos (inv_pos.mpr hqreal)
  have hsym : ∀ i j, C' i j = C' j i := fun i j => congrArg (R*·) (hCsym i j)
  have hC' (x : TransversePhase) : R*c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C' x := by
    have he : transverseQuadratic C' x = R*transverseQuadratic C x := by
      simp only [C',transverseQuadratic,Finset.mul_sum,mul_assoc]
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) hR.le
  obtain ⟨ε₀,hε₀,hTail⟩ := exists_highEnergy_smallError_of_constant_transverse C' hsym
    (mul_pos hR hc₀) hC' (α ∘ F) (rationalSlopeCoverCell_smooth_profile q hq b hα) ha hB
    (fun x => hFloor (F x)) (axialDerivativesBounded_rationalSlopeCoverCell hBudget q b)
    W hW (transverseFunction_rationalSlopeCoverCell htrans q b)
  refine ⟨min ε₀ (a/2),lt_min hε₀ (half_pos ha),?_⟩
  filter_upwards [hTail] with E hE p hp hb
  have hb₀ : AxialDerivativesBounded 4 ε₀ p := fun n hn x => (hb n hn x).trans (min_le_left _ _)
  obtain ⟨k,hk⟩ := hE (p ∘ F) (rationalSlopeCoverCell_smooth_profile q hq b hp)
    (axialDerivativesBounded_rationalSlopeCoverCell hb₀ q b)
  by_contra! h
  have hpPos (x : Cell) : 0 < (α+p) x := by
    have hpx : |p x| ≤ a/2 := (hb 0 (by decide) x).trans (min_le_right _ _)
    have hlow := (abs_le.mp hpx).1
    have hax := hFloor x
    change 0 < α x+p x
    linarith
  have hαp : Continuous (α+p) :=
    (Complex.continuous_re.comp hα.continuous).add (Complex.continuous_re.comp hp.continuous)
  have hflat := (flatWithPotential_iff_rationalSlopeCover q hq b (α+p) hαp hpPos C
    (transverseQuadratic_pos_of_floor C hc₀ hC) V hVc hV E).mp h
  exact hk (hflat k)

/-- The rational-slope omission theorem in the original variable transverse
tensor, before removing the exact shear and the transverse Jacobian. -/
theorem exists_highEnergy_smallError_noFlatOn_of_rational_closedSlope_chart
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    {ψ : Cell → ℝ} (hψt : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded 4 B α) :
    ∃ ε > 0, ∃ M : ℝ, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (closedSlopeField (α+p) G (rationalSlope q b) ψ) (Ici M) := by
  let c := rationalSlope q b
  let A := closedChartTransportedProfile ζ ψ c α
  obtain ⟨V,hV,hVc,hVt,_,hEquiv⟩ :=
    exists_closedSlopeTransverseChart_present_iff_fixedPotential η ζ hη hζ hl hr G C hCsym hG c hψt hψ
  obtain ⟨ε,hε,hTail⟩ := exists_highEnergy_smallError_of_rational_slope q hq b C hCsym
    hc₀ hC A (closedChartTransportedProfile_smooth ζ hζ hψ c hα) ha hB
    (fun x => hFloor (displacementMap (closedChartInverse ζ ψ c) x))
    (axialDerivativesBounded_closedChartTransportedProfile hBudget ζ hψt c) V hVc hV hVt
  obtain ⟨M,hM⟩ := eventually_atTop.mp hTail
  refine ⟨ε,hε,M,fun p hp hb E hE => ?_⟩
  let P := closedChartTransportedProfile ζ ψ c p
  obtain ⟨k,hk⟩ := hM E hE P (closedChartTransportedProfile_smooth ζ hζ hψ c hp)
    (axialDerivativesBounded_closedChartTransportedProfile hb ζ hψt c)
  have hc : Continuous (α+p) :=
    (Complex.continuous_re.comp hα.continuous).add (Complex.continuous_re.comp hp.continuous)
  refine ⟨k,fun h => hk ?_⟩
  have he := (hEquiv (α+p) hc k E).mp h
  rw [closedChartTransportedProfile_add] at he
  exact he

end PeriodicAcoustic.Class40
