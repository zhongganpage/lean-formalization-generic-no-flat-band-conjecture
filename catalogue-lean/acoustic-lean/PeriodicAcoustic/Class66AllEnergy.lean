import PeriodicAcoustic.Class66LiteralHighEnergy

/-! Joint all-energy stability of the line-signed reference family. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class39 Class43 Class60

attribute [local instance] circleHaarMeasureSpace

private theorem matchedField_elliptic_half
    (α₀ α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ c : ℝ)
    (hC : ∀ y, 0 ≤ transverseBilinear C y y)
    (hγ : 0 ≤ γ) (hα : ∀ x, 0 ≤ α x)
    (hClose : ∀ x, |α x-α₀ x| ≤ α₀ x/2) (hTrans : ∀ x, γ*α x ≤ 1/2)
    (hEll : RealElliptic (matchedField α₀ C 0) c) :
    RealElliptic (matchedField α C γ) (c/2) := by
  have hRel := matchedField_relativeOrder α₀ α C γ (1/2) hγ (by norm_num) hα
    (fun x => (hClose x).trans_eq (by ring)) hTrans hC
  intro x v
  change (c/2)*(∑ i, v i^2) ≤ Inertia.matrixValue (matchedField α C γ) x v
  calc
    _ = (1-1/2)*(c*(∑ i, v i^2)) := by ring
    _ ≤ (1-1/2)*Inertia.matrixValue (matchedField α₀ C 0) x v :=
      mul_le_mul_of_nonneg_left (hEll x v) (by norm_num)
    _ ≤ _ := (hRel x v).1

set_option maxHeartbeats 2000000 in
/-- All real energies are covered by one neighborhood of the reference
and one upper bound on the matching parameter. The bounds on zero through
four axial derivatives and on the ordinary gradient and Hessian apply
to smooth profiles with arbitrary Fourier support. -/
theorem exists_matchedField_noFlatOn_univ_of_line_tests
    (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hPos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ c c₀ δ M D F Mref : ℝ)
    (hθ₀ : 0 < θ₀) (hc : 0 < c) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hF : 0 ≤ F) (hMref : 0 < Mref)
    (hCM : ∀ i j, |C i j| ≤ M)
    (href : SmoothPeriodicScalar (fun x => (A.field x 0 0 : ℂ)))
    (hMat : ∀ x, c ≤ A.field x 0 0) (hUpper : ∀ x, A.field x 0 0 ≤ Mref)
    (hFloor : ∀ n : ℤ, c₀ ≤ |axialMomentum a n|)
    (hEll : RealElliptic (matchedField (fun x => A.field x 0 0) C 0) c)
    (hNoFlat : NoFlatOn (matchedField (fun x => A.field x 0 0) C 0) univ)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (G : Finset Index) (u : Index → ℂ),
        δ*(∑ n ∈ G, ‖u n‖^2) ≤ stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ G u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (G : Finset Index) (u : Index → ℂ),
        δ*(∑ n ∈ G, ‖u n‖^2) ≤ stationarySignedFiniteForm A a θ₀ G u) :
    ∃ d₀ > 0, ∃ γ₀ > 0,
      ∀ (α : Cell → ℝ) (_hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (γ : ℝ), γ ∈ Icc 0 γ₀ →
        (∀ x, |α x| ≤ M) →
        (∀ i x, |realCoordinateDeriv i α x| ≤ D) →
        (∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j α) x| ≤ D) →
        AxialDerivativesBounded 4 F α →
        AxialDerivativesBounded 4 d₀ (α-(fun x => A.field x 0 0)) →
        NoFlatOn (matchedField α C γ) univ := by
  let α₀ := fun x => A.field x 0 0
  have hC₀ (x : Fin 2 → ℝ) : 0 ≤ transverseBilinear C x x := by
    by_cases hx : x = 0
    · simp [hx,transverseBilinear]
    · exact (hPos x hx).le
  obtain ⟨dh,hdh,γh,hγh,e₀,he₀,hHigh⟩ :=
    exists_literal_matchedField_isUnit_highEnergy A C hC hPos a θ₀ c c₀ δ M D F
      hθ₀ hc hc₀ hδ hM hD hF hCM href hMat hFloor hline hzero
  let q := Class56.physicalScale
  have hq : 0 < q := by unfold q Class56.physicalScale; positivity
  let U := q*e₀
  have hU : 0 ≤ U := mul_nonneg hq.le he₀.le
  obtain ⟨dl,hdl,γl,hγl,P,hLow⟩ :=
    exists_matchedField_noFlatOn_compact_window α₀ (A.field_continuous 0 0) C hC hC₀
      c Mref U hc hMref hU hMat hUpper hEll (fun E _ => hNoFlat E (mem_univ E))
  let γc := 1/(2*(M+1))
  have hγc : 0 < γc := by dsimp only [γc]; positivity
  let d₀ := min dh (min dl (c/2))
  let γ₀ := min γh (min γl γc)
  have hd₀ : 0 < d₀ := lt_min hdh (lt_min hdl (by positivity))
  have hγ₀ : 0 < γ₀ := lt_min hγh (lt_min hγl hγc)
  refine ⟨d₀,hd₀,γ₀,hγ₀,?_⟩
  intro α hs γ hγ hSize hGrad hHess hDerivs hDiff
  have hCont : Continuous α := Complex.reCLM.continuous.comp hs.continuous
  have hdH : d₀ ≤ dh := min_le_left _ _
  have hdL : d₀ ≤ dl := (min_le_right _ _).trans (min_le_left _ _)
  have hdC : d₀ ≤ c/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hγH : γ ∈ Icc 0 γh := ⟨hγ.1,hγ.2.trans (min_le_left _ _)⟩
  have hγL : γ ∈ Icc 0 γl := ⟨hγ.1,hγ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hγC : γ ≤ γc := hγ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hClose (x : Cell) : |α x-α₀ x| ≤ d₀ := by
    simpa only [Function.iterate_zero, id_eq, Pi.sub_apply] using hDiff 0 (by decide) x
  have hα (x : Cell) : 0 < α x := by
    have h := (abs_le.mp (hClose x)).1
    linarith only [h,hMat x,hdC,hc]
  have hHalf (x : Cell) : |α x-α₀ x| ≤ α₀ x/2 :=
    (hClose x).trans (hdC.trans (div_le_div_of_nonneg_right (hMat x) (by norm_num)))
  have hTrans (x : Cell) : γ*α x ≤ 1/2 := by
    have hC' := (le_div_iff₀ (show 0 < 2*(M+1) by positivity)).mp hγC
    have hA := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hSize x)) hγ.1
    nlinarith only [hC',hA,hγ.1]
  have hEllα := matchedField_elliptic_half α₀ α C γ c hC₀ hγ.1 (fun x => (hα x).le)
    hHalf hTrans hEll
  let hA := matchedField_bounded α hCont C γ
  intro E _
  by_cases hE : 0 ≤ E
  · by_cases hLowE : E ≤ U
    · obtain ⟨k,_,hk⟩ := hLow α hCont (fun x => (hClose x).trans hdL) γ hγL E ⟨hE,hLowE⟩
      exact ⟨k,hk⟩
    · let e := E/q
      have he : e₀ ≤ e := (le_div_iff₀ hq).mpr (by dsimp only [U] at hLowE; linarith only [lt_of_not_ge hLowE])
      have hPhys : Class56.physicalScale*e = E := by
        change q*(E/q) = E
        field_simp [hq.ne']
      have hInv := hHigh α hs γ hγH hα hSize hGrad hHess hDerivs (fun k hk x =>
        (hDiff k hk x).trans hdH) (c/2) (by positivity) hEllα e he 0
      rw [hPhys] at hInv
      exact exists_real_omission_of_complexFormPencil_isUnit _ hA (c/2) (by positivity) hEllα E _ hInv
  · exact ⟨0,fun h => hE (present_nonneg (by positivity : 0 ≤ c/2) hA hEllα h)⟩

end PeriodicAcoustic.Class66
