import PeriodicAcoustic.Class227AngularExteriorSum
import PeriodicAcoustic.Class227FiniteCore

/-! Recover the full Class 227 exterior from the angular turning-well
sector, the large axial labels, and the four deleted planes. -/

noncomputable section

open UnitAddTorus Set

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

open private angularEndpoint_sum from PeriodicAcoustic.Class227FourierSquares

private abbrev class227Margin : ℝ := 2+Real.sqrt 120/5-1/50

private def interiorAngularOffCore : Set Index :=
  {r | r ∉ class227Core ∧ r ∉ class227OuterAngular}

private theorem outerAngular_not_mem_class227Core {r : Index}
    (hr : r ∈ class227OuterAngular) : r ∉ class227Core := by
  intro h
  have ⟨_,hx,hz,_⟩ := (mem_class227Core r).mp h
  change (r 1 < -5 ∨ 4 < r 1) ∨ (r 2 < -5 ∨ 4 < r 2) at hr
  omega

private theorem class227_exterior_tsum_split (F : Index → ℝ) (hF : Summable F) :
    (∑' r : {r // r ∉ class227Core}, F r) =
      (∑' r : class227OuterAngular, F r)+(∑' r : interiorAngularOffCore, F r) := by
  classical
  have hSub := tsum_subtype ({r : Index | r ∉ class227Core}) F
  change (∑' r : {r // r ∉ class227Core}, F r) = _ at hSub
  rw [hSub, tsum_subtype, tsum_subtype,
    ← (hF.indicator class227OuterAngular).tsum_add (hF.indicator interiorAngularOffCore)]
  apply tsum_congr
  intro r
  by_cases he : r ∈ class227OuterAngular
  · have hc := outerAngular_not_mem_class227Core he
    simp [he, hc, interiorAngularOffCore, Set.indicator]
  · by_cases hc : r ∈ class227Core <;> simp [he, hc, interiorAngularOffCore, Set.indicator]

private theorem class227_innerAngular_offCore_estimate (f : CellL2)
    (hz : Class227PlaneComplement f) (r : interiorAngularOffCore) :
    class227Margin*Real.pi^2*‖mFourierCoeff f r‖^2 ≤ endpointDiagonalTerm f r := by
  by_cases hplane : Class227PlaneLabel r
  · simp [hz _ hplane, endpointDiagonalTerm]
  have hCore := r.property.1
  have hAngular := r.property.2
  change ¬ ((r.val 1 < -5 ∨ 4 < r.val 1) ∨ (r.val 2 < -5 ∨ 4 < r.val 2)) at hAngular
  have hAxial : (8 : ℤ) ≤ |r.val 0| := by
    by_contra h
    apply hCore
    apply (mem_class227Core _).mpr
    have hlt := lt_of_not_ge h
    have hAx := abs_lt.mp hlt
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,hplane⟩
  have hAxialR : (8 : ℝ) ≤ |(r.val 0 : ℝ)| := by exact_mod_cast hAxial
  have hs : (64 : ℝ) ≤ (r.val 0 : ℝ)^2 := by
    nlinarith only [hAxialR, abs_nonneg (r.val 0 : ℝ), sq_abs (r.val 0 : ℝ)]
  have hmin : 1 ≤ angularCornerMin r :=
    le_min (Class227.cornerAngularSquare_one_le _) (Class227.cornerAngularSquare_one_le _)
  have hSqrt : Real.sqrt 120 < 11 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 120), Real.sqrt_nonneg 120]
  have hCoeff : class227Margin ≤ (2/25)*(r.val 0 : ℝ)^2+2*angularCornerMin r := by
    dsimp only [class227Margin]
    linarith only [hs, hmin, hSqrt]
  unfold endpointDiagonalTerm
  have h := mul_le_mul_of_nonneg_left hCoeff (sq_nonneg Real.pi)
  rw [mul_comm (Real.pi^2) class227Margin] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- The full exterior has the exact common reserve at both amplitude endpoints. -/
theorem class227_exterior_exact_floor {s : ℝ} (hs : s = 1 ∨ s = -1)
    (u : FormVector (etaAngularCornerPhase 0)) (hz : Class227PlaneComplement u.val) :
    (2+Real.sqrt 120/5-1/50)*Real.pi^2*
      (∑' r : {r // r ∉ class227Core}, ‖mFourierCoeff u.val r‖^2) ≤
      (∑' r : {r // r ∉ class227Core}, endpointDiagonalTerm u.val r)+
        ∑' r : class227OuterAngular, angularSquareTerm s u.val r := by
  let F (r : Index) := ‖mFourierCoeff u.val r‖^2
  let D (r : Index) := endpointDiagonalTerm u.val r
  have hF : Summable F := (Class49.Transverse.sq_sum u.val).summable
  have hD : Summable D := (endpointDiagonalTerm_hasSum u).summable
  have hOut := class227_angularExterior_exact_floor hs u
  change class227Margin*Real.pi^2*(∑' r : class227OuterAngular, F r) ≤
    ∑' r : class227OuterAngular, (D r+angularSquareTerm s u.val r) at hOut
  have hAS : Summable (fun r : class227OuterAngular => angularSquareTerm s u.val r) :=
    (angularEndpoint_sum hs u).summable.comp_injective Subtype.val_injective
  have hDS : Summable (fun r : class227OuterAngular => D r) := hD.comp_injective Subtype.val_injective
  rw [hDS.tsum_add hAS] at hOut
  have hIn := ((hF.comp_injective
    (Subtype.val_injective : Function.Injective (fun r : interiorAngularOffCore => (r : Index)))).mul_left
      (class227Margin*Real.pi^2)).tsum_le_tsum (class227_innerAngular_offCore_estimate u.val hz)
    (hD.comp_injective Subtype.val_injective)
  rw [tsum_mul_left] at hIn
  change class227Margin*Real.pi^2*(∑' r : interiorAngularOffCore, F r) ≤
    ∑' r : interiorAngularOffCore, D r at hIn
  change class227Margin*Real.pi^2*(∑' r : {r // r ∉ class227Core}, F r) ≤
    (∑' r : {r // r ∉ class227Core}, D r)+∑' r : class227OuterAngular, angularSquareTerm s u.val r
  rw [class227_exterior_tsum_split F hF, class227_exterior_tsum_split D hD]
  linarith only [hOut,hIn]


end PeriodicAcoustic.Inertia.R159
