import PeriodicAcoustic.Class227AngularExterior
import PeriodicAcoustic.Class227FourierSquares

/-! Sum the Class 227 angular exterior estimate over the literal
infinite complement of the transverse box. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Inertia.R159

open Class227 Class41

attribute [local instance] circleHaarMeasureSpace

open private angularEndpoint_sum from PeriodicAcoustic.Class227FourierSquares

private def outerAngularLabels (x z : ℤ) : Prop :=
  (x < -5 ∨ 4 < x) ∨ (z < -5 ∨ 4 < z)

def class227AngularExterior : Set Index := {r | outerAngularLabels (r 1) (r 2)}

private def angularRowIndex (x z n : ℤ) : Index := ![n,x,z]

private theorem angularRowIndex_injective (x z : ℤ) : Function.Injective (angularRowIndex x z) :=
  fun _ _ h => congrFun h 0

private theorem angularRowIndex_shift (x z n : ℤ) :
    angularRowIndex x z n-angularAxialStep = angularRowIndex x z (n-1) := by
  funext j
  fin_cases j <;> simp [angularRowIndex, angularAxialStep, Class49.g]

private abbrev OuterAngularPairs := {p : ℤ × ℤ // outerAngularLabels p.1 p.2}

private def angularExteriorRowEquiv : OuterAngularPairs × ℤ ≃ class227AngularExterior where
  toFun p := ⟨angularRowIndex p.1.val.1 p.1.val.2 p.2, p.1.property⟩
  invFun r := (⟨(r.val 1,r.val 2),r.property⟩, r.val 0)
  left_inv p := by cases p; rfl
  right_inv r := by apply Subtype.ext; funext i; fin_cases i <;> rfl

private theorem class227_angularExteriorRow_exact_floor {s : ℝ} (hs : s = 1 ∨ s = -1)
    (u : FormVector (etaAngularCornerPhase 0)) (x z : ℤ) (hout : outerAngularLabels x z) :
    (∑' n : ℤ, (2+Real.sqrt 120/5-1/50)*Real.pi^2*
      ‖mFourierCoeff u.val (angularRowIndex x z n)‖^2) ≤
      ∑' n : ℤ, (endpointDiagonalTerm u.val (angularRowIndex x z n)+
        angularSquareTerm s u.val (angularRowIndex x z n)) := by
  let f (n : ℤ) := mFourierCoeff u.val (angularRowIndex x z n)
  let k := etaAngularCornerPhase 0
  let w : ShiftedCircleGraph 0 := physicalAngularRow (k := k) x z u
  let δ := s*angularSign (angularRowIndex x z 0)
  let m := min (cornerAngularSquare x) (cornerAngularSquare z)
  have hδ : δ^2 = 1 := by
    rcases hs with h | h <;> simp only [δ, h, angularSign, mul_pow, one_pow, neg_sq] <;>
      split <;> norm_num
  have hCoeff (n : ℤ) : fourierCoeff (shiftedCircleValue 0 w) n = f n :=
    physicalAngularRow_value_coeff x z n u
  have hBound := angularExteriorRow_fourier_floor x z hout δ hδ w
  simp only [hCoeff] at hBound
  have hM : Summable (fun n : ℤ => ‖f n‖^2) :=
    (Class49.Transverse.sq_sum u.val).summable.comp_injective (angularRowIndex_injective x z)
  have hD : Summable (fun n : ℤ => endpointDiagonalTerm u.val (angularRowIndex x z n)) :=
    (endpointDiagonalTerm_hasSum u).summable.comp_injective (angularRowIndex_injective x z)
  have hA : Summable (fun n : ℤ => angularSquareTerm s u.val (angularRowIndex x z n)) :=
    (angularEndpoint_sum hs u).summable.comp_injective (angularRowIndex_injective x z)
  let K (n : ℤ) := (2/25 : ℝ)*(n : ℝ)^2*‖f n‖^2
  have hK : Summable K := by
    have hD0 := ((hasSum_sq_fourierCoeff (shiftedCircleMomentum 0 w)).summable.mul_left
      ((2/25 : ℝ)/(2*Real.pi)^2))
    refine hD0.congr ?_
    intro n
    dsimp only [K]
    rw [shiftedCircleMomentum_coeff, add_zero, hCoeff, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    field_simp [Real.pi_ne_zero]
  have hDR : (∑' n : ℤ, endpointDiagonalTerm u.val (angularRowIndex x z n)) =
      Real.pi^2*((∑' n : ℤ, K n)+2*m*(∑' n : ℤ, ‖f n‖^2)) := by
    rw [← tsum_mul_left, ← hK.tsum_add (hM.mul_left (2*m)), ← tsum_mul_left]
    apply tsum_congr
    intro n
    change Real.pi^2*((2/25)*(n : ℝ)^2+2*m)*‖f n‖^2 =
      Real.pi^2*((2/25)*(n : ℝ)^2*‖f n‖^2+2*m*‖f n‖^2)
    ring
  have hAR : (∑' n : ℤ, angularSquareTerm s u.val (angularRowIndex x z n)) =
      Real.pi^2*((|cornerAngularSquare x-cornerAngularSquare z|/2)*
        (∑' n : ℤ, ‖f n+(δ : ℂ)*f (n-1)‖^2)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hSgn : angularSign (angularRowIndex x z n) = angularSign (angularRowIndex x z 0) := rfl
    have hDif : angularCornerDifference (angularRowIndex x z n) =
      cornerAngularSquare x-cornerAngularSquare z := rfl
    rw [angularSquareTerm, angularPair, hSgn, hDif, angularRowIndex_shift]
    change Real.pi^2*(|cornerAngularSquare x-cornerAngularSquare z|/2)*
      ‖f n+(δ : ℂ)*f (n-1)‖^2 = _
    ring
  rw [tsum_mul_left, hD.tsum_add hA, hDR, hAR]
  change (2+Real.sqrt 120/5-1/50)*Real.pi^2*(∑' n : ℤ, ‖f n‖^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hBound (sq_nonneg Real.pi)]

/-- The retained angular exterior terms carry the full turning-well
mass floor in physical energy units. -/
theorem class227_angularExterior_exact_floor {s : ℝ} (hs : s = 1 ∨ s = -1)
    (u : FormVector (etaAngularCornerPhase 0)) :
    (2+Real.sqrt 120/5-1/50)*Real.pi^2*
      (∑' r : class227AngularExterior, ‖mFourierCoeff u.val r‖^2) ≤
        ∑' r : class227AngularExterior,
          (endpointDiagonalTerm u.val r+angularSquareTerm s u.val r) := by
  let F (r : Index) := (2+Real.sqrt 120/5-1/50)*Real.pi^2*‖mFourierCoeff u.val r‖^2
  let G (r : Index) := endpointDiagonalTerm u.val r+angularSquareTerm s u.val r
  have hF : Summable F := (Class49.Transverse.sq_sum u.val).summable.mul_left _
  have hG : Summable G := (endpointDiagonalTerm_hasSum u).summable.add (angularEndpoint_sum hs u).summable
  let e := angularExteriorRowEquiv
  have hFP : Summable (fun p : OuterAngularPairs × ℤ => F (e p)) :=
    hF.comp_injective (Subtype.val_injective.comp e.injective)
  have hGP : Summable (fun p : OuterAngularPairs × ℤ => G (e p)) :=
    hG.comp_injective (Subtype.val_injective.comp e.injective)
  have hMain : (∑' r : class227AngularExterior, F r.val) ≤ ∑' r : class227AngularExterior, G r.val := by
    rw [← e.tsum_eq (fun r => F r), ← e.tsum_eq (fun r => G r), hFP.tsum_prod, hGP.tsum_prod]
    exact hFP.prod.tsum_le_tsum
      (fun p => class227_angularExteriorRow_exact_floor hs u p.val.1 p.val.2 p.property) hGP.prod
  simpa only [F, G, tsum_mul_left] using hMain


end PeriodicAcoustic.Inertia.R159
