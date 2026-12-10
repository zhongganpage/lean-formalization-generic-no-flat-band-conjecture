import PeriodicAcoustic.Class71MatchedGraphPairing
import PeriodicAcoustic.AffineRellichInputs
import PeriodicAcoustic.FieldAERepresentative

/-! The literal optical family is polynomial in its transverse scale,
including analyticity of the physical weak pencil in operator norm. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

def opticalPhysicalField (b ρ₀ : C(Cell,ℝ)) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : TransversePhase) (d γ : ℝ) : Field :=
  fun x i j => stationaryField b (scaleTransverseTensor G (d^2)) c x i j/(ρ₀ x-γ*b x)

private def opticalPhysicalAxialField (b ρ₀ : C(Cell,ℝ)) (γ : ℝ) : Field :=
  fun x i j => (if i = 0 ∧ j = 0 then b x else 0)/(ρ₀ x-γ*b x)

private def opticalPhysicalHorizontalField (b ρ₀ : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : TransversePhase) (γ : ℝ) : Field :=
  fun x i j => stationaryField 0 G c x i j/(ρ₀ x-γ*b x)

private theorem opticalPhysicalField_eq_polynomial (b ρ₀ : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : TransversePhase) (d γ : ℝ) :
    opticalPhysicalField b ρ₀ G c d γ =
      affineField (opticalPhysicalAxialField b ρ₀ γ) (opticalPhysicalHorizontalField b ρ₀ G c γ) (d^2) := by
  funext x i j
  simp only [opticalPhysicalField,affineField,
    opticalPhysicalAxialField,opticalPhysicalHorizontalField,stationaryField,scaleTransverseTensor,
    ite_self,Pi.zero_apply,zero_add]
  have hScale (l m : Fin 2) :
      horizontalLift c l i*(d^2*G (transversePoint x) l m)*horizontalLift c m j =
      d^2*(horizontalLift c l i*G (transversePoint x) l m*horizontalLift c m j) := by ring
  simp_rw [hScale,← Finset.mul_sum]
  rw [add_div, mul_div_assoc]

theorem opticalPhysicalField_continuous (b ρ₀ : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : TransversePhase) (d γ : ℝ) (hρ : ∀ x, 0 < ρ₀ x-γ*b x) (i j : Fin 3) :
    Continuous (fun x => opticalPhysicalField b ρ₀ G c d γ x i j) :=
  (stationaryField_continuous b _ c b.continuous
    (fun l m => continuous_const.mul (hG l m)) i j).div
    (ρ₀.continuous.sub (continuous_const.mul b.continuous)) (fun x => (hρ x).ne')

theorem analyticAt_opticalPhysicalScalePencil (b ρ₀ : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : TransversePhase) (γ : ℝ) (hρ : ∀ x, 0 < ρ₀ x-γ*b x) (E : ℝ) (k : Phase) (s : ℝ) :
    AnalyticAt ℝ (fun d => formPencil (opticalPhysicalField b ρ₀ G c d γ)
      (continuous_boundedField (opticalPhysicalField_continuous b ρ₀ G hG c d γ hρ)) E k) s := by
  let A₀ := opticalPhysicalAxialField b ρ₀ γ
  let B := opticalPhysicalHorizontalField b ρ₀ G c γ
  have hρc : Continuous (fun x => ρ₀ x-γ*b x) :=
    ρ₀.continuous.sub (continuous_const.mul b.continuous)
  have h₀ : BoundedField A₀ := continuous_boundedField (fun i j => by
    apply Continuous.div _ hρc (fun x => (hρ x).ne')
    by_cases hij : i = 0 ∧ j = 0
    · simpa [hij] using b.continuous
    · simpa only [hij,ite_false] using (continuous_const : Continuous (fun _ : Cell => (0 : ℝ))))
  have hB : BoundedField B := continuous_boundedField (fun i j =>
    (stationaryField_continuous 0 G c continuous_const hG i j).div hρc (fun x => (hρ x).ne'))
  let hA (d : ℝ) := continuous_boundedField (opticalPhysicalField_continuous b ρ₀ G hG c d γ hρ)
  have he (i j : Fin 3) :
      (fun d => fieldEntryCLM (opticalPhysicalField b ρ₀ G c d γ) (hA d) i j) =
      fun d : ℝ => fieldEntryCLM A₀ h₀ i j +
        ((d^2 : ℝ) : ℂ) • fieldEntryCLM B hB i j := by
    funext d
    rw [fieldEntryCLM_congr_ae (hA d)
      (affineField_bounded A₀ B h₀ hB (d^2))
      (Eventually.of_forall (congrFun (opticalPhysicalField_eq_polynomial b ρ₀ G c d γ))) i j,
      fieldEntryCLM_affine]
  unfold formPencil
  apply AnalyticAt.sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Schur.analyticAt_comp analyticAt_const
  apply Schur.analyticAt_comp _ analyticAt_const
  change AnalyticAt ℝ (fun d => fieldEntryCLM (opticalPhysicalField b ρ₀ G c d γ) (hA d) i j) s
  rw [he]
  apply AnalyticAt.add analyticAt_const
  have hPow : AnalyticAt ℝ (fun d : ℝ => d^2) s := (analyticAt_id : AnalyticAt ℝ (id : ℝ → ℝ) s).pow 2
  exact ((Complex.ofRealCLM.analyticAt (s^2)).comp (f := fun d : ℝ => d^2) hPow).smul analyticAt_const

end PeriodicAcoustic.Class71

