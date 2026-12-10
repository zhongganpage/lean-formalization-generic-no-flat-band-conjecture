import PeriodicAcoustic.Class31OpticalAlgebra
import PeriodicAcoustic.MarkedAxisAlignment
import PeriodicAcoustic.PointwiseArrayEllipticity

/-! All-energy exclusion for the optical reference with the invariant
coordinate listed first. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class31

/-- The same reference matrix with coordinate order (Y₁, s, Y₂). -/
def markedOpticalReference (m : UnitAddCircle → ℝ) (d β : ℝ) : Field :=
  fun x => !![d^2,d^2*β*(m (x 2)^2)⁻¹,0;
    d^2*β*(m (x 2)^2)⁻¹,(m (x 2)^2)⁻¹,0;
    0,0,d^2]

def markedOpticalDirection (d β : ℝ) : Phase := ![1,-d^2*β,0]

theorem markedOpticalReference_column (m : UnitAddCircle → ℝ) (d β : ℝ) (x : Cell)
    (i : Fin 3) :
    (∑ j, markedOpticalReference m d β x i j * markedOpticalDirection d β j) =
      if i = 0 then d^2*(1-d^2*β^2*(m (x 2)^2)⁻¹) else 0 := by
  fin_cases i <;> simp [markedOpticalReference,markedOpticalDirection,Fin.sum_univ_three]
  all_goals ring

theorem markedOpticalReference_symm (m : UnitAddCircle → ℝ) (d β : ℝ) (x : Cell)
    (i j : Fin 3) :
    markedOpticalReference m d β x i j = markedOpticalReference m d β x j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem markedOpticalReference_invariant (m : UnitAddCircle → ℝ) (d β : ℝ) :
    AxiallyInvariant (markedOpticalReference m d β) := by
  apply axiallyInvariant_of_independent
  intro x y h
  unfold markedOpticalReference
  rw [h 2 (by decide)]

theorem markedOpticalReference_positive (m : UnitAddCircle → ℝ) (d β : ℝ) (hd : 0 < d)
    (hm : ∀ y, 0 < m y) (hsmall : ∀ y, d^2*β^2 < m y ^ 2) :
    positiveField (markedOpticalReference m d β) := by
  intro x v hv
  let us : Fin 3 → ℝ := ![v 1,v 0,v 2]
  have hu : us ≠ 0 := by
    intro he
    apply hv
    funext i
    fin_cases i
    · exact congrFun he 1
    · exact congrFun he 0
    · exact congrFun he 2
  have h := opticalReference_quadratic_pos (hm (x 2)) hd (hsmall (x 2)) hu
  apply h.trans_eq
  simp [Fin.sum_univ_three,opticalReference,markedOpticalReference,us]
  ring

theorem markedOpticalReference_smooth (m : UnitAddCircle → ℝ) (d β : ℝ)
    (hm : ∀ y, 0 < m y)
    (hsm : ContDiff ℝ ∞ (fun y : Phase => m (torusProjection y 2))) (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (markedOpticalReference m d β x i j : ℂ)) := by
  have hinv : ContDiff ℝ ∞ (fun y : Phase => (m (torusProjection y 2)^2)⁻¹) :=
    (hsm.pow 2).inv fun y => pow_ne_zero _ (hm (torusProjection y 2)).ne'
  have hmix : ContDiff ℝ ∞ (fun y : Phase => d^2*β*(m (torusProjection y 2)^2)⁻¹) :=
    contDiff_const.mul hinv
  apply Complex.ofRealCLM.contDiff.comp
  fin_cases i <;> fin_cases j
  all_goals first | exact hinv | exact hmix | exact contDiff_const

/-- The smooth optical reference has omitting phases at every energy,
including arbitrary positive modulation, bounded potential, and bounded
periodic mass. -/
theorem markedOpticalReference_density_omitted_in_open
    (m : UnitAddCircle → ℝ) (d β : ℝ) (hd : 0 < d)
    (hm : ∀ y, 0 < m y) (hsmall : ∀ y, d^2*β^2 < m y ^ 2)
    (hsm : ContDiff ℝ ∞ (fun y : Phase => m (torusProjection y 2)))
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (E : ℝ) (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotentialAndMass
      (fun x i j => markedOpticalReference m d β x i j * f x^2)
      (potentialOperator V hV) (potentialOperator ρ hρ) k E := by
  have hs := markedOpticalReference_smooth m d β hm hsm
  have hcont (i j : Fin 3) : Continuous (fun x => markedOpticalReference m d β x i j) :=
    Complex.continuous_re.comp (hs i j).continuous
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform hcont).mp
    (markedOpticalReference_positive m d β hd hm hsmall)
  exact markedAxisAlignment_scalarSmooth_density_omitted_in_open _ hs
    (markedOpticalReference_symm m d β) (markedOpticalReference_invariant m d β)
    (markedOpticalDirection d β) (fun x => d^2*(1-d^2*β^2*(m (x 2)^2)⁻¹))
    (fun x => opticalReference_weight_pos (hm _) hd (hsmall _))
    (markedOpticalReference_column m d β) ha hell f hf hpos V ρ hV hρ E U hU hne

end PeriodicAcoustic.Class31
