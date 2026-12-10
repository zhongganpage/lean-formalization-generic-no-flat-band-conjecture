import PeriodicAcoustic.Class37SmoothNoFlat

/-! The nonlinear laboratory shear in Class 37 changes one transverse
coordinate by a function of the axial coordinate. Its pulled-back tensor
has a genuinely axial-dependent rank-one direction. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace Matrix

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- The periodic displacement for `(t,y₁,y₂) ↦ (t,y₁+ψ(t),y₂)`. -/
def laboratoryShearDisplacement (ψ : UnitAddCircle → ℝ) (i : Fin 3) (x : Cell) : ℝ :=
  if i = 1 then ψ (x 0) else 0

theorem smooth_laboratoryShearDisplacement (ψ : UnitAddCircle → ℝ)
    (hψ : ContDiff ℝ ∞ (fun t : ℝ => ψ (t : UnitAddCircle))) :
    SmoothDisplacement (laboratoryShearDisplacement ψ) := by
  intro i
  by_cases hi : i = 1
  · change ContDiff ℝ ∞ (fun y : Phase => laboratoryShearDisplacement ψ i (torusProjection y))
    simp only [laboratoryShearDisplacement, hi, ite_true, torusProjection]
    exact hψ.comp (contDiff_apply ℝ ℝ (0 : Fin 3))
  · simpa only [laboratoryShearDisplacement, hi, ite_false,Function.comp_def] using
      (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ ∞ fun _ : Phase => (0 : ℝ))

theorem laboratoryShearLift_leftInverse (ψ : UnitAddCircle → ℝ) :
    Function.LeftInverse (displacementLift (laboratoryShearDisplacement (-ψ)))
      (displacementLift (laboratoryShearDisplacement ψ)) := by
  intro y
  funext i
  by_cases hi : i = 1
  · subst i
    simp [displacementLift,laboratoryShearDisplacement,torusProjection,Pi.neg_apply]
  · simp [displacementLift,laboratoryShearDisplacement,hi]

theorem laboratoryShearLift_rightInverse (ψ : UnitAddCircle → ℝ) :
    Function.RightInverse (displacementLift (laboratoryShearDisplacement (-ψ)))
      (displacementLift (laboratoryShearDisplacement ψ)) := by
  intro y
  simpa only [neg_neg] using laboratoryShearLift_leftInverse (-ψ) y

private theorem laboratoryShearMap_leftInverse (ψ : UnitAddCircle → ℝ) :
    Function.LeftInverse (displacementMap (laboratoryShearDisplacement (-ψ)))
      (displacementMap (laboratoryShearDisplacement ψ)) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,laboratoryShearLift_leftInverse ψ]

theorem laboratoryShearMap_last_coordinate (ψ : UnitAddCircle → ℝ) (x : Cell) :
    displacementMap (laboratoryShearDisplacement ψ) x 2 = x 2 := by
  simp [displacementMap,laboratoryShearDisplacement,torusProjection,Pi.add_apply]

theorem laboratoryShearDisplacement_matrix (ψ : UnitAddCircle → ℝ) (x : Cell) :
    displacementMatrix (laboratoryShearDisplacement ψ) x =
      !![1,0,0; realCoordinateDeriv 0 (fun y : Cell => ψ (y 0)) x,1,0; 0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [displacementMatrix,laboratoryShearDisplacement,realCoordinateDeriv,coordinateShift]

theorem laboratoryShearDisplacement_jacobian (ψ : UnitAddCircle → ℝ) (x : Cell) :
    displacementJacobian (laboratoryShearDisplacement ψ) x = 1 := by
  simp [displacementJacobian,laboratoryShearDisplacement_matrix,Matrix.det_fin_three]

/-- The physical direction in the rank-one axial part after pullback. -/
def laboratoryAxialDirection (ψ : UnitAddCircle → ℝ) (x : Cell) : Fin 3 → ℝ :=
  ![1,-realCoordinateDeriv 0 (fun y : Cell => ψ (y 0)) x,0]

/-- The transverse tensor lifted by its last coordinate alone. -/
def lastCoordinateTransverse (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) :
    TransverseCell → Fin 2 → Fin 2 → ℝ := fun y => G (y 1)

/-- The literal laboratory tensor, as a variable rank-one axial part
plus the scaled transverse part. -/
def laboratoryShearField (α : Cell → ℝ) (ψ : UnitAddCircle → ℝ)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (R : ℝ) : Field := fun x i j =>
  α x * (laboratoryAxialDirection ψ x i * laboratoryAxialDirection ψ x j) +
    stationaryField 0 (scaleTransverseTensor (lastCoordinateTransverse G) R) 0 x i j

/-- The axial profile in the coordinates that undo the laboratory shear. -/
def laboratoryTransportedProfile (α : Cell → ℝ) (ψ : UnitAddCircle → ℝ) : Cell → ℝ :=
  α ∘ displacementMap (laboratoryShearDisplacement (-ψ))

theorem smooth_laboratoryTransportedProfile (α : Cell → ℝ) (ψ : UnitAddCircle → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hψ : ContDiff ℝ ∞ (fun t : ℝ => ψ (t : UnitAddCircle))) :
    SmoothPeriodicScalar (fun x => (laboratoryTransportedProfile α ψ x : ℂ)) := by
  have hneg : ContDiff ℝ ∞ (fun t : ℝ => (-ψ) (t : UnitAddCircle)) := hψ.neg
  let ξ := laboratoryShearDisplacement (-ψ)
  have hξ : SmoothDisplacement ξ := smooth_laboratoryShearDisplacement (-ψ) hneg
  have heq : (fun x => (laboratoryTransportedProfile α ψ x : ℂ)) ∘ torusProjection =
      ((fun x => (α x : ℂ)) ∘ torusProjection) ∘ displacementLift ξ := by
    funext y
    simp only [Function.comp_apply,laboratoryTransportedProfile,ξ,displacementLift_descends]
  unfold SmoothPeriodicScalar
  rw [heq]
  exact hα.comp hξ.lift

private theorem laboratoryShear_principal_transform (α : Cell → ℝ) (ψ : UnitAddCircle → ℝ)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (R : ℝ) (x : Cell) (i j : Fin 3) :
    let χ := laboratoryShearDisplacement ψ
    let C := stationaryField (laboratoryTransportedProfile α ψ)
      (scaleTransverseTensor (lastCoordinateTransverse G) R) 0
    displacementJacobian χ x * C (displacementMap χ x) i j =
      ∑ p, ∑ r, displacementMatrix χ x i p * laboratoryShearField α ψ G R x p r * displacementMatrix χ x j r := by
  dsimp only
  have hα : laboratoryTransportedProfile α ψ (displacementMap (laboratoryShearDisplacement ψ) x) = α x :=
    congrArg α (laboratoryShearMap_leftInverse ψ x)
  have hG (i j : Fin 2) : lastCoordinateTransverse G
      (transversePoint (displacementMap (laboratoryShearDisplacement ψ) x)) i j =
      lastCoordinateTransverse G (transversePoint x) i j :=
    congrArg (fun t => G t i j) (laboratoryShearMap_last_coordinate ψ x)
  rw [laboratoryShearDisplacement_jacobian,one_mul,laboratoryShearDisplacement_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [laboratoryShearField,stationaryField,horizontalLift,scaleTransverseTensor,
      laboratoryAxialDirection,Fin.sum_univ_three,Fin.sum_univ_two,hα,hG] <;> ring

/-- The laboratory tensor has exactly the normalized stationary weak
fibres at the same phase and physical energy. -/
theorem laboratoryShearField_present_iff (α : Cell → ℝ) (ψ : UnitAddCircle → ℝ)
    (hψ : ContDiff ℝ ∞ (fun t : ℝ => ψ (t : UnitAddCircle)))
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (R : ℝ) (k : Phase) (E : ℝ) :
    Present (laboratoryShearField α ψ G R) k E ↔
      Present (stationaryField (laboratoryTransportedProfile α ψ)
        (scaleTransverseTensor (lastCoordinateTransverse G) R) 0) k E := by
  let χ := laboratoryShearDisplacement ψ
  let ξ := laboratoryShearDisplacement (-ψ)
  have hχ := smooth_laboratoryShearDisplacement ψ hψ
  have hξ := smooth_laboratoryShearDisplacement (-ψ) hψ.neg
  obtain ⟨hρ,h⟩ := smooth_displacement_present_iff_weighted χ ξ hχ hξ
    (laboratoryShearLift_leftInverse ψ) (laboratoryShearLift_rightInverse ψ) _ _
    (laboratoryShear_principal_transform α ψ G R)
  have hI (u : CellL2) : potentialOperator (displacementJacobian ξ) hρ u = u := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae (displacementJacobian ξ) hρ u] with x hx
    simpa only [ξ,laboratoryShearDisplacement_jacobian,Complex.ofReal_one,one_mul] using hx
  rw [h E k]
  unfold PresentWithPotential Present
  simp only [smul_apply,hI,inner_smul_right,Complex.ofReal_zero,zero_mul,neg_mul,
    ← sub_eq_add_neg,sub_eq_zero]

/-- A layered transverse material satisfying the thin-band bound gives
all-energy exclusion for the literal nonlinear laboratory tensor once
the transverse strength is large enough. -/
theorem laboratoryShearField_allEnergy_noFlat (α : Cell → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hPos : ∀ x, 0 < α x)
    (ψ : UnitAddCircle → ℝ) (hψ : ContDiff ℝ ∞ (fun t : ℝ => ψ (t : UnitAddCircle)))
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hSym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hsmall : UniformTransverseThinBand (lastCoordinateTransverse G)) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ E : ℝ, ¬ Flat (laboratoryShearField α ψ G R) E := by
  let β := laboratoryTransportedProfile α ψ
  let H := lastCoordinateTransverse G
  have hβ := smooth_laboratoryTransportedProfile α ψ hα hψ
  have hH (i j : Fin 2) : Continuous fun y => H y i j := (hG i j).comp (continuous_apply 1)
  obtain ⟨R₀,hR₀,h⟩ := closedSlopeField_allEnergy_noFlat_of_smooth_of_thinBand β hβ
    (fun _ => hPos _) H hH (fun _ => hSym _) (fun _ => hGpos _) hsmall
  refine ⟨R₀,hR₀,fun R hR E hFlat => ?_⟩
  have hzero : TransverseFunction (0 : Cell → ℝ) := fun _ _ _ => rfl
  have hzeroSmooth : ContDiff ℝ ∞ ((0 : Cell → ℝ) ∘ torusProjection) := contDiff_const
  apply h R hR 0 0 hzero hzeroSmooth E
  intro k
  have he := (laboratoryShearField_present_iff α ψ hψ G R k E).mp (hFlat k)
  have hz : closedSlopeField β (scaleTransverseTensor H R) 0 0 =
      stationaryField β (scaleTransverseTensor H R) 0 := by
    funext x
    simp [closedSlopeField,realCoordinateDeriv]
    rfl
  rw [hz]
  exact he

end PeriodicAcoustic.Class37
