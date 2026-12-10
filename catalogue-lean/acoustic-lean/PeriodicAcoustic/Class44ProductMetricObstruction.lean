import PeriodicAcoustic.Class44OpticalTransport
import PeriodicAcoustic.Class39TransverseCoordinateMeasure
import PeriodicAcoustic.Class41LayeredMetricObstruction

/-! The Class 44 product transverse tensor has intrinsic variation when
its last-coordinate layer is nonconstant. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class39 Class41 Class43

private theorem transverseTorusProjection_surj : Function.Surjective transverseTorusProjection := by
  intro x
  obtain ⟨y,hy⟩ := torusProjection_quotient.surjective (axialCirclePoint 0 x)
  refine ⟨fun i => y i.succ,?_⟩
  exact congrArg transversePoint hy

/-- The periodic displacement of the composed marked transverse charts. -/
private def composeDisplacement (η ξ : Fin 2 → TransverseCell → ℝ) :
    Fin 2 → TransverseCell → ℝ :=
  fun i y => ξ i y + η i (transverseDisplacementMap ξ y)

private theorem transverseDisplacement_descends (ξ : Fin 2 → TransverseCell → ℝ)
    (y : TransversePhase) :
    transverseTorusProjection (transverseDisplacementLift ξ y) =
      transverseDisplacementMap ξ (transverseTorusProjection y) := by
  funext i
  change ((y i+ξ i (transverseTorusProjection y) : ℝ) : UnitAddCircle) =
    (y i : UnitAddCircle) + (ξ i (transverseTorusProjection y) : UnitAddCircle)
  rw [AddCircle.coe_add]

private theorem composeDisplacement_lift (η ξ : Fin 2 → TransverseCell → ℝ) :
    transverseDisplacementLift (composeDisplacement η ξ) =
      transverseDisplacementLift η ∘ transverseDisplacementLift ξ := by
  funext y i
  simp only [Function.comp_apply,transverseDisplacementLift,composeDisplacement,
    ← transverseDisplacement_descends]
  exact (add_assoc _ _ _).symm

private theorem composeDisplacement_smooth (η ξ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hξ : ∀ i, ContDiff ℝ ∞ (ξ i ∘ transverseTorusProjection)) (i : Fin 2) :
    ContDiff ℝ ∞ (composeDisplacement η ξ i ∘ transverseTorusProjection) := by
  have hl : ContDiff ℝ ∞ (transverseDisplacementLift ξ) :=
    contDiff_pi.mpr fun j => (contDiff_apply ℝ ℝ j).add (hξ j)
  have he :
      composeDisplacement η ξ i ∘ transverseTorusProjection =
        (ξ i ∘ transverseTorusProjection) +
          ((η i ∘ transverseTorusProjection) ∘ transverseDisplacementLift ξ) := by
    funext y
    simp only [Function.comp_apply, Pi.add_apply, composeDisplacement, transverseDisplacement_descends]
  rw [he]
  exact (hξ i).add ((hη i).comp hl)

private theorem composeDisplacement_matrix (η ξ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hξ : ∀ i, ContDiff ℝ ∞ (ξ i ∘ transverseTorusProjection)) (y : TransverseCell) :
    transverseDisplacementMatrix (composeDisplacement η ξ) y =
      transverseDisplacementMatrix η (transverseDisplacementMap ξ y) *
        transverseDisplacementMatrix ξ y := by
  let P := transverseProductDisplacement
  have hPη := transverseProductDisplacement_smooth η hη
  have hPξ := transverseProductDisplacement_smooth ξ hξ
  have hPc := transverseProductDisplacement_smooth _ (composeDisplacement_smooth η ξ hη hξ)
  have hL : displacementLift (P (composeDisplacement η ξ)) =
      displacementLift (P η) ∘ displacementLift (P ξ) := by
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [P,displacementLift, transverseProductDisplacement]
    · exact congrFun (congrFun (composeDisplacement_lift η ξ) (fun j => v j.succ)) j
  let A := displacementLift (P η)
  let B := displacementLift (P ξ)
  obtain ⟨v,hv⟩ := torusProjection_quotient.surjective (axialCirclePoint 0 y)
  have hy : transversePoint (torusProjection v) = y := congrArg transversePoint hv
  have hd (z : Phase) : fderiv ℝ (A ∘ B) z =
      (fderiv ℝ A (B z)).comp (fderiv ℝ B z) :=
    (((hPη.lift.differentiable (by simp) (B z)).hasFDerivAt).comp z
      ((hPξ.lift.differentiable (by simp) z).hasFDerivAt)).fderiv
  have hm (i j : Fin 3) :
      displacementMatrix (P (composeDisplacement η ξ)) (torusProjection v) i j =
        ∑ k, displacementMatrix (P η) (torusProjection (B v)) i k *
          displacementMatrix (P ξ) (torusProjection v) k j := by
    rw [← hPc.deriv_toMatrix, hL, hd]
    change ((fderiv ℝ A (B v)).toLinearMap.comp (fderiv ℝ B v).toLinearMap).toMatrix' i j = _
    rw [LinearMap.toMatrix'_comp, Matrix.mul_apply, hPη.deriv_toMatrix, hPξ.deriv_toMatrix]
  have hyB : transversePoint (torusProjection (B v)) = transverseDisplacementMap ξ y := by
    change transversePoint (torusProjection (displacementLift (P ξ) v)) = _
    rw [displacementLift_descends, transversePoint_displacementMap, hy]
  ext i j
  have hh := hm i.succ j.succ
  rw [transverseProductDisplacement_matrix, transverseProductDisplacement_matrix,
    transverseProductDisplacement_matrix, hy, hyB, paddedTransverseMatrix_succ_succ,
    Fin.sum_univ_succ] at hh
  simpa only [paddedTransverseMatrix_succ_zero, paddedTransverseMatrix_zero_succ,
    paddedTransverseMatrix_succ_succ, zero_mul, zero_add, Matrix.mul_apply] using hh

private theorem composeDisplacement_zero (η ξ : Fin 2 → TransverseCell → ℝ)
    (h : Function.LeftInverse (transverseDisplacementLift η) (transverseDisplacementLift ξ)) :
    composeDisplacement η ξ = 0 := by
  funext i x
  obtain ⟨y,rfl⟩ := transverseTorusProjection_surj x
  have hy := congrFun (congrFun (composeDisplacement_lift η ξ) y) i
  change transverseDisplacementLift (composeDisplacement η ξ) y i =
    transverseDisplacementLift η (transverseDisplacementLift ξ y) i at hy
  rw [h y] at hy
  change y i + composeDisplacement η ξ i (transverseTorusProjection y) = y i at hy
  change composeDisplacement η ξ i (transverseTorusProjection y) = 0
  linarith

private theorem transverseDisplacementMatrix_zero (y : TransverseCell) :
    transverseDisplacementMatrix 0 y = 1 := by
  ext i j
  simp [transverseDisplacementMatrix, Matrix.one_apply]

private theorem transverse_congruence_entry (D G : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    (D*G*Dᵀ) i j = ∑ p, ∑ q, D i p*G p q*D j q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- If a smooth marked chart makes the Class 44 product transverse
matrix with unit last coefficient constant, the last-coordinate
profile was constant. -/
theorem productLayer_constant_of_marked_flattening
    (d B : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle))) (hdpos : ∀ x, 0 < d x)
    (hB : ∀ z, 0 < B z)
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hleft : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ q, transverseDisplacementMatrix η y i p *
      productTransverseMatrix d B (fun _ => 1) y p q *
      transverseDisplacementMatrix η y j q) = M i j) :
    ∀ z : ℝ, B (z : UnitAddCircle) = B 0 := by
  let C := firstTransverseOpticalChart d hd hdpos
  let φ := firstOpticalForwardDisplacement C
  let ψ := firstOpticalInverseDisplacement C
  let κ := layeredOpticalStrength d
  let η' := composeDisplacement η ψ
  let ζ' := composeDisplacement φ ζ
  have hφ := firstOpticalForwardDisplacement_smooth C
  have hψ := firstOpticalInverseDisplacement_smooth C
  have hκ : 0 < κ := by
    change 0 < 1/(opticalLength (fun t : ℝ => d (t : UnitAddCircle)) (fun _ => 1))^2
    have h := opticalLength_pos _ (fun _ => 1) hd.continuous continuous_const
      (fun t => hdpos t) (fun _ => zero_lt_one)
    positivity
  have hleft' : Function.LeftInverse (transverseDisplacementLift ζ') (transverseDisplacementLift η') := by
    intro y
    dsimp only [ζ',η']
    rw [composeDisplacement_lift,composeDisplacement_lift,Function.comp_apply,
      Function.comp_apply,hleft]
    exact firstOpticalDisplacement_rightInverse C y
  have hFlat (y : TransverseCell) :
      let L := transverseDisplacementMatrix η' y
      L * (Matrix.diagonal ![κ*B (y 1),1] : Matrix (Fin 2) (Fin 2) ℝ) * Lᵀ = M := by
    obtain ⟨u, rfl⟩ := transverseTorusProjection_surj y
    let v := transverseDisplacementLift ψ u
    let x := transverseTorusProjection v
    let y := transverseTorusProjection u
    have hy : transverseDisplacementMap ψ y = x := (transverseDisplacement_descends ψ u).symm
    have hφv : transverseDisplacementLift φ v = u := firstOpticalDisplacement_rightInverse C u
    have hx : transverseDisplacementMap φ x = y := by
      rw [← transverseDisplacement_descends, hφv]
    let P := transverseDisplacementMatrix φ x
    let Q := transverseDisplacementMatrix ψ y
    let R := transverseDisplacementMatrix η x
    let G := productTransverseMatrix d B (fun _ => 1) x
    have hPQ : Q*P = 1 := by
      have hc := composeDisplacement_matrix ψ φ hψ hφ x
      rw [composeDisplacement_zero ψ φ (firstOpticalDisplacement_leftInverse C),
        transverseDisplacementMatrix_zero,hx] at hc
      exact hc.symm
    have hcong : P*G*Pᵀ = Matrix.diagonal ![κ*B (y 1),1] := by
      ext i j
      rw [transverse_congruence_entry]
      have hi := firstOpticalTransverse_congruence d B (fun _ => 1) hd hdpos v i j
      change (∑ p, ∑ q, P i p*G p q*P j q) =
        firstOpticalLayeredMatrix d B (fun _ => 1)
          (transverseTorusProjection (transverseDisplacementLift φ v)) i j at hi
      rw [hφv] at hi
      fin_cases i <;> fin_cases j <;>
        simpa [firstOpticalLayeredMatrix,layeredTransverseMatrix,κ,y] using hi
    have hR : R*G*Rᵀ = M := by
      ext i j
      rw [transverse_congruence_entry]
      exact hG x i j
    dsimp only [η']
    change transverseDisplacementMatrix (composeDisplacement η ψ) y * _ *
      (transverseDisplacementMatrix (composeDisplacement η ψ) y)ᵀ = M
    rw [composeDisplacement_matrix η ψ hη hψ,hy,← hcong]
    change R*Q*(P*G*Pᵀ)*(R*Q)ᵀ = M
    calc
      _ = ((R*Q)*P)*G*((R*Q)*P)ᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = M := by rw [Matrix.mul_assoc R Q P,hPQ,Matrix.mul_one,hR]
  have hConst := layer_constant_of_flattening_transverse_chart (fun z => κ*B z)
    (fun z => mul_pos hκ (hB z)) η' ζ'
    (composeDisplacement_smooth η ψ hη hψ) (composeDisplacement_smooth φ ζ hφ hζ) hleft' M
    (fun y i j => by rw [← transverse_congruence_entry]; exact congrFun (congrFun (hFlat y) i) j)
  exact fun z => mul_left_cancel₀ hκ.ne' (hConst z)

/-- The source's positive circle factor, used in both transverse
coordinates of the literal product example. -/
def productExampleTransverseProfile (z : UnitAddCircle) : ℝ :=
  layeredExampleTransverseProfile ![0,0,z]

theorem productExampleTransverseProfile_lift (t : ℝ) :
    productExampleTransverseProfile (t : UnitAddCircle) = 2+Real.cos (2*Real.pi*t) := by
  have h : torusProjection (![0,0,t] : Phase) = ![0,0,(t : UnitAddCircle)] := by
    funext i
    fin_cases i <;> simp [torusProjection]
  simpa [productExampleTransverseProfile,h] using layeredExampleTransverseProfile_lift ![0,0,t]

theorem productExampleTransverseProfile_fourier (z : UnitAddCircle) :
    productExampleTransverseProfile z = 2 + (fourier 1 z).re := by
  unfold productExampleTransverseProfile layeredExampleTransverseProfile
  congr 1
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three]
  change (fourier 0 (0 : UnitAddCircle) * fourier 0 0 * fourier 1 z).re = _
  simp only [fourier_zero, one_mul]

theorem productExampleTransverseProfile_pos (x : UnitAddCircle) :
    0 < productExampleTransverseProfile x :=
  zero_lt_one.trans_le (layeredExampleTransverseProfile_floor ![0,0,x])

theorem productExampleTransverseProfile_nonconstant :
    productExampleTransverseProfile ((1/2 : ℝ) : UnitAddCircle) ≠
      productExampleTransverseProfile 0 := by
  rw [← AddCircle.coe_zero, productExampleTransverseProfile_lift,
    productExampleTransverseProfile_lift, show 2*Real.pi*(1/2) = Real.pi by ring,
    mul_zero, Real.cos_pi, Real.cos_zero]
  norm_num

/-- The first principal entry varies along each transverse direction
even when the other circle coordinate is held fixed. -/
theorem productExample_varies_in_both_transverse_coordinates :
    let G := productTransverseMatrix productExampleTransverseProfile productExampleTransverseProfile (fun _ => 1)
    let h : UnitAddCircle := ((1/2 : ℝ) : UnitAddCircle)
    G ![h,0] 0 0 ≠ G ![0,0] 0 0 ∧ G ![0,h] 0 0 ≠ G ![0,0] 0 0 := by
  constructor
  · intro hh
    apply productExampleTransverseProfile_nonconstant
    exact mul_right_cancel₀ (productExampleTransverseProfile_pos 0).ne' hh
  · intro hh
    apply productExampleTransverseProfile_nonconstant
    exact mul_left_cancel₀ (productExampleTransverseProfile_pos 0).ne' hh

/-- The literal two-cosine example admits no smooth marked transverse flattening. -/
theorem productExample_no_marked_transverse_flattening
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hleft : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ ∀ y i j, (∑ p, ∑ q, transverseDisplacementMatrix η y i p *
      productTransverseMatrix productExampleTransverseProfile productExampleTransverseProfile
        (fun _ => 1) y p q * transverseDisplacementMatrix η y j q) = M i j := by
  intro hG
  have hsm : ContDiff ℝ ∞ (fun x : ℝ => productExampleTransverseProfile (x : UnitAddCircle)) := by
    simp_rw [productExampleTransverseProfile_lift]
    fun_prop
  exact productExampleTransverseProfile_nonconstant
    (productLayer_constant_of_marked_flattening _ _ hsm productExampleTransverseProfile_pos
      productExampleTransverseProfile_pos η ζ hη hζ hleft M hG (1/2))

end PeriodicAcoustic.Class44

