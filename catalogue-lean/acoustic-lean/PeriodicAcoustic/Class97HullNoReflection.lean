import PeriodicAcoustic.Class97HullReflection
import PeriodicAcoustic.Class97ChiralProfile
import PeriodicAcoustic.Class97AxialRatio
import PeriodicAcoustic.Class97WindingMismatch

/-! The only three possible affine reflections of the Class 97 support
hull contradict, in order, the winding of the axial slice and the chirality
of the two transverse diagonal averages. -/

open MeasureTheory AddCircle
open scoped Matrix ComplexConjugate

namespace PeriodicAcoustic.Class97

noncomputable section

abbrev HullCircleTensor := (Fin 3 → UnitAddCircle) → Matrix (Fin 3) (Fin 3) ℝ

def class97HullCell (x : Fin 3 → ℝ) : Fin 3 → UnitAddCircle := fun j => x j

private theorem class97HullCell_vec (a b c : ℝ) :
    class97HullCell ![a,b,c] = ![(a : UnitAddCircle),(b : UnitAddCircle),(c : UnitAddCircle)] := by
  funext j
  fin_cases j <;> rfl

def class97AxialDiagonalAverage (A : HullCircleTensor) (j : Fin 3) (y z : UnitAddCircle) : ℝ :=
  ∫ t : UnitAddCircle, A ![t, y, z] j j ∂haarAddCircle

def class97HullSpatialLinear (T : HullMatrix) : Matrix (Fin 3) (Fin 3) ℝ :=
  Tᵀ.map (fun z : ℤ => (z : ℝ))

private theorem diag_congruence_U (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (class97HullSpatialLinear class97HullLabelReflectU * M * (class97HullSpatialLinear class97HullLabelReflectU)ᵀ) 1 1 =
      M 1 1 := by
  simp [class97HullSpatialLinear, class97HullLabelReflectU, Matrix.mul_apply, Fin.sum_univ_three]

private theorem diag_congruence_V (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (class97HullSpatialLinear class97HullLabelReflectV * M * (class97HullSpatialLinear class97HullLabelReflectV)ᵀ) 1 1 =
      M 1 1 := by
  simp [class97HullSpatialLinear, class97HullLabelReflectV, Matrix.mul_apply, Fin.sum_univ_three]

private theorem diag_congruence_W (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (class97HullSpatialLinear class97HullLabelReflectW * M * (class97HullSpatialLinear class97HullLabelReflectW)ᵀ) 2 2 =
      M 2 2 := by
  simp [class97HullSpatialLinear, class97HullLabelReflectW, Matrix.mul_apply, Fin.sum_univ_three]

private theorem fourier_one_ofReal_neg (t : ℝ) :
    fourier 1 ((-t : ℝ) : UnitAddCircle) = fourier (-1) (t : UnitAddCircle) := by
  rw [AddCircle.coe_neg]
  simp only [fourier_apply, smul_neg, neg_smul]

/-- The stated diagonal slice identities suffice to exclude affine
reflection invariance of the tensor, conditional only on preservation of
its oriented support-hull edges and those diagonal identities. -/
theorem class97_noAffineReflection_of_diagonal_slices
    (A : HullCircleTensor) (S T : HullMatrix) (b : Fin 3 → ℝ) (r cY cZ : ℝ)
    (scale P : ℝ → ℂ) (g : ℝ → ℝ)
    (hInv : S * T = 1) (hEdge : ∀ v, IsClass97HullEdge v → IsClass97HullEdge (T *ᵥ v))
    (hDet : T.det = -1) (hNotInversion : T ≠ -1)
    (hFixed : ∃ x, class97HullSpatialLift T b x = x)
    (hScale : ∀ y, scale y ≠ 0) (hP : ∀ y, 0 < (P y).re)
    (hg : Continuous g) (hperiod : Function.Periodic g 1)
    (hPhase : ∀ y, fourier 1 ((g y : ℝ) : UnitAddCircle) = conj (P y) / P y)
    (hAxial : ∀ (y : ℝ) (t : UnitAddCircle), (A ![t, (y : UnitAddCircle), 0] 1 1 : ℂ) =
      graphAxialDiagonalSlice (scale y) (g y : UnitAddCircle) t)
    (hCY : cY ≠ 0) (hCZ : cZ ≠ 0)
    (hY : ∀ y : ℝ, class97AxialDiagonalAverage A 1 (y : UnitAddCircle) 0 =
      cY * chiralWeightedProfile r y)
    (hZ : ∀ z : ℝ, class97AxialDiagonalAverage A 2 0 (z : UnitAddCircle) =
      cZ * chiralProfile z)
    (hSmall : ∀ a, ¬ ∀ t, chiralWeightedProfile r (a + t) = chiralWeightedProfile r (a - t)) :
    ¬ ∀ x, A (class97HullCell (class97HullSpatialLift T b x)) =
      class97HullSpatialLinear T * A (class97HullCell x) * (class97HullSpatialLinear T)ᵀ := by
  intro hCov
  rcases class97Hull_spatial_reflection_cases S T b hInv hEdge hDet hNotInversion hFixed with
    ⟨rfl, hLift⟩ | ⟨rfl, hLift⟩ | ⟨rfl, hLift⟩
  · have hDip (t y : ℝ) :
        A ![((-t - y + b 0 : ℝ) : UnitAddCircle), (y : UnitAddCircle), 0] 1 1 =
          A ![(t : UnitAddCircle), (y : UnitAddCircle), 0] 1 1 := by
      have h := congrFun (congrFun (hCov ![t, y, 0]) 1) 1
      rw [diag_congruence_U, hLift] at h
      simpa [class97HullCell_vec] using h
    apply periodicLift_fourier_ne_affineWinding_pos (fun y => -g y) hg.neg
      (fun y => congrArg Neg.neg (hperiod y)) (b 0)
    intro y
    have hh (t : UnitAddCircle) : graphAxialDiagonalSlice (scale y) (g y : UnitAddCircle) t =
        graphAxialDiagonalSlice (scale y) (g y : UnitAddCircle)
          (-t + ((b 0 - y : ℝ) : UnitAddCircle)) := by
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
      have hq := congrArg Complex.ofReal (hDip q y).symm
      rw [hAxial, hAxial] at hq
      have hAdd : ((-q - y + b 0 : ℝ) : UnitAddCircle) =
          -(q : UnitAddCircle) + ((b 0 - y : ℝ) : UnitAddCircle) := by
        rw [show -q - y + b 0 = -q + (b 0 - y) by ring, AddCircle.coe_add, AddCircle.coe_neg]
      exact hAdd ▸ hq
    have h := graphAxialDiagonalSlice_reflection_requires (scale y) (P y)
      (g y : UnitAddCircle) ((b 0 - y : ℝ) : UnitAddCircle) (hScale y) (hP y) (hPhase y) hh
    rw [fourier_one_ofReal_neg, axial_negative_character_inv]
    simpa only [← fourier_one_ofReal_neg, neg_sub] using h
  · have hDip (t y : ℝ) :
        A ![((t + y + b 0 : ℝ) : UnitAddCircle), ((-y + b 1 : ℝ) : UnitAddCircle), 0] 1 1 =
          A ![(t : UnitAddCircle), (y : UnitAddCircle), 0] 1 1 := by
      have h := congrFun (congrFun (hCov ![t, y, 0]) 1) 1
      rw [diag_congruence_V, hLift] at h
      simpa [class97HullCell_vec] using h
    have hAvg (y : ℝ) : class97AxialDiagonalAverage A 1 (y : UnitAddCircle) 0 =
        class97AxialDiagonalAverage A 1 ((b 1 - y : ℝ) : UnitAddCircle) 0 := by
      let f (t : UnitAddCircle) := A ![t, ((b 1 - y : ℝ) : UnitAddCircle), 0] 1 1
      let u : UnitAddCircle := ((y + b 0 : ℝ) : UnitAddCircle)
      have he (t : UnitAddCircle) : A ![t, (y : UnitAddCircle), 0] 1 1 = f (t + u) := by
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
        dsimp only [f, u]
        have hs : ((q : UnitAddCircle) + ((y + b 0 : ℝ) : UnitAddCircle)) =
            ((q + y + b 0 : ℝ) : UnitAddCircle) := by
          rw [← AddCircle.coe_add, add_assoc]
        rw [hs, show b 1 - y = -y + b 1 by ring]
        exact (hDip q y).symm
      unfold class97AxialDiagonalAverage
      simp_rw [he]
      exact integral_add_right_eq_self (μ := haarAddCircle) f u
    have hProfile (y : ℝ) : chiralWeightedProfile r y = chiralWeightedProfile r (b 1 - y) :=
      mul_left_cancel₀ hCY (by simpa only [hY] using hAvg y)
    apply hSmall (b 1 / 2)
    intro t
    simpa only [show b 1 - (b 1 / 2 + t) = b 1 / 2 - t by ring] using hProfile (b 1 / 2 + t)
  · have hDip (t z : ℝ) :
        A ![(t : UnitAddCircle), 0, ((-z + b 2 : ℝ) : UnitAddCircle)] 2 2 =
          A ![(t : UnitAddCircle), 0, (z : UnitAddCircle)] 2 2 := by
      have h := congrFun (congrFun (hCov ![t, 0, z]) 2) 2
      rw [diag_congruence_W, hLift] at h
      simpa [class97HullCell_vec] using h
    have hAvg (z : ℝ) : class97AxialDiagonalAverage A 2 0 (z : UnitAddCircle) =
        class97AxialDiagonalAverage A 2 0 ((b 2 - z : ℝ) : UnitAddCircle) := by
      unfold class97AxialDiagonalAverage
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [show b 2 - z = -z + b 2 by ring]
      exact (hDip q z).symm
    have hProfile (z : ℝ) : chiralProfile z = chiralProfile (b 2 - z) :=
      mul_left_cancel₀ hCZ (by simpa only [hZ] using hAvg z)
    apply chiralProfile_noReflection (b 2 / 2)
    intro t
    simpa only [show b 2 - (b 2 / 2 + t) = b 2 / 2 - t by ring] using hProfile (b 2 / 2 + t)

end

end PeriodicAcoustic.Class97
