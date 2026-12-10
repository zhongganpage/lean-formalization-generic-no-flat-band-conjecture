import PeriodicAcoustic.Class03FriedlanderBridge
import PeriodicAcoustic.Class97GraphReflection

/-! Reflection exclusion for the graph-symmetrized acoustic field. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class97

private theorem smooth_displacement_entry {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ)
    (i j : Fin 3) : ContDiff ℝ ∞ (fun x => displacementMatrix χ (torusProjection x) i j) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (displacementLift χ)) := hχ.lift.fderiv_right (by simp)
  have hfun : (fun x => displacementMatrix χ (torusProjection x) i j) =
      fun x => (fderiv ℝ (displacementLift χ) x (coordinateUnit j)) i := by
    funext x
    have h := congrFun (congrFun (hχ.deriv_toMatrix x) i) j
    rw [LinearMap.toMatrix'_apply] at h
    exact h.symm
  rw [hfun]
  exact (contDiff_apply ℝ ℝ i).comp (hD.clm_apply contDiff_const)

theorem smooth_shearPullback_entries (ψ : Cell → ℝ) (A : Field)
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A (torusProjection x) i j)) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => shearPullbackField ψ A (torusProjection x) i j) := by
  simp_rw [shearPullbackField_entry, ← displacementLift_descends]
  apply ContDiff.sum
  intro l _
  apply ContDiff.sum
  intro m _
  have h1 := smooth_displacement_entry (smooth_shearDisplacement hs) i l
  have hneg : ContDiff ℝ ∞ ((-ψ) ∘ torusProjection) := hs.neg
  have h2 := (hA l m).comp (smooth_shearDisplacement hneg).lift
  have h3 := smooth_displacement_entry (smooth_shearDisplacement hs) j m
  exact (h1.mul h2).mul h3

private theorem reflect_torusProjection (x : Phase) :
    coordinateReflection 0 (torusProjection x) = torusProjection (coordinateReflection 0 x) := by
  funext i
  by_cases hi : i = 0 <;> simp [coordinateReflection, torusProjection, hi]

private theorem smooth_axialSymmetrize {Q : Cell → ℝ} {A : Field}
    (hQ : ContDiff ℝ ∞ (Q ∘ torusProjection))
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A (torusProjection x) i j)) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => axialSymmetrize Q A (torusProjection x) i j) := by
  have hR : ContDiff ℝ ∞ (coordinateReflection (X := ℝ) 0 : Phase → Phase) := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j = 0
    · simpa only [coordinateReflection,hj,ite_true] using (contDiff_apply ℝ ℝ j).neg
    · simpa only [coordinateReflection,hj,ite_false] using contDiff_apply ℝ ℝ j
  simp only [axialSymmetrize, axialReflectTensor, reflect_torusProjection]
  exact hQ.mul ((hA i j).add ((contDiff_const.mul ((hA i j).comp hR)).mul contDiff_const))

/-- The actual curved symmetrization has no flat band at any energy from
the centered Euclidean reflection theorem and the verified shear transport. -/
theorem graphSymmetrize_noFlat_from_reflection
    (friedlander : Class03.FriedlanderReflectionTheorem) (ψ Q : Cell → ℝ) (A : Field)
    (hψ : TransverseFunction ψ) (hQ : TransverseFunction Q)
    (hsψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hsQ : ContDiff ℝ ∞ (Q ∘ torusProjection))
    (hsA : ∀ i j, ContDiff ℝ ∞ (fun x => A (torusProjection x) i j))
    (hSym : ∀ x i j, A x i j = A x j i)
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hpos : ∀ x, q ≤ Q x) (hell : RealElliptic A a) :
    NoFlatOn (graphSymmetrize ψ Q A) Set.univ := by
  let C := shearPullbackField (-ψ) A
  let B := axialSymmetrize Q C
  have hneg : TransverseFunction (-ψ) := fun x y h => congrArg Neg.neg (hψ x y h)
  obtain ⟨b, hb, hC⟩ := shearPullbackField_elliptic hneg hsψ.neg ha hell
  have hB : RealElliptic B (2*q*b) := axialSymmetrize_elliptic hb.le hq.le hpos hC
  have hCS : ∀ x i j, C x i j = C x j i := shearPullbackField_symmetric (-ψ) hSym
  have hBS (x : Cell) (i j : Fin 3) : B x i j = B x j i := by
    simp only [B, axialSymmetrize, axialReflectTensor]
    rw [hCS x i j, hCS (coordinateReflection 0 x) i j]
    ring
  have hRef := axialSymmetrize_reflectionInvariant hQ C
  have hNF : NoFlatOn B Set.univ := Class03.noFlat_of_reflection_hyperplane friedlander
    B _ (by positivity) hB hBS
    (smooth_axialSymmetrize hsQ (smooth_shearPullback_entries (-ψ) A hsψ.neg hsA)) 0 0 (by
      intro x i j
      have hz : torusProjection (0 : Phase) = 0 := by funext l; simp [torusProjection]
      simpa only [hz, sub_zero, add_zero] using hRef x i j)
  intro E hE
  obtain ⟨k, hk⟩ := hNF E hE
  exact ⟨k, fun h => hk ((shearPullbackField_present_iff hψ hsψ B k E).mp h)⟩

end PeriodicAcoustic.Class97
