import PeriodicAcoustic.Class71OpticalPhysicalCongruence
import PeriodicAcoustic.Class71WeightedSignThreshold
import PeriodicAcoustic.ComplexPhysicalPersistence

/-! The matched optical escape phase excludes real flat energies for
the physical tensor. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class66

attribute [local instance] circleHaarMeasureSpace

theorem optical_congruence_injective {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] (J P : U →L[ℂ] U)
    (hJ : Function.Bijective J) (hP : Function.Injective P) :
    Function.Injective (J.adjoint.comp (P.comp J)) := by
  have hJAdj : Function.Injective J.adjoint := by
    intro u v huv
    apply ext_inner_left ℂ
    intro x
    obtain ⟨w,rfl⟩ := hJ.2 x
    rw [← J.adjoint_inner_right, ← J.adjoint_inner_right, huv]
  exact hJAdj.comp (hP.comp hJ.1)

set_option maxHeartbeats 950000 in
theorem optical_physical_not_flat_of_matchedGraph
    (A : Field) (hA : BoundedField A) (e : ℝ) (he : 0 < e) (hEll : RealElliptic A e)
    (b ρ₀ : C(Cell,ℝ)) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGs : ∀ y i j, G y i j = G y j i) (c : TransversePhase) (d γ : ℝ) (hγ : 0 ≤ γ)
    (hB : BoundedField (stationaryField b (scaleTransverseTensor G (d^2)) c))
    (hBs : ∀ i j, SmoothPeriodicScalar
      (fun x => (stationaryField b (scaleTransverseTensor G (d^2)) c x i j : ℂ)))
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfPos : ∀ x, 0 < f x)
    (hScale : ∀ x i j, A x i j = stationaryField b (scaleTransverseTensor G (d^2)) c x i j * f x^2)
    (hρ : ∀ x, 1 / f x ^ 2 = ρ₀ x - γ * b x) (E : ℝ) (hE : 0 ≤ E)
    (β : TransversePhase) (hInject :
      Function.Injective (opticalMatchedGraphPencil b ρ₀
        (opticalGaugeCorrection (stationaryField b (scaleTransverseTensor G (d^2)) c) f hBs hf hfPos)
        G c β d (Real.sqrt (γ*E)) E hB)) :
    ¬ Flat A E := by
  obtain ⟨J,hJ,hCong⟩ := exists_optical_physical_congruence A hA b ρ₀ G hGs c d γ hγ hB hBs
    f hf hfPos hScale hρ E hE β
  apply not_flat_of_complex_injective A hA e he hEll E
    (complexLinkedPhase β c ((Real.pi : ℂ)+Complex.I*(Real.sqrt (γ*E) : ℂ)))
  rw [← hCong]
  exact optical_congruence_injective _ _ hJ hInject

end PeriodicAcoustic.Class71

