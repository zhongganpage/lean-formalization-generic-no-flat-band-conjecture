import PeriodicAcoustic.Class70StretchedEllipticity
import PeriodicAcoustic.Class69WeightedEllipticity

/-! Positive continuous Class 70 input profiles supply the fixed
ellipticity constants for the entire weak-transverse family. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem exists_stretchedLayeredMatchedField_uniform_ellipticity
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hα : ∀ x, 0 < α x) (hαC : Continuous α) (ha : ∀ t, 0 < a t)
    (haC : Continuous a) (hv : ∀ i, Continuous (fun t => v t i))
    (hG : ∀ i j, Continuous (fun t => G t i j))
    (hB : ∀ t (z : Fin 3 → ℝ), z ≠ 0 →
      0 < ∑ i, ∑ j, layeredBlock (a t) (v t) (G t) i j*(z i*z j)) :
    ∃ c > 0, ∃ l > 0, ∀ d ∈ Ioc (0 : ℝ) 1, ∀ ν ε : ℝ, 0 ≤ ν → 0 ≤ ε →
      ν+ε ≤ c*d → ∀ (R : Field), (∀ x i j, |R x i j| ≤ ε) →
      RealElliptic (stretchedLayeredMatchedField α a v G d ν R) (l*d^2) := by
  let B : Field := fun x => layeredBlock (a (x 0)) (v (x 0)) (G (x 0))
  have hBC (i j : Fin 3) : Continuous (fun x => B x i j) := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact haC.comp (continuous_apply 0)
    · exact (hv j).comp (continuous_apply 0)
    · exact (hv i).comp (continuous_apply 0)
    · exact (hG i j).comp (continuous_apply 0)
  obtain ⟨b,hb,hBfloor⟩ := Class69.exists_realElliptic_of_positive_continuous_field B hBC
    (fun x z hz => hB (x 0) z hz)
  obtain ⟨x₀,_,hMin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hαC.continuousOn
  obtain ⟨t₀,_,hMax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set UnitAddCircle).Nonempty)
    haC.continuousOn
  let c := (α x₀/a t₀)*b/6
  let l := (α x₀/a t₀)*b/2
  have hRatio : 0 < α x₀/a t₀ := div_pos (hα x₀) (ha t₀)
  refine ⟨c,by dsimp only [c]; positivity,l,by dsimp only [l]; positivity,?_⟩
  intro d hd ν ε hν hε hSmall R hR
  exact realElliptic_stretchedLayeredMatchedField_of_small_error α a v G d ν ε (α x₀) (a t₀) b
    R hd.1 hd.2 hν hε (hα x₀) hb (fun x => hMin (mem_univ x)) ha
    (fun t => hMax (mem_univ t)) hBfloor hR hSmall

end PeriodicAcoustic.Class70
