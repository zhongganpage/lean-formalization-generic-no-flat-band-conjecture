import PeriodicAcoustic.Class70StretchedUniformEllipticity

/-! The quantitative physical floor excludes low flat energies for
the entire weak-transverse layered family. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem continuous_stretchedLayeredMatchedField
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (d ν : ℝ) (R : Field) (hα : Continuous α) (ha : ∀ t, a t ≠ 0)
    (haC : Continuous a) (hv : ∀ i, Continuous (fun t => v t i))
    (hG : ∀ i j, Continuous (fun t => G t i j)) (hR : ∀ i j, Continuous (fun x => R x i j))
    (i j : Fin 3) :
    Continuous (fun x => stretchedLayeredMatchedField α a v G d ν R x i j) := by
  have hLayer : ∀ i j, Continuous (fun x : Cell => layeredBlock (a (x 0)) (v (x 0)) (G (x 0)) i j) := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact haC.comp (continuous_apply 0)
    · exact (hv j).comp (continuous_apply 0)
    · exact (hv i).comp (continuous_apply 0)
    · exact (hG i j).comp (continuous_apply 0)
  have hRatio : Continuous (fun x => (α x+ν)/a (x 0)) :=
    (hα.add continuous_const).div (haC.comp (continuous_apply 0)) (fun x => ha (x 0))
  exact (continuous_const.mul (((hRatio.mul (hLayer i j)).sub continuous_const).add (hR i j))).mul continuous_const

/-- One order-d coefficient radius gives a common low-energy exclusion
window of size d² for every continuous input perturbation. -/
theorem exists_stretchedLayeredMatchedField_noFlatOn_lowEnergy
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hα : ∀ x, 0 < α x) (hαC : Continuous α) (ha : ∀ t, 0 < a t)
    (haC : Continuous a) (hv : ∀ i, Continuous (fun t => v t i))
    (hG : ∀ i j, Continuous (fun t => G t i j))
    (hB : ∀ t (z : Fin 3 → ℝ), z ≠ 0 →
      0 < ∑ i, ∑ j, layeredBlock (a t) (v t) (G t) i j*(z i*z j)) :
    ∃ c > 0, ∃ l > 0, ∀ d ∈ Ioc (0 : ℝ) 1, ∀ ν ε : ℝ, 0 ≤ ν → 0 ≤ ε →
      ν+ε ≤ c*d → ∀ (R : Field), (∀ i j, Continuous (fun x => R x i j)) →
        (∀ x i j, |R x i j| ≤ ε) →
      NoFlatOn (stretchedLayeredMatchedField α a v G d ν R) (Iio (4*Real.pi^2*(l*d^2))) := by
  obtain ⟨c,hc,l,hl,hEll⟩ :=
    exists_stretchedLayeredMatchedField_uniform_ellipticity α a v G hα hαC ha haC hv hG hB
  refine ⟨c,hc,l,hl,fun d hd ν ε hν hε hSmall R hRC hR E hE => ?_⟩
  let A := stretchedLayeredMatchedField α a v G d ν R
  have hLd : 0 < l*d^2 := mul_pos hl (sq_pos_of_pos hd.1)
  have hA := continuous_boundedField
    (continuous_stretchedLayeredMatchedField α a v G d ν R hαC (fun t => (ha t).ne') haC hv hG hRC)
  have hAEll := hEll d hd ν ε hν hε hSmall R hR
  by_cases hE₀ : 0 ≤ E
  · exact low_energy_noFlatOn A (l*d^2) hLd hA hAEll E ⟨hE₀,hE⟩
  · exact ⟨0,fun h => hE₀ (present_nonneg hLd.le hA hAEll h)⟩

end PeriodicAcoustic.Class70
