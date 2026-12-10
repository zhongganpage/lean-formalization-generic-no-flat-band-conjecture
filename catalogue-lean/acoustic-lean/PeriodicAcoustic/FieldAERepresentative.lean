import PeriodicAcoustic.CompactWindowStability

/-! Conductivities that agree almost everywhere have identical weak fibres.
On a null exceptional set, one may use a single matrix that satisfies all
the prescribed pointwise constraints. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem BoundedField.congr_ae {A B : Field} (hA : BoundedField A)
    (hAB : A =ᵐ[volume] B) : BoundedField B := by
  constructor
  · intro i j
    exact (hA.measurable i j).congr (hAB.mono fun _ hx => congrFun (congrFun hx i) j)
  · obtain ⟨b,hb⟩ := hA.bound
    refine ⟨b,fun i j => ?_⟩
    filter_upwards [hAB,hb i j] with x hx hb'
    rwa [← hx]

theorem affineField_congr_ae {A A' B B' : Field}
    (hA : A =ᵐ[volume] A') (hB : B =ᵐ[volume] B') (s : ℝ) :
    affineField A B s =ᵐ[volume] affineField A' B' s := by
  filter_upwards [hA,hB] with x hx hy
  funext i j
  simp only [affineField,hx,hy]

/-- Each bounded multiplier depends only on the coefficient's almost-everywhere class. -/
theorem fieldEntryCLM_congr_ae {A B : Field} (hA : BoundedField A) (hB : BoundedField B)
    (hAB : A =ᵐ[volume] B) (i j : Fin 3) : fieldEntryCLM A hA i j = fieldEntryCLM B hB i j := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j u,fieldEntryCLM_ae B hB i j u,hAB] with x hx hy hxy
  rw [hx,hy,hxy]

theorem weakForm_congr_ae {A B : Field} (hAB : A =ᵐ[volume] B)
    {k : Phase} (v u : FormVector k) : weakForm A v u = weakForm B v u := by
  apply integral_congr_ae
  filter_upwards [hAB] with x hx
  simp only [pairing,hx]

/-- Changing coefficients on a null set leaves every real weak fibre unchanged. -/
theorem present_congr_ae {A B : Field} (hAB : A =ᵐ[volume] B) (k : Phase) (E : ℝ) :
    Present A k E ↔ Present B k E := by
  constructor <;> rintro ⟨u,hu,h⟩ <;> refine ⟨u,hu,fun v => ?_⟩
  · rw [← weakForm_congr_ae hAB]
    exact h v
  · rw [weakForm_congr_ae hAB]
    exact h v

theorem flat_congr_ae {A B : Field} (hAB : A =ᵐ[volume] B) (E : ℝ) :
    Flat A E ↔ Flat B E :=
  forall_congr' fun k => present_congr_ae hAB k E

/-- A matrix constraint holding simultaneously almost everywhere can be enforced
everywhere in a bounded representative. The exceptional points use one fixed
matrix from the common full-measure set. -/
theorem BoundedField.exists_pointwise_representative {A : Field} (hA : BoundedField A)
    (P : (Fin 3 → Fin 3 → ℝ) → Prop) (hP : ∀ᵐ x : Cell ∂volume, P (A x)) :
    ∃ B : Field, A =ᵐ[volume] B ∧ BoundedField B ∧ ∀ x, P (B x) := by
  classical
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let _ : (ae (volume : Measure Cell)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x₀,hx₀⟩ := hP.exists
  let B : Field := fun x => if P (A x) then A x else A x₀
  have hAB : A =ᵐ[volume] B := hP.mono fun x hx => by simp [B,hx]
  refine ⟨B,hAB,hA.congr_ae hAB,fun x => ?_⟩
  by_cases hx : P (A x)
  · simpa only [B,ite_eq_left hx] using hx
  · simpa only [B,ite_eq_right hx] using hx₀

/-- Simultaneous almost-everywhere symmetry and ellipticity can be represented
pointwise with exactly the same ellipticity floor and the given entry bound. -/
theorem BoundedField.exists_symmetric_elliptic_representative {A : Field} (hA : BoundedField A)
    {a M : ℝ} (hsym : ∀ᵐ x : Cell ∂volume, ∀ i j, A x i j = A x j i)
    (hell : ∀ᵐ x : Cell ∂volume, ∀ v : Phase,
      a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j))
    (hbound : ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) :
    ∃ B : Field, A =ᵐ[volume] B ∧ BoundedField B ∧ (∀ x i j, B x i j = B x j i) ∧
      RealElliptic B a ∧ ∀ x i j, |B x i j| ≤ M := by
  let P (C : Fin 3 → Fin 3 → ℝ) : Prop := (∀ i j, C i j = C j i) ∧
    (∀ v : Phase, a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, C i j * (v i * v j)) ∧
    ∀ i j, |C i j| ≤ M
  have hb : ∀ᵐ x : Cell ∂volume, ∀ i j, |A x i j| ≤ M :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hbound i)
  obtain ⟨B,hAB,hB,hP⟩ := hA.exists_pointwise_representative P (hsym.and (hell.and hb))
  exact ⟨B,hAB,hB,fun x => (hP x).1,fun x => (hP x).2.1,fun x => (hP x).2.2⟩

end PeriodicAcoustic
