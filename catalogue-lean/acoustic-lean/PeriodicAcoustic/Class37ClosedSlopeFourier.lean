import PeriodicAcoustic.Class31OpticalFourier
import PeriodicAcoustic.Class43PeriodicShear

/-! Finite Fourier closure for the laboratory closed-slope tensor. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class37

open Class31 Class43
attribute [local instance] circleHaarMeasureSpace

private def waveDerivativeTerm (j : Fin 3) (p : OpticalFourierTerm) : OpticalFourierTerm :=
  (p.1,p.2*(((2*Real.pi*(p.1 j : ℝ) : ℝ) : ℂ)*Complex.I))

private theorem waveList_hasDerivAt (L : List OpticalFourierTerm) (x : Cell) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => (L.map (fun p => p.2*mFourier p.1 (x+coordinateShift j t))).sum)
      ((L.map (fun p => (waveDerivativeTerm j p).2*mFourier p.1 x)).sum) 0 := by
  induction L with
  | nil => simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  | cons p L ih =>
      have hp := (wave_translation_deriv p.1 j x 0).const_mul p.2
      simp only [coordinateShift_zero,add_zero] at hp
      have h := hp.add ih
      change HasDerivAt (fun t : ℝ => p.2*mFourier p.1 (x+coordinateShift j t) +
        (L.map (fun q => q.2*mFourier q.1 (x+coordinateShift j t))).sum) _ 0 at h
      simpa only [List.map_cons,List.sum_cons,waveDerivativeTerm,mul_assoc] using h

/-- Taking an actual coordinate derivative preserves finite Fourier
support. The witness multiplies each coefficient by its exact momentum. -/
theorem finiteRealFourier_realCoordinateDeriv {f : Cell → ℝ}
    (hf : FiniteRealFourier f) (hs : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : Fin 3) :
    FiniteRealFourier (realCoordinateDeriv j f) := by
  obtain ⟨L,hL⟩ := hf
  refine ⟨L.map (waveDerivativeTerm j),fun x => ?_⟩
  change (realCoordinateDeriv j f x : ℂ) =
    ((L.map (waveDerivativeTerm j)).map (fun p => p.2*mFourier p.1 x)).sum
  rw [← congrFun (coordinateDeriv_ofReal f hs j) x]
  unfold coordinateDeriv
  have heq : (fun t : ℝ => (f (x+coordinateShift j t) : ℂ)) =
      fun t => (L.map (fun p => p.2*mFourier p.1 (x+coordinateShift j t))).sum :=
    funext fun t => hL (x+coordinateShift j t)
  rw [heq,(waveList_hasDerivAt L x j).deriv,List.map_map]
  rfl

private theorem finiteRealFourier_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Cell → ℝ)
    (hf : ∀ i ∈ S, FiniteRealFourier (f i)) :
    FiniteRealFourier (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using FiniteRealFourier.const 0
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- The laboratory tensor has finite Fourier entries whenever its
profile, transverse entries and smooth slope potential do. -/
theorem closedSlopeField_finiteRealFourier
    {α ψ : Cell → ℝ} (hα : FiniteRealFourier α) (hψ : FiniteRealFourier ψ)
    (hsψ : SmoothPeriodicScalar (fun x => (ψ x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, FiniteRealFourier (fun x => G (transversePoint x) i j))
    (c : Fin 2 → ℝ) (i j : Fin 3) :
    FiniteRealFourier (fun x => closedSlopeField α G c ψ x i j) := by
  let θ (x : Cell) (l : Fin 2) := c l+realCoordinateDeriv l.succ ψ x
  have hθ (l : Fin 2) : FiniteRealFourier (fun x => θ x l) :=
    (FiniteRealFourier.const (c l)).add (finiteRealFourier_realCoordinateDeriv hψ hsψ l.succ)
  have hLift (l : Fin 2) (q : Fin 3) : FiniteRealFourier (fun x => horizontalLift (θ x) l q) := by
    refine Fin.cases (hθ l) (fun p => ?_) q
    exact FiniteRealFourier.const (if p = l then 1 else 0)
  have hax : FiniteRealFourier (fun x => if i = 0 ∧ j = 0 then α x else 0) := by
    by_cases hij : i = 0 ∧ j = 0
    · simpa only [ite_eq_left hij] using hα
    · simpa only [ite_eq_right hij] using FiniteRealFourier.const 0
  change FiniteRealFourier (fun x =>
    (if i = 0 ∧ j = 0 then α x else 0) +
      ∑ l, ∑ m, horizontalLift (θ x) l i * G (transversePoint x) l m * horizontalLift (θ x) m j)
  apply hax.add
  apply finiteRealFourier_finset_sum
  intro l _
  apply finiteRealFourier_finset_sum
  intro m _
  exact ((hLift l i).mul (hG l m)).mul (hLift m j)

end PeriodicAcoustic.Class37
