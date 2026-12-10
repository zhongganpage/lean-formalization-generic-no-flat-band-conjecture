import PeriodicAcoustic.Class70IndependentOpticalField
import PeriodicAcoustic.Class70PrimitivePeriod
import PeriodicAcoustic.Class31OpticalFourier

/-! Both fast Class 70 constructions preserve finite Fourier principal
coefficients for finite Fourier input profiles. -/

noncomputable section

open UnitAddTorus Matrix

namespace PeriodicAcoustic.Class70

open Class31 Class35

theorem mFourier_axialCoverCell (N : ℕ) (n : Index) (x : Cell) :
    mFourier n (axialCoverCell N x) = mFourier (Function.update n 0 ((N : ℤ)*n 0)) x := by
  have h₀ : fourier (n 0) (N • x 0) = fourier ((N : ℤ)*n 0) (x 0) := by
    simp only [fourier_apply]
    rw [← natCast_zsmul (n := N),smul_smul,mul_comm (n 0)]
  have hax : axialCoverCell N x 0 = N • x 0 := rfl
  have hx₁ : axialCoverCell N x 1 = x 1 := rfl
  have hx₂ : axialCoverCell N x 2 = x 2 := rfl
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_three,hax,hx₁,hx₂,
    Function.update_self,Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),h₀]

theorem finiteRealFourier_axialCoverCell (N : ℕ) {f : Cell → ℝ} (hf : FiniteRealFourier f) :
    FiniteRealFourier (fun x => f (axialCoverCell N x)) := by
  obtain ⟨L,hL⟩ := hf
  let σ (t : OpticalFourierTerm) : OpticalFourierTerm :=
    (Function.update t.1 0 ((N : ℤ)*t.1 0),t.2)
  refine ⟨L.map σ,fun x => ?_⟩
  have h := hL (axialCoverCell N x)
  change (f (axialCoverCell N x) : ℂ) =
    ((L.map σ).map (fun t => t.2*mFourier t.1 x)).sum
  change (f (axialCoverCell N x) : ℂ) =
    (L.map (fun t => t.2*mFourier t.1 (axialCoverCell N x))).sum at h
  rw [h,List.map_map]
  simp only [mFourier_axialCoverCell,σ]
  rfl

theorem finiteRealFourier_independentProfileField
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hα : FiniteRealFourier α)
    (hb : ∀ j, FiniteRealFourier (fun x : Cell => b j (x 0)))
    (hu : ∀ j, FiniteRealFourier (fun x : Cell => u j (x j.succ))) (i j : Fin 3) :
    FiniteRealFourier (fun x => independentProfileField α b u N x i j) := by
  unfold independentProfileField
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hα
    · have hB : FiniteRealFourier (fun x : Cell => b j (N • x 0)) :=
        finiteRealFourier_axialCoverCell N (hb j)
      exact (hα.mul hB).mul (hu j)
  · simpa only [Matrix.diagonal_apply_ne _ hij] using (FiniteRealFourier.const 0)

theorem finiteRealFourier_primitiveMatchedFast
    (N : ℕ) (α : Cell → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hα : FiniteRealFourier α) (hG : ∀ i j, FiniteRealFourier (fun x : Cell => G (x 0) i j))
    (i j : Fin 3) :
    FiniteRealFourier (fun x => primitiveMatchedField N α G (axialCoverCell N x) i j) := by
  apply finiteRealFourier_axialCoverCell N (f := fun x => primitiveMatchedField N α G x i j)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hα
  · exact FiniteRealFourier.const 0
  · exact FiniteRealFourier.const 0
  · exact ((FiniteRealFourier.const 1).add ((FiniteRealFourier.const ((N : ℝ)^2)).mul hα)).mul (hG i j)

end PeriodicAcoustic.Class70
