import PeriodicAcoustic.SmoothScalarConductivity
import PeriodicAcoustic.SmoothFourierDecay

/-! Smooth periodic multiplication obeys the exact Leibniz rule on
the closed physical Bloch graph. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

private theorem smooth_fourier_summable (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) :
    Summable (mFourierCoeff f) :=
  (hf.summable_fourierCoeff_of_lattice 4
    (fourierIndex_summable_real_norm_inv_pow 4 (by decide))).of_norm

/-- Multiplication by a smooth symbol preserves the original shifted
graph and differentiates with the same weak Fourier Leibniz rule. -/
theorem exists_smoothScalarGraphMultiplier
    (f : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f) (k : Phase) (u : formGraph k) :
    let d (i : Fin 3) : C(Cell,ℂ) := ⟨scalarMomentum i f,(smooth_scalarMomentum hf i).continuous⟩
    ∃ w : formGraph k,
      formGraphValue k w = continuousScalarL2Mul f (formGraphValue k u) ∧
      ∀ i, formGraphGrad k i w =
        continuousScalarL2Mul f (formGraphGrad k i u) +
          continuousScalarL2Mul (d i) (formGraphValue k u) := by
  let d (j : Fin 3) : C(Cell,ℂ) := ⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩
  let b := mFourierCoeff f
  let v := continuousScalarL2Mul f (formGraphValue k u)
  let g (j : Fin 3) := continuousScalarL2Mul f (formGraphGrad k j u)+
    continuousScalarL2Mul (d j) (formGraphValue k u)
  let X : FormAmbient := WithLp.toLp 2 (fun z => z.elim v g)
  let U (S : Finset Index) := fourierScalarGraphMul k S b u
  have hv : Tendsto (fun S => formGraphValue k (U S)) atTop (𝓝 v) := by
    simp_rw [U,fourierScalarGraphMul_value]
    exact tendsto_fourierScalarL2Mul_apply f (smooth_fourier_summable f hf) (formGraphValue k u)
  have hg (j : Fin 3) : Tendsto (fun S => formGraphGrad k j (U S)) atTop (𝓝 (g j)) := by
    have hD : mFourierCoeff (d j) = fun r => b r*((2*Real.pi*r j:ℝ):ℂ) := by
      rw [show ((d j) : Cell → ℂ) = scalarMomentum j f from rfl, fourier_scalarMomentum hf j]
    simp_rw [U,fourierScalarGraphMul_leibniz,← hD]
    exact (tendsto_fourierScalarL2Mul_apply f (smooth_fourier_summable f hf)
      (formGraphGrad k j u)).add
      (tendsto_fourierScalarL2Mul_apply (d j) (smooth_fourier_summable _ (smooth_scalarMomentum hf j))
        (formGraphValue k u))
  have hX : X ∈ formGraph k := by
    apply (mem_formGraph k X).mpr
    intro j n
    change mFourierCoeff (g j) n = (momentum k n j:ℂ)*mFourierCoeff v n
    let E := coefficientCLM n
    have h₁ : Tendsto (fun S => E (formGraphGrad k j (U S))) atTop (𝓝 (E (g j))) :=
      (E.continuous.tendsto _).comp (hg j)
    have h₂ : Tendsto (fun S => (momentum k n j:ℂ)*E (formGraphValue k (U S)))
        atTop (𝓝 ((momentum k n j:ℂ)*E v)) :=
      tendsto_const_nhds.mul ((E.continuous.tendsto _).comp hv)
    have he (S : Finset Index) : E (formGraphGrad k j (U S)) =
        (momentum k n j:ℂ)*E (formGraphValue k (U S)) := by
      simp only [E,coefficientCLM_apply]
      exact (mem_formGraph k _).mp (U S).property j n
    simp_rw [← he] at h₂
    have hh := tendsto_nhds_unique h₁ h₂
    simpa only [E,coefficientCLM_apply] using hh
  exact ⟨⟨X,hX⟩,rfl,fun _ => rfl⟩

end PeriodicAcoustic.Class69

