import PeriodicAcoustic.FormGraphSplit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Finite Fourier trials approximate both sides of an exterior elimination
in operator norm. The low space is finite dimensional. -/

noncomputable section

open Filter UnitAddTorus InnerProductSpace ContinuousLinearMap
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- An exterior graph vector has no modes outside the prescribed trial set. -/
def ExteriorFourierSupported {k : Phase} {S : Finset Index} (F : Finset Index)
    (u : exteriorGraph k S) : Prop :=
  ∀ n ∉ F, mFourierCoeff (formGraphEquiv k u.1).val n = 0

/-- Fourier truncation preserves the omitted low modes. -/
def truncateExterior {k : Phase} {S : Finset Index} (F : Finset Index) (u : exteriorGraph k S) :
    exteriorGraph k S := by
  refine ⟨(formGraphEquiv k).symm (truncateFormVector k F (formGraphEquiv k u.1)), ?_⟩
  rw [mem_exteriorGraph, Equiv.apply_symm_apply]
  intro n hn
  have hu := (mem_exteriorGraph k S u.1).mp u.2 n hn
  simp [truncateFormVector, fourierCoeff_polynomial, hu]

theorem truncateExterior_supported {k : Phase} {S : Finset Index} (F : Finset Index)
    (u : exteriorGraph k S) : ExteriorFourierSupported F (truncateExterior F u) := by
  intro n hn
  change mFourierCoeff (formGraphEquiv k ((formGraphEquiv k).symm
    (truncateFormVector k F (formGraphEquiv k u.1)))).val n = 0
  rw [Equiv.apply_symm_apply]
  simp [truncateFormVector, fourierCoeff_polynomial, hn]

theorem tendsto_truncateExterior {k : Phase} {S : Finset Index} (u : exteriorGraph k S) :
    Tendsto (fun F => truncateExterior F u) atTop (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  let f := formGraphEquiv k u.1
  have h : Tendsto (fun F : Finset Index => fun j : Option (Fin 3) =>
      j.elim (truncateFormVector k F f).val (truncateFormVector k F f).grad)
      atTop (𝓝 (fun j => j.elim f.val f.grad)) := by
    apply tendsto_pi_nhds.mpr
    rintro (_ | j)
    · exact tendsto_truncate_val k f
    · exact tendsto_truncate_grad k f j
  have h' := (PiLp.continuous_toLp (p := 2) (β := fun _ : Option (Fin 3) => CellL2)
    |>.tendsto (fun j => j.elim f.val f.grad)).comp h
  have he : (formGraphEquiv k).symm f = u.1 := Equiv.symm_apply_apply _ _
  change Tendsto (fun F => ((formGraphEquiv k).symm (truncateFormVector k F f)).1)
    atTop (𝓝 u.1.1)
  rw [← he]
  exact h'

namespace ComplexResidual

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

variable {k : Phase} {S : Finset Index}

private def columnBasis (k : Phase) (S : Finset Index) :=
  stdOrthonormalBasis ℂ (lowGraph k S)

/-- Truncate each right trial column in the graph norm. -/
def rightFourierTrial (T : lowGraph k S →L[ℂ] exteriorGraph k S) (F : Finset Index) :
    lowGraph k S →L[ℂ] exteriorGraph k S :=
  ∑ i, rankOne ℂ (truncateExterior F (T (columnBasis k S i))) (columnBasis k S i)

/-- Truncate the adjoint columns of the left trial in the graph norm. -/
def leftFourierTrial (T : exteriorGraph k S →L[ℂ] lowGraph k S) (F : Finset Index) :
    exteriorGraph k S →L[ℂ] lowGraph k S :=
  ∑ i, rankOne ℂ (columnBasis k S i) (truncateExterior F
    (adjoint (𝕜 := ℂ) (E := exteriorGraph k S) (F := lowGraph k S) T (columnBasis k S i)))

private theorem tendsto_sum_clm {X Y I J : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] {l : Filter J}
    (f : I → J → X →L[ℂ] Y) (g : I → X →L[ℂ] Y) (h : ∀ i, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun j => ∑ i, f i j) l (𝓝 (∑ i, g i)) :=
  tendsto_finsetSum _ (fun i _ => h i)

private theorem tendsto_rankOne_of_left {X Y J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {l : Filter J} {f : J → Y} {y : Y}
    (h : Tendsto f l (𝓝 y)) (x : X) : Tendsto (fun j => rankOne ℂ (f j) x) l (𝓝 (rankOne ℂ y x)) := by
  let R : Y →L[ℂ] (X →L[ℂ] Y) := (rankOne ℂ (E := Y) (F := X)).flip x
  change Tendsto (fun j => R (f j)) l (𝓝 (R y))
  exact (R.continuous.tendsto y).comp h

theorem tendsto_rightFourierTrial (T : lowGraph k S →L[ℂ] exteriorGraph k S) :
    Tendsto (rightFourierTrial T) atTop (𝓝 T) := by
  classical
  let nl : NormedSpace ℂ (lowGraph k S) := (Submodule.innerProductSpace (lowGraph k S)).toNormedSpace
  let ne : NormedSpace ℂ (exteriorGraph k S) := (Submodule.innerProductSpace (exteriorGraph k S)).toNormedSpace
  let b := columnBasis k S
  let f (i : Fin (Module.finrank ℂ (lowGraph k S))) (F : Finset Index) :
      lowGraph k S →L[ℂ] exteriorGraph k S := rankOne ℂ (truncateExterior F (T (b i))) (b i)
  let g (i : Fin (Module.finrank ℂ (lowGraph k S))) : lowGraph k S →L[ℂ] exteriorGraph k S :=
    rankOne ℂ (T (b i)) (b i)
  have he : (∑ i, g i) = T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [g, sum_apply, rankOne_apply, ← map_smul, ← map_sum, b.sum_repr']
  have hf (i : Fin (Module.finrank ℂ (lowGraph k S))) : Tendsto (f i) atTop (𝓝 (g i)) := by
    exact @tendsto_rankOne_of_left (lowGraph k S) (exteriorGraph k S) (Finset Index)
      _ (Submodule.innerProductSpace (lowGraph k S)) _ (Submodule.innerProductSpace (exteriorGraph k S))
      _ _ _ (tendsto_truncateExterior (T (b i))) (b i)
  have h : Tendsto (rightFourierTrial T) atTop (𝓝 (∑ i, g i)) :=
    @tendsto_sum_clm (lowGraph k S) (exteriorGraph k S) _ _ _ nl _ ne _ _ f g hf
  simpa only [he] using h

theorem tendsto_leftFourierTrial (T : exteriorGraph k S →L[ℂ] lowGraph k S) :
    Tendsto (leftFourierTrial T) atTop (𝓝 T) := by
  classical
  let nl : NormedSpace ℂ (lowGraph k S) := (Submodule.innerProductSpace (lowGraph k S)).toNormedSpace
  let ne : NormedSpace ℂ (exteriorGraph k S) := (Submodule.innerProductSpace (exteriorGraph k S)).toNormedSpace
  let b := columnBasis k S
  let T' := adjoint (𝕜 := ℂ) (E := exteriorGraph k S) (F := lowGraph k S) T
  let f (i : Fin (Module.finrank ℂ (lowGraph k S))) (F : Finset Index) :
      exteriorGraph k S →L[ℂ] lowGraph k S := rankOne ℂ (b i) (truncateExterior F (T' (b i)))
  let g (i : Fin (Module.finrank ℂ (lowGraph k S))) : exteriorGraph k S →L[ℂ] lowGraph k S :=
    rankOne ℂ (b i) (T' (b i))
  have he : (∑ i, g i) = T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [g, sum_apply, rankOne_apply, T', ContinuousLinearMap.adjoint_inner_left, b.sum_repr']
  have hf (i : Fin (Module.finrank ℂ (lowGraph k S))) : Tendsto (f i) atTop (𝓝 (g i)) := by
    exact ((rankOne ℂ (b i)).continuous.tendsto _).comp (tendsto_truncateExterior (T' (b i)))
  have h : Tendsto (leftFourierTrial T) atTop (𝓝 (∑ i, g i)) :=
    @tendsto_sum_clm (exteriorGraph k S) (lowGraph k S) _ _ _ ne _ nl _ _ f g hf
  simpa only [he] using h

theorem rightFourierTrial_supported (T : lowGraph k S →L[ℂ] exteriorGraph k S)
    (F : Finset Index) (v : lowGraph k S) : ExteriorFourierSupported F (rightFourierTrial T F v) := by
  classical
  intro n hn
  let L : exteriorGraph k S →L[ℂ] ℂ := (coefficientCLM n).comp
    ((formGraphValue k).comp (exteriorGraph k S).subtypeL)
  have hL (x : exteriorGraph k S) : L x = mFourierCoeff (formGraphEquiv k x.1).val n :=
    coefficientCLM_apply _ _
  rw [← hL]
  simp only [rightFourierTrial, sum_apply, rankOne_apply, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro i _
  have hi := truncateExterior_supported F (T (columnBasis k S i)) n hn
  rw [← hL] at hi
  rw [hi, smul_zero]

theorem leftFourierTrial_adjoint_supported (T : exteriorGraph k S →L[ℂ] lowGraph k S)
    (F : Finset Index) (v : lowGraph k S) :
    ExteriorFourierSupported F (adjoint (𝕜 := ℂ) (E := exteriorGraph k S) (F := lowGraph k S)
      (leftFourierTrial T F) v) := by
  have he : adjoint (𝕜 := ℂ) (E := exteriorGraph k S) (F := lowGraph k S) (leftFourierTrial T F) =
      rightFourierTrial (adjoint (𝕜 := ℂ) (E := exteriorGraph k S) (F := lowGraph k S) T) F := by
    simp [leftFourierTrial, rightFourierTrial, map_sum, adjoint_rankOne]
  rw [he]
  exact rightFourierTrial_supported _ _ _

end ComplexResidual

end PeriodicAcoustic
