import PeriodicAcoustic.Class53CompactGraphConvergence
import Mathlib.Analysis.Normed.Ring.Units

/-! A strict physical resolvent gap persists for the convergent graph
comparisons. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class53

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace G] [CompleteSpace H]

/-- Norm convergence of physical resolvents rules out a spurious weak
kernel at an energy whose limiting resolvent pencil is invertible. -/
theorem eventually_graph_kernel_zero_of_physical_resolvent_gap
    {ι : Type*} {l : Filter ι} (V : G →L[ℂ] H)
    (A K : ι → G →L[ℂ] G) (hInv : ∀ i, (K i).comp (A i) = 1)
    (R₀ : H →L[ℂ] H)
    (hNorm : Tendsto (fun i => V.comp ((K i).comp V.adjoint)) l (𝓝 R₀))
    (c : ℂ) (hGap : IsUnit (1-c • R₀)) :
    ∀ᶠ i in l, ∀ u : G, A i u = c • V.adjoint (V u) → u = 0 := by
  let R (i : ι) := V.comp ((K i).comp V.adjoint)
  have hP : Tendsto (fun i => 1-c • R i) l (𝓝 (1-c • R₀)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.smul hNorm)
  have hOpen : IsOpen {S : H →L[ℂ] H | IsUnit S} := Units.isOpen
  have hUnits : ∀ᶠ i in l, IsUnit (1-c • R i) :=
    hP.eventually (hOpen.mem_nhds hGap)
  filter_upwards [hUnits] with i hi
  intro u hu
  have hKu : u = c • K i (V.adjoint (V u)) := by
    have he : K i (A i u) = u := congrArg (fun T : G →L[ℂ] G => T u) (hInv i)
    calc
      u = K i (A i u) := he.symm
      _ = _ := by rw [hu,map_smul]
  have hVeq : V u = c • R i (V u) := by
    conv_lhs => rw [hKu,map_smul]
    rfl
  have hZero : (1-c • R i) (V u) = 0 := by
    change V u-c • R i (V u) = 0
    exact sub_eq_zero.mpr hVeq
  have hInjective := (ContinuousLinearMap.isUnit_iff_bijective.mp hi).1
  have hv : V u = 0 := hInjective (hZero.trans (map_zero _).symm)
  rw [hKu,hv,map_zero,map_zero,smul_zero]

end PeriodicAcoustic.Class53
