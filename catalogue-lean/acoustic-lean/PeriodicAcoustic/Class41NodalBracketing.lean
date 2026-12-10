import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite-dimensional bracketing by upper and lower cut-cell spaces.
Only the dimension defects at the nodes enter the comparison. -/

namespace PeriodicAcoustic.Class41

open Module

variable {𝕜 H X Y UNode LNode : Type*} [DivisionRing 𝕜]
  [AddCommGroup H] [Module 𝕜 H]
  [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [AddCommGroup UNode] [Module 𝕜 UNode] [FiniteDimensional 𝕜 UNode]
  [AddCommGroup LNode] [Module 𝕜 LNode] [FiniteDimensional 𝕜 LNode]

/-- A cutoff may be imposed on either side of the spectral window. The
spectral lower subspace is disjoint from the window and both are in the
upper cutoff. The nodal defects pay for restricting the upper subspace
and for imposing gluing conditions on the lower trials. -/
theorem finrank_window_add_trials_le_of_bracketing
    (lower upper window : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 lower] [FiniteDimensional 𝕜 window]
    [FiniteDimensional 𝕜 upper]
    (hLower : lower ≤ upper) (hWindow : window ≤ upper)
    (hDisjoint : Disjoint lower window)
    (upperCut : Submodule 𝕜 upper) (lowerCut : Submodule 𝕜 X)
    (uDefect lDefect : ℕ)
    (hUpper : finrank 𝕜 upper ≤ finrank 𝕜 upperCut+uDefect)
    (hTrials : finrank 𝕜 X ≤ finrank 𝕜 lowerCut+lDefect)
    (upperObserve : upperCut →ₗ[𝕜] Y) (hUpperObserve : Function.Injective upperObserve)
    (lowerObserve : lowerCut →ₗ[𝕜] lower) (hLowerObserve : Function.Injective lowerObserve) :
    finrank 𝕜 window+finrank 𝕜 X ≤ finrank 𝕜 Y+uDefect+lDefect := by
  have hjoin : finrank 𝕜 lower+finrank 𝕜 window ≤ finrank 𝕜 upper := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq lower window, hDisjoint.eq_bot,
      finrank_bot, add_zero]
    exact Submodule.finrank_mono (sup_le hLower hWindow)
  have hU := LinearMap.finrank_le_finrank_of_injective hUpperObserve
  have hL := LinearMap.finrank_le_finrank_of_injective hLowerObserve
  omega

/-- The rank defect of a restriction to the kernel of a node trace is
at most the dimension of its target. -/
theorem finrank_le_traceKer_add_target {Z W : Type*}
    [AddCommGroup Z] [Module 𝕜 Z] [FiniteDimensional 𝕜 Z]
    [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W] (T : Z →ₗ[𝕜] W) :
    finrank 𝕜 Z ≤ finrank 𝕜 T.ker+finrank 𝕜 W := by
  have h := T.finrank_range_add_finrank_ker
  have hRange := Submodule.finrank_le T.range
  omega

/-- The upper and lower traces can be taken directly as linear maps of
the uncut spaces. Only the injectivity of the observations on their
kernels is required. -/
theorem finrank_window_add_trials_le_of_nodal_bracketing
    [FiniteDimensional 𝕜 X]
    (lower upper window : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 lower] [FiniteDimensional 𝕜 window]
    [FiniteDimensional 𝕜 upper]
    (hLower : lower ≤ upper) (hWindow : window ≤ upper)
    (hDisjoint : Disjoint lower window)
    (upperTrace : upper →ₗ[𝕜] UNode) (lowerTrace : X →ₗ[𝕜] LNode)
    (upperObserve : upperTrace.ker →ₗ[𝕜] Y) (hUpperObserve : Function.Injective upperObserve)
    (lowerObserve : lowerTrace.ker →ₗ[𝕜] lower) (hLowerObserve : Function.Injective lowerObserve) :
    finrank 𝕜 window+finrank 𝕜 X ≤ finrank 𝕜 Y+finrank 𝕜 UNode+finrank 𝕜 LNode :=
  finrank_window_add_trials_le_of_bracketing lower upper window hLower hWindow hDisjoint
    upperTrace.ker lowerTrace.ker _ _ (finrank_le_traceKer_add_target upperTrace)
    (finrank_le_traceKer_add_target lowerTrace) upperObserve hUpperObserve lowerObserve hLowerObserve

end PeriodicAcoustic.Class41
