import PeriodicAcoustic.Class43FibreSpectralTail

/-! A bounded symmetric operator preserving each weak eigenspace
commutes with the corresponding finite physical spectral shell. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

section

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
  (hell : RealElliptic A a) (hs : ∀ x i j, A x i j = A x j i)
  (k : Phase) (lo hi : ℝ) (T : CellL2 →L[ℂ] CellL2)

local notation "W" => realFibreSpectralShell A hA a ha hell hs k lo hi

/-- Preservation of each physical eigenspace preserves the entire shell. -/
theorem realFibreSpectralShell_operator_mem
    (hT : ∀ E, MapsTo T (fibreEigenTest A hA a ha hell E k).ker
      (fibreEigenTest A hA a ha hell E k).ker)
    {x : CellL2} (hx : x ∈ W) : T x ∈ W := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨fun i => ⟨T (u i),hT i.1 (u i).property⟩,?_⟩
  change (∑ i, T (u i : CellL2)) = T (∑ i, (u i : CellL2))
  rw [map_sum]

/-- Symmetry also gives preservation of the physical shell complement. -/
theorem realFibreSpectralShell_operator_mem_orthogonal
    (hT : ∀ E, MapsTo T (fibreEigenTest A hA a ha hell E k).ker
      (fibreEigenTest A hA a ha hell E k).ker)
    (hTsym : T.toLinearMap.IsSymmetric)
    {x : CellL2} (hx : x ∈ Wᗮ) : T x ∈ Wᗮ := by
  refine ((W).mem_orthogonal _).mpr fun y hy => ?_
  rw [← show inner ℂ (T y) x = inner ℂ y (T x) from hTsym y x]
  exact ((W).mem_orthogonal _).mp hx _ (realFibreSpectralShell_operator_mem A hA a ha hell hs k lo hi T hT hy)

/-- An eigenspace-preserving symmetric operator commutes with the actual
orthogonal shell projection. -/
theorem realFibreSpectralShellProjection_commute
    (hT : ∀ E, MapsTo T (fibreEigenTest A hA a ha hell E k).ker
      (fibreEigenTest A hA a ha hell E k).ker)
    (hTsym : T.toLinearMap.IsSymmetric)
    (x : CellL2) : (W).starProjection (T x) = T ((W).starProjection x) := by
  have hxW := realFibreSpectralShell_operator_mem A hA a ha hell hs k lo hi T hT
    ((W).starProjection_apply_mem x)
  have hxO := realFibreSpectralShell_operator_mem_orthogonal A hA a ha hell hs k lo hi T hT hTsym
    ((W).sub_starProjection_mem_orthogonal x)
  apply Submodule.eq_starProjection_of_mem_orthogonal hxW
  rwa [← map_sub]

end

end PeriodicAcoustic.Class43

