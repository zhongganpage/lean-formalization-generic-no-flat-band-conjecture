import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite moment corrections preserve density of the trial directions
in the kernel of the prescribed moments. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class191

theorem mem_closure_moment_kernel {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (D : Submodule ℝ X) (hD : Dense (D : Set X)) (moments : X →L[ℝ] Y) {x : X}
    (hx : moments x = 0) : x ∈ closure {y | y ∈ D ∧ moments y = 0} := by
  let M := moments.toLinearMap
  let W := D.map M
  have hW : IsClosed (W : Set Y) := W.closed_of_finiteDimensional
  have hRange : ∀ y, M y ∈ W := by
    intro y
    have h := moments.continuous.range_subset_closure_image_dense hD
      (show moments y ∈ range moments from mem_range_self y)
    change moments y ∈ closure (W : Set Y) at h
    rwa [hW.closure_eq] at h
  let L := M.codRestrict W hRange
  let f := (M.comp D.subtype).codRestrict W (fun y => ⟨y,y.2,rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z,hz,hy⟩ := y.2
    exact ⟨⟨z,hz⟩,Subtype.ext hy⟩
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let G (z : X) : X := z - (g (L z) : X)
  have hL : Continuous L := moments.continuous.subtype_mk hRange
  have hG : Continuous G :=
    continuous_id.sub (continuous_subtype_val.comp (g.continuous_of_finiteDimensional.comp hL))
  have hCorrect (z : X) : moments (G z) = 0 := by
    have hh := congrArg (fun y : W => (y : Y)) (LinearMap.congr_fun hg (L z))
    change moments (g (L z) : X) = moments z at hh
    simp only [G,map_sub,hh,sub_self]
  have hFix : G x = x := by
    have hLx : L x = 0 := Subtype.ext hx
    simp [G,hLx]
  have hSub : G '' (D : Set X) ⊆ {y | y ∈ D ∧ moments y = 0} := by
    rintro y ⟨z,hz,rfl⟩
    exact ⟨D.sub_mem hz (g (L z)).2,hCorrect z⟩
  exact closure_mono hSub (image_closure_subset_closure_image hG ⟨x,hD x,hFix⟩)

end PeriodicAcoustic.Class191
