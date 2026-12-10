import PeriodicAcoustic.Class44ChannelProjection
import PeriodicAcoustic.Class44LowEnergyRankBridge

/-! Physical weak graph invariance and energy splitting for an actual
finite shell in a fixed Fourier channel. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The true real fibre operator maps its finite closed spectral shell
into the same shell. The weak lift also belongs to its operator graph. -/
theorem realFibreSpectralShell_exists_graph_image_mem
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ)
    {x : CellL2} (hx : x ∈ realFibreSpectralShell A hA a ha hell hs k lo hi) :
    ∃ y ∈ realFibreSpectralShell A hA a ha hell hs k lo hi,
      (x,y) ∈ (realFibreOperator A hA a ha hell k).graph := by
  obtain ⟨c,rfl⟩ := hx
  let I := {E // E ∈ realFibreShellEnergies A hA a ha hell hs k lo hi}
  let d (i : I) : (fibreEigenTest A hA a ha hell i.1 k).ker := (i.1 : ℂ) • c i
  let y : CellL2 := ∑ i : I, (d i : CellL2)
  refine ⟨y, ⟨d,rfl⟩, ?_⟩
  let g (i : I) : CellL2 × CellL2 := ((c i : CellL2), (d i : CellL2))
  have hg (i : I) : g i ∈ (realFibreOperator A hA a ha hell k).graph :=
    (fibreEigenTest_eq_zero_iff_graph A hA a ha hell i.1 k (c i : CellL2)).mp (c i).property
  have hsum : (∑ i : I, g i) ∈ (realFibreOperator A hA a ha hell k).graph :=
    (realFibreOperator A hA a ha hell k).graph.sum_mem (fun i _ => hg i)
  have he : (∑ i : I, g i) = ((∑ i : I, (c i : CellL2)), y) := by
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, g, y]
  rw [he] at hsum
  exact hsum

/-- The graph image of a vector with both shell and channel constraints
has the same two constraints. -/
theorem physicalChannelShell_exists_graph_image_mem
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ)
    {x : CellL2} (hx : x ∈ physicalChannelShell A hA a ha hell hs k lo hi m) :
    ∃ y ∈ physicalChannelShell A hA a ha hell hs k lo hi m,
      (x,y) ∈ (realFibreOperator A hA a ha hell k).graph := by
  obtain ⟨hxShell,hxChan⟩ := (mem_physicalChannelShell_iff A hA a ha hell hs k lo hi m x).mp hx
  obtain ⟨y,hy,hxy⟩ := realFibreSpectralShell_exists_graph_image_mem A hA a ha hell hs k lo hi hxShell
  have hCx : firstChannelL2Projection m x = x := (firstChannelL2Projection_eq_self_iff m x).mpr hxChan
  have hCy := firstChannelL2Projection_mem_graph A hA hinv a ha hell k m hxy
  rw [hCx] at hCy
  obtain ⟨u,hu₁,hu₂⟩ := (LinearPMap.mem_graph_iff _).mp hxy
  obtain ⟨v,hv₁,hv₂⟩ := (LinearPMap.mem_graph_iff _).mp hCy
  have huv : u = v := Subtype.ext (hu₁.trans hv₁.symm)
  have hFix : firstChannelL2Projection m y = y := hv₂.symm.trans (huv ▸ hu₂)
  exact ⟨y, (mem_physicalChannelShell_iff A hA a ha hell hs k lo hi m y).mpr
    ⟨hy,(firstChannelL2Projection_eq_self_iff m y).mp hFix⟩, hxy⟩

/-- Subtracting the orthogonal physical shell projection removes both
the mass and the weak-energy cross terms on the form graph. -/
theorem physicalChannelShell_projection_form_split
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ)
    (u v : formGraph k)
    (hv : formGraphValue k v =
      (physicalChannelShell A hA a ha hell hs k lo hi m).starProjection (formGraphValue k u)) :
    let r := u-v
    (weakForm A (formGraphEquiv k u) (formGraphEquiv k u)).re =
      (weakForm A (formGraphEquiv k r) (formGraphEquiv k r)).re+
      (weakForm A (formGraphEquiv k v) (formGraphEquiv k v)).re ∧
    ‖formGraphValue k u‖^2 = ‖formGraphValue k r‖^2+‖formGraphValue k v‖^2 := by
  let S := physicalChannelShell A hA a ha hell hs k lo hi m
  let r := u-v
  have hV : formGraphValue k v ∈ S := hv.symm ▸ S.starProjection_apply_mem (formGraphValue k u)
  have hR : formGraphValue k r ∈ Sᗮ := by
    rw [show r = u-v from rfl, map_sub, hv]
    exact S.sub_starProjection_mem_orthogonal _
  obtain ⟨y,hy,hgy⟩ := physicalChannelShell_exists_graph_image_mem A hA a ha hell hinv hs k lo hi m hV
  obtain ⟨V,hVval,hWeak⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hgy
  have hVeq : V = formGraphEquiv k v := FormVector.val_injective k hVval
  subst V
  have hOrth (x : CellL2) (hx : x ∈ S) : inner ℂ x (formGraphValue k r) = 0 :=
    (S.mem_orthogonal _).mp hR x hx
  have hOrth' (x : CellL2) (hx : x ∈ S) : inner ℂ (formGraphValue k r) x = 0 := by
    rw [← inner_conj_symm, hOrth x hx, map_zero]
  have hRV : weakForm A (formGraphEquiv k r) (formGraphEquiv k v) = 0 :=
    (hWeak _).trans (hOrth' y hy)
  have hVR : weakForm A (formGraphEquiv k v) (formGraphEquiv k r) = 0 := by
    rw [← Inertia.weakForm_conjugate hs, hRV, map_zero]
  have hur : r+v = u := sub_add_cancel u v
  let T : formGraph k →L[ℂ] formGraph k :=
    ∑ i, ∑ j, (formGraphGrad k i).adjoint.comp
      ((fieldEntryCLM A hA i j).comp (formGraphGrad k j))
  have hT (x z : formGraph k) : inner ℂ x (T z) = weakForm A (formGraphEquiv k x) (formGraphEquiv k z) := by
    simp only [T, weakForm_eq_fieldEntryCLM A hA, sum_apply, inner_sum,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rfl
  change (weakForm A (formGraphEquiv k u) (formGraphEquiv k u)).re =
    (weakForm A (formGraphEquiv k r) (formGraphEquiv k r)).re+
    (weakForm A (formGraphEquiv k v) (formGraphEquiv k v)).re ∧
    ‖formGraphValue k u‖^2 = ‖formGraphValue k r‖^2+‖formGraphValue k v‖^2
  constructor
  · rw [← hT, ← hT, ← hT, ← hur, map_add, inner_add_left,
      inner_add_right, inner_add_right, hT r v, hT v r, hRV, hVR, add_zero, zero_add,
      Complex.add_re]
  · have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (formGraphValue k r) (formGraphValue k v) (hOrth' _ hV)
    rw [← map_add, hur] at he
    simpa only [pow_two] using he

end PeriodicAcoustic.Class44
