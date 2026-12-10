import PeriodicAcoustic.TransverseShear
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology

/-! The coordinate winding condition is the closing of real lifts on
the lattice generators. It is sufficient for a periodic global lift. -/

noncomputable section

open Set Topology UnitAddTorus
open scoped unitInterval BigOperators

namespace PeriodicAcoustic.Class97

/-- Zero winding means that the real lift of the loop on each coordinate
generator of the oriented unit torus has the same two endpoints. -/
def CoordinateZeroWinding (f : Cell → UnitAddCircle) : Prop :=
  ∀ j : Fin 3, ∃ ℓ : C(I, ℝ), ℓ 1 = ℓ 0 ∧
    ∀ t : I, (ℓ t : UnitAddCircle) = f (torusProjection ((t : ℝ) • coordinateUnit j))

private theorem torusProjection_add_generator (x : Phase) (j : Fin 3) :
    torusProjection (x + coordinateUnit j) = torusProjection x := by
  ext i
  change ((x i + coordinateUnit j i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  suffices (↑(coordinateUnit j i) : UnitAddCircle) = 0 by rw [this,add_zero]
  by_cases hi : i = j
  · subst i
    simpa only [coordinateUnit,Pi.single_eq_same] using AddCircle.coe_period (1 : ℝ)
  · simp [coordinateUnit,Pi.single_eq_of_ne hi]

/-- Coordinate zero winding lifts a continuous torus map through the
actual real-line covering. -/
theorem exists_continuous_periodic_coverLift (f : Cell → UnitAddCircle) (hf : Continuous f)
    (hW : CoordinateZeroWinding f) :
    ∃ g : Cell → ℝ, Continuous g ∧ ∀ x, (g x : UnitAddCircle) = f x := by
  let c : ℝ → UnitAddCircle := fun z => z
  have cov : IsCoveringMap c := AddCircle.isCoveringMap_coe (1 : ℝ)
  let p : C(Phase, UnitAddCircle) := ⟨f ∘ torusProjection, hf.comp torusProjection_quotient.continuous⟩
  have hsurj : Function.Surjective c := QuotientAddGroup.mk_surjective
  obtain ⟨a,ha⟩ := hsurj (p 0)
  obtain ⟨F,⟨_,hF⟩,_⟩ := cov.existsUnique_continuousMap_lifts p 0 a ha
  have hF' (x : Phase) : c (F x) = f (torusProjection x) := congrFun hF x
  have hGen (j : Fin 3) : Function.Periodic F (coordinateUnit j) := by
    obtain ⟨ℓ,hℓ,hℓ'⟩ := hW j
    let L : I → ℝ := fun t => F ((t : ℝ) • coordinateUnit j)
    have hL : Continuous L := F.continuous.comp (continuous_subtype_val.smul continuous_const)
    let d := L 0 - ℓ 0
    have hd : c d = 0 := by
      change (↑(L 0 - ℓ 0) : UnitAddCircle) = 0
      rw [AddCircle.coe_sub,show (↑(L 0) : UnitAddCircle) = ↑(ℓ 0) from (hF' _).trans (hℓ' 0).symm,sub_self]
    have herr : c ∘ L = c ∘ (fun t => ℓ t + d) := by
      funext t
      change c (L t) = (↑(ℓ t + d) : UnitAddCircle)
      rw [AddCircle.coe_add,show (↑d : UnitAddCircle) = 0 from hd,add_zero]
      exact (hF' _).trans (hℓ' t).symm
    have hEq := cov.eq_of_comp_eq hL (ℓ.continuous.add continuous_const) herr (0 : I)
      (by dsimp [d]; ring)
    have hF0 : F (coordinateUnit j) = F 0 := by
      have h1 := congrFun hEq (1 : I)
      have h0 := congrFun hEq (0 : I)
      have hL10 : L 1 = L 0 := h1.trans (by
        change ℓ 1 + d = L 0
        rw [hℓ]
        exact h0.symm)
      change F ((1 : ℝ) • coordinateUnit j) = F ((0 : ℝ) • coordinateUnit j) at hL10
      simpa only [one_smul,zero_smul] using hL10
    have hComp : c ∘ (fun x : Phase => F (x+coordinateUnit j)) = c ∘ F := by
      funext x
      change c (F (x+coordinateUnit j)) = c (F x)
      rw [hF',torusProjection_add_generator,hF']
    exact congrFun (cov.eq_of_comp_eq (F.continuous.comp (continuous_id.add continuous_const))
      F.continuous hComp 0 (by rw [zero_add,hF0]))
  have hPeriod (n : Index) : Function.Periodic F (fun j => (n j : ℝ)) := by
    have hRepr : (fun j => (n j : ℝ)) = ∑ j, n j • coordinateUnit j := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [coordinateUnit]
      · intro i _ hij
        simp [coordinateUnit,Pi.single_eq_of_ne (Ne.symm hij)]
      · exact fun h => (h (Finset.mem_univ j)).elim
    rw [hRepr,Fin.sum_univ_three]
    exact (((hGen 0).zsmul (n 0)).add_period ((hGen 1).zsmul (n 1))).add_period
      ((hGen 2).zsmul (n 2))
  have hFiber (x y : Phase) (he : torusProjection x = torusProjection y) : F x = F y := by
    have h (j : Fin 3) : ∃ n : ℤ, (n : ℝ) = x j-y j := by
      have he' := congrFun he j
      change (↑(x j) : UnitAddCircle) = ↑(y j) at he'
      have hz : ((x j-y j : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,he',sub_self]
      obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
      exact ⟨n,by simpa using hn⟩
    choose n hn using h
    have heq : x = y + (fun j => (n j : ℝ)) := by
      ext j
      change x j = y j + (n j : ℝ)
      rw [hn]
      ring
    rw [heq,hPeriod]
  let pick (x : Cell) : Phase := (torusProjection_quotient.surjective x).choose
  have hp (x : Cell) : torusProjection (pick x) = x :=
    (torusProjection_quotient.surjective x).choose_spec
  let g := fun x => F (pick x)
  have hg : g ∘ torusProjection = F := by
    funext x
    exact hFiber _ _ (hp _)
  refine ⟨g,torusProjection_quotient.continuous_iff.mpr (hg ▸ F.continuous),?_⟩
  intro x
  exact (hF' (pick x)).trans (congrArg f (hp x))

end PeriodicAcoustic.Class97
