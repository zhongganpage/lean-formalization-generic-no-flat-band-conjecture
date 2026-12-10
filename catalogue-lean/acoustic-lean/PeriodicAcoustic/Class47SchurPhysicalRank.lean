import PeriodicAcoustic.Class43CrossingRank
import PeriodicAcoustic.Class47RankOnePivot

/-! An exact Schur kernel identification turns persistent physical
nullity into the rank hypothesis of the higher-order crossing test. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

open Class43

private theorem rank_le_one_of_kernel_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix (Option ι) (Option ι) ℂ)
    (hker : Fintype.card ι ≤ Module.finrank ℂ S.mulVecLin.ker) :
    S.rank ≤ 1 := by
  have hre := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  change S.rank + Module.finrank ℂ S.mulVecLin.ker = Module.finrank ℂ (Option ι → ℂ) at hre
  have hd : Module.finrank ℂ (Option ι → ℂ) = Fintype.card ι+1 := by simp
  omega

/-- On the neighbourhood where the exact Schur kernel is identified
with the physical kernel, the minimum physical multiplicity controls
the rank throughout that same neighbourhood. -/
theorem eventually_rankOne_of_schurKernelEquiv
    {P ι : Type*} [Fintype ι] [DecidableEq ι] (l : Filter P)
    (A : Field) (hA : BoundedField A) (E : ℝ)
    (k : P → Phase) (S : P → Matrix (Option ι) (Option ι) ℂ)
    (hEquiv : ∀ᶠ x in l, Nonempty ((formPencil A hA E (k x)).ker ≃ₗ[ℂ] (S x).mulVecLin.ker))
    (hMin : Fintype.card ι ≤ minimumFibreMultiplicity A hA E) :
    ∀ᶠ x in l, (S x).rank ≤ 1 := by
  refine hEquiv.mono fun x ⟨eqv⟩ => rank_le_one_of_kernel_card (S x) ?_
  rw [← eqv.finrank_eq]
  exact hMin.trans (Nat.sInf_le ⟨k x,rfl⟩)

/-- With one mean-zero direction in the reduced kernel, full flatness
alone provides the minimum multiplicity needed for the rank-one test. -/
theorem eventually_rankOne_of_flat_of_schurKernelEquiv
    {P ι : Type*} [Fintype ι] [DecidableEq ι] (l : Filter P) (hi : Fintype.card ι = 1)
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (hFlat : Flat A E)
    (k : P → Phase) (S : P → Matrix (Option ι) (Option ι) ℂ)
    (hEquiv : ∀ᶠ x in l, Nonempty ((formPencil A hA E (k x)).ker ≃ₗ[ℂ] (S x).mulVecLin.ker)) :
    ∀ᶠ x in l, (S x).rank ≤ 1 := by
  apply eventually_rankOne_of_schurKernelEquiv l A hA E k S hEquiv
  rw [hi]
  exact minimumFibreMultiplicity_pos_of_flat A hA a ha hell E hFlat

end PeriodicAcoustic.Class47
