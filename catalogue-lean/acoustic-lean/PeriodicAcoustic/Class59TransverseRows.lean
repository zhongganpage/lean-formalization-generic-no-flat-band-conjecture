import PeriodicAcoustic.Class59PairFourierPartitions
import PeriodicAcoustic.Class38ConstantRowShellTail
import PeriodicAcoustic.Class59PhysicalBlockFourier

/-! Physical transverse functions associated with the reflected Fourier
blocks, and Parseval for their pairings. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate

namespace PeriodicAcoustic.Class59

open Class35 Class37 Class38

attribute [local instance] circleHaarMeasureSpace

def transversePhysicalRow {ι : Type*} [Fintype ι] (i : ι × Bool) (u : ReflectedBlocks ι) :
    TransverseL2 :=
  (mFourierBasis (d := Fin 2)).repr.symm (transverseCoordinate i u)

@[simp] theorem transversePhysicalRow_coeff {ι : Type*} [Fintype ι]
    (i : ι × Bool) (u : ReflectedBlocks ι) (m : TransverseMode) :
    mFourierCoeff (transversePhysicalRow i u) m = u m i := by
  rw [← mFourierBasis_repr,transversePhysicalRow,LinearIsometryEquiv.apply_symm_apply,
    transverseCoordinate_apply]

theorem transversePhysicalRow_norm {ι : Type*} [Fintype ι] (i : ι × Bool)
    (u : ReflectedBlocks ι) :
    ‖transversePhysicalRow i u‖ = ‖transverseCoordinate i u‖ :=
  (mFourierBasis (d := Fin 2)).repr.symm.norm_map _

theorem transverseBlock_inner_eq_physicalRows {ι : Type*} [Fintype ι]
    (u v : ReflectedBlocks ι) :
    ⟪u,v⟫_ℂ = ∑ i : ι × Bool, ⟪transversePhysicalRow i u,transversePhysicalRow i v⟫_ℂ := by
  have h := hasSum_sum (s := (Finset.univ : Finset (ι × Bool))) (fun i _ =>
    lp.hasSum_inner (𝕜 := ℂ) (transverseCoordinate i u) (transverseCoordinate i v))
  have hs : HasSum (fun m : TransverseMode => ⟪u m,v m⟫_ℂ)
      (∑ i : ι × Bool, ⟪transverseCoordinate i u,transverseCoordinate i v⟫_ℂ) :=
    h.congr_fun (fun m => by simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct])
  rw [(lp.hasSum_inner (𝕜 := ℂ) u v).unique hs]
  simp only [transversePhysicalRow,LinearIsometryEquiv.inner_map_map]

private theorem transverseCharacter_memLp (q : TransverseMode) (f : TransverseL2) :
    MemLp (fun y => mFourier q y*f y) 2 (volume : Measure Class43.TransverseCell) := by
  apply (Lp.memLp f).mul' (p := ⊤)
  exact memLp_top_of_bound (mFourier q).continuous.aestronglyMeasurable 1
    (.of_forall fun y => ((mFourier q).norm_coe_le_norm y).trans_eq mFourier_norm)

def transverseCharacterProduct (q : TransverseMode) (f : TransverseL2) : TransverseL2 :=
  (transverseCharacter_memLp q f).toLp _

theorem transverseCharacterProduct_ae (q : TransverseMode) (f : TransverseL2) :
    ∀ᵐ y ∂(volume : Measure Class43.TransverseCell),
      transverseCharacterProduct q f y = mFourier q y*f y :=
  (transverseCharacter_memLp q f).coeFn_toLp

theorem transverseCharacterProduct_coeff (q : TransverseMode) (f : TransverseL2) (m : TransverseMode) :
    mFourierCoeff (transverseCharacterProduct q f) m = mFourierCoeff f (m-q) := by
  apply integral_congr_ae
  filter_upwards [transverseCharacterProduct_ae q f] with y hy
  change mFourier (-m) y * transverseCharacterProduct q f y = mFourier (-(m-q)) y * f y
  rw [hy,← mul_assoc,← mFourier_add,show -m+q = -(m-q) by abel]

theorem transversePhysicalRow_actual_coeff (f : CellL2) (i : Fin 4 × Bool) (m : TransverseMode) :
    mFourierCoeff (transverseSectorForcing (reflectedRow i.1 i.2) f) m =
      mFourierCoeff f (Fin.cons (reflectedRow i.1 i.2) m) := by
  have he := transverseSectorForcing_coeff (reflectedRow i.1 i.2) f
    (Fin.cons (reflectedRow i.1 i.2) m) rfl
  simpa only [Fin.cons_succ] using he

theorem transversePhysicalRow_retainedPhysicalFourier (f : CellL2) (i : Fin 4 × Bool) :
    transversePhysicalRow i (retainedPhysicalFourier f) =
      transverseSectorForcing (reflectedRow i.1 i.2) f := by
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  simp only [mFourierBasis_repr,transversePhysicalRow_coeff,retainedPhysicalFourier,
    physicalAxialBlockFourier_apply,transversePhysicalRow_actual_coeff]

end PeriodicAcoustic.Class59
