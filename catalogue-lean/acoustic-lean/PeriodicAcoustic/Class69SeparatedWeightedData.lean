import PeriodicAcoustic.Class69SeparatedRowPairing
import PeriodicAcoustic.PotentialPencil

/-! Literal independently varying coefficients of the fixed-energy
weighted pencil and their exact separated entry pairings. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

structure SeparatedFieldData (ι : Type*) where
  transverseMass : C(TransverseCell,ℝ)
  axialConductivity : C(UnitAddCircle,ℝ)
  axialDensity : C(UnitAddCircle,ℝ)
  transverseTime : ι → C(UnitAddCircle,ℝ)
  transverseTensor : ι → Fin 2 → Fin 2 → C(TransverseCell,ℝ)
  transverseDensity : ι → C(TransverseCell,ℝ)

namespace SeparatedFieldData

variable {ι : Type*} [Fintype ι] (d : SeparatedFieldData ι)

def field : Field := fun x =>
  Fin.cases (Fin.cases (separatedCellProfile d.axialConductivity d.transverseMass x) (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => ∑ k, separatedCellProfile (d.transverseTime k) (d.transverseTensor k i j) x))

def density (x : Cell) : ℝ :=
  separatedCellProfile d.axialDensity d.transverseMass x+
    ∑ k, separatedCellProfile (d.transverseTime k) (d.transverseDensity k) x

theorem field_continuous (i j : Fin 3) : Continuous (fun x => d.field x i j) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact separatedCellProfile_continuous d.axialConductivity.continuous d.transverseMass.continuous
    · exact continuous_const
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact continuous_const
    · exact continuous_finsetSum _ (fun k _ => separatedCellProfile_continuous
        (d.transverseTime k).continuous (d.transverseTensor k i j).continuous)

theorem density_continuous : Continuous d.density :=
  (separatedCellProfile_continuous d.axialDensity.continuous d.transverseMass.continuous).add
    (continuous_finsetSum _ (fun k _ => separatedCellProfile_continuous
      (d.transverseTime k).continuous (d.transverseDensity k).continuous))

def phase (β : TransversePhase) (z : ℂ) : Fin 3 → ℂ := Fin.cases z (fun j => (β j:ℂ))

/-- The physical weak pencil with the varying density, at the actual
energy and independently prescribed axial and transverse phases. -/
def pencil (β : TransversePhase) (z : ℂ) (E : ℝ) : formGraph 0 →L[ℂ] formGraph 0 :=
  complexPencilWithPotential d.field (continuous_boundedField d.field_continuous) 0
    (-(E:ℂ) • potentialOperator d.density (continuous_boundedPotential d.density_continuous)) (phase β z)

/-- The common weighted eigenmode condition in original transverse
coordinates, written in the exact weak form against arbitrary tests. -/
def IsCommonWeakEigenmode (β : TransversePhase) (E : ℝ)
    (ψ : TransverseFormVector β) (eig : ι → ℝ) : Prop :=
  ∀ k w, transverseWeakForm (fun y i j => d.transverseTensor k i j y) ψ w-
    (E:ℂ)*transverseWeightedPair (d.transverseDensity k) ψ.val w.val =
      (eig k:ℂ)*transverseWeightedPair d.transverseMass ψ.val w.val

end SeparatedFieldData

private theorem separatedEntry_sum_eq (A : Field) (hA : BoundedField A) (i j : Fin 3)
    {ι : Type*} [Fintype ι] (a : ι → C(UnitAddCircle,ℝ)) (v : ι → C(TransverseCell,ℝ))
    (hEntry : ∀ x, A x i j = ∑ k, separatedCellProfile (a k) (v k) x) (f : CellL2) :
    fieldEntryCLM A hA i j f =
      ∑ k, axialProfileMultiplier (separatedCellProfile (a k) (v k))
        (separatedCellProfile_continuous (a k).continuous (v k).continuous) f := by
  let α (k : ι) := separatedCellProfile (a k) (v k)
  let hα (k : ι) := separatedCellProfile_continuous (a k).continuous (v k).continuous
  let g (k : ι) := axialProfileMultiplier (α k) (hα k) f
  have hG : ∀ᵐ x ∂(volume : Measure Cell), ∀ k, g k x = (α k x:ℂ)*f x :=
    ae_all_iff.mpr (fun k => fieldEntryCLM_ae (fun x _ _ => α k x)
      (continuous_boundedField (fun _ _ => hα k)) 0 0 f)
  change _ = ∑ k, g k
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j f,Lp.coeFn_finsetSum Finset.univ g,hG] with x hx hsum hg
  rw [hx,hEntry,hsum]
  simp only [Complex.ofReal_sum,Finset.sum_apply,hg,Finset.sum_mul,α]

theorem SeparatedFieldData.horizontal_entry_pair {ι : Type*} [Fintype ι] (d : SeparatedFieldData ι)
    (i j : Fin 2) {r m : ℤ} {f g : CellL2}
    (hf : AxialL2SupportedOn ({r}:Set ℤ) f) (hg : AxialL2SupportedOn ({m}:Set ℤ) g) :
    inner ℂ f (fieldEntryCLM d.field (continuous_boundedField d.field_continuous) i.succ j.succ g) =
      ∑ k, fourierCoeff (fun t => (d.transverseTime k t:ℂ)) (r-m)*
        transverseWeightedPair (d.transverseTensor k i j)
          (transverseSectorForcing r f) (transverseSectorForcing m g) := by
  have hE := separatedEntry_sum_eq d.field (continuous_boundedField d.field_continuous) i.succ j.succ
    d.transverseTime (fun k => d.transverseTensor k i j) (fun _ => rfl) g
  rw [hE,inner_sum]
  exact Finset.sum_congr rfl (fun k _ =>
    separatedMultiplier_pair_eq_rows _ _ (d.transverseTime k).continuous
      (d.transverseTensor k i j).continuous hf hg)

theorem SeparatedFieldData.density_pair {ι : Type*} [Fintype ι] (d : SeparatedFieldData ι)
    {r m : ℤ} {f g : CellL2}
    (hf : AxialL2SupportedOn ({r}:Set ℤ) f) (hg : AxialL2SupportedOn ({m}:Set ℤ) g) :
    inner ℂ f (potentialOperator d.density (continuous_boundedPotential d.density_continuous) g) =
      fourierCoeff (fun t => (d.axialDensity t:ℂ)) (r-m)*
        transverseWeightedPair d.transverseMass (transverseSectorForcing r f) (transverseSectorForcing m g)+
      ∑ k, fourierCoeff (fun t => (d.transverseTime k t:ℂ)) (r-m)*
        transverseWeightedPair (d.transverseDensity k) (transverseSectorForcing r f)
          (transverseSectorForcing m g) := by
  let A : Field := fun x _ _ => d.density x
  let hA := continuous_boundedField (fun _ _ => d.density_continuous)
  have hPot : potentialOperator d.density (continuous_boundedPotential d.density_continuous) g =
      fieldEntryCLM A hA 0 0 g := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae d.density (continuous_boundedPotential d.density_continuous) g,
      fieldEntryCLM_ae A hA 0 0 g] with x hx hy
    exact hx.trans hy.symm
  let a : Option ι → C(UnitAddCircle,ℝ) := fun k => k.elim d.axialDensity d.transverseTime
  let v : Option ι → C(TransverseCell,ℝ) := fun k => k.elim d.transverseMass d.transverseDensity
  have hE (x : Cell) : A x 0 0 = ∑ k : Option ι, separatedCellProfile (a k) (v k) x := by
    rw [Fintype.sum_option]
    rfl
  rw [hPot,separatedEntry_sum_eq A hA 0 0 a v hE g,inner_sum]
  have hp (k : Option ι) := separatedMultiplier_pair_eq_rows (a k) (v k)
    (a k).continuous (v k).continuous hf hg
  simp_rw [hp]
  simp only [Fintype.sum_option,a,v,Option.elim]

theorem transverseWeakForm_eq_sum_weightedPair
    (C₀ : Fin 2 → Fin 2 → C(TransverseCell,ℝ))
    {β : TransversePhase} (v u : TransverseFormVector β) :
    transverseWeakForm (fun y i j => C₀ i j y) v u =
      ∑ i, ∑ j, transverseWeightedPair (C₀ i j) (v.grad i) (u.grad j) := by
  have hi (i j : Fin 2) :
      Integrable fun y : TransverseCell => (C₀ i j y:ℂ)*inner ℂ (v.grad i y) (u.grad j y) :=
    (L2.integrable_inner (v.grad i) (u.grad j)).bdd_mul
      (Complex.continuous_ofReal.comp (C₀ i j).continuous).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Complex.norm_real]
        exact (C₀ i j).norm_coe_le_norm y)
  change (∫ y : TransverseCell, ∑ i : Fin 2, ∑ j : Fin 2,
    (C₀ i j y:ℂ)*inner ℂ (v.grad i y) (u.grad j y)) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [transverseWeightedPair,RCLike.inner_apply']

end PeriodicAcoustic.Class69
