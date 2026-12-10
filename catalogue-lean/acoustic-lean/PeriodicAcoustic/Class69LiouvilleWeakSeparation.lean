import PeriodicAcoustic.Class69LiouvilleSeparatedData
import PeriodicAcoustic.Class69SeparatedKineticKernel
import PeriodicAcoustic.Class69TransversePartialWeak
import PeriodicAcoustic.Class69WeightedReferenceConverse

/-! The first weak Liouville equation is exactly the sum of the two
shifted partial pencils. A real eigenvalue of the first partial pencil
gives the claimed second weighted weak eigenvalue. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

theorem transverseWeakForm_diagonalPotential
    (C₀ C₁ : C(TransverseCell,ℝ)) {β : TransversePhase} (v u : TransverseFormVector β) :
    transverseWeakForm (fun y => Matrix.diagonal ![C₀ y,C₁ y]) v u =
      inner ℂ (v.grad 0) (transversePotential C₀ C₀.continuous (u.grad 0))+
      inner ℂ (v.grad 1) (transversePotential C₁ C₁.continuous (u.grad 1)) := by
  change (∫ y, ∑ i : Fin 2, ∑ j : Fin 2,
    ((Matrix.diagonal ![C₀ y,C₁ y] i j:ℝ):ℂ)*inner ℂ (v.grad i y) (u.grad j y)) = _
  simp only [Matrix.diagonal_apply,Fin.sum_univ_two,ite_true,ite_false,Fin.zero_ne_one,
    Ne.symm Fin.zero_ne_one,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_zero,
    zero_mul,zero_add,add_zero]
  rw [inner_transversePotential,inner_transversePotential]
  have h (i : Fin 2) (C : C(TransverseCell,ℝ)) :
      Integrable (fun y => (C y:ℂ)*inner ℂ (v.grad i y) (u.grad i y)) := by
    apply (L2.integrable_inner (v.grad i) (transversePotential C C.continuous (u.grad i))).congr
    filter_upwards [transversePotential_ae C C.continuous (u.grad i)] with y hy
    rw [hy]
    simp only [RCLike.inner_apply']
    ring
  rw [integral_add (h 0 C₀) (h 1 C₁)]
  congr 1 <;> apply integral_congr_ae <;>
    filter_upwards with y <;> simp only [RCLike.inner_apply'] <;> ring

theorem transverseWeakForm_diagonal_conj
    (C₀ C₁ : C(TransverseCell,ℝ)) {β : TransversePhase} (v u : TransverseFormVector β) :
    conj (transverseWeakForm (fun y => Matrix.diagonal ![C₀ y,C₁ y]) v u) =
      transverseWeakForm (fun y => Matrix.diagonal ![C₀ y,C₁ y]) u v := by
  rw [transverseWeakForm_diagonalPotential,transverseWeakForm_diagonalPotential,map_add,
    inner_conj_symm,inner_conj_symm]
  exact congrArg₂ (·+·)
    ((transversePotential_isSymmetric C₀ C₀.continuous) (u.grad 0) (v.grad 0))
    ((transversePotential_isSymmetric C₁ C₁.continuous) (u.grad 1) (v.grad 1))

namespace LiouvilleProfiles

variable (p : LiouvilleProfiles)

def shiftedFirst (E energy : ℝ) : C(UnitAddCircle,ℝ) := (-E) • p.w₁-energy • p.u
def shiftedSecond (E energy : ℝ) : C(UnitAddCircle,ℝ) := (-E) • p.w₂-energy • p.v
def firstPotential (E : ℝ) : C(TransverseCell,ℝ) := (-E) • p.potential₁

private theorem shiftedPotential_sum (E energy : ℝ) :
    transverseCoordinatePotential 0 (p.shiftedFirst E energy)+
      transverseCoordinatePotential 1 (p.shiftedSecond E energy) = p.firstPotential E-energy • p.mass := by
  ext y
  simp only [shiftedFirst,shiftedSecond,firstPotential,mass,potential₁,transverseCoordinatePotential,
    ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
  change (-E)*p.w₁ (y 0)-energy*p.u (y 0)+((-E)*p.w₂ (y 1)-energy*p.v (y 1)) =
    (-E)*(p.w₁ (y 0)+p.w₂ (y 1))-energy*(p.u (y 0)+p.v (y 1))
  ring

private theorem partial_sum_eq (E energy : ℝ) (f : transverseKineticDomain) :
    separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) f+
      separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (p.shiftedSecond E energy)) f =
    freeTransverseKineticApply 0 f.val f.property+
      transversePotential (p.firstPotential E) (p.firstPotential E).continuous f.val-
        (energy:ℂ) • transversePotential p.mass p.mass.continuous f.val := by
  have h := congrArg (fun V : C(TransverseCell,ℝ) => transversePotentialLinear V f.val)
    (p.shiftedPotential_sum E energy)
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply] at h
  rw [separatedTransversePartialPencil_apply,separatedTransversePartialPencil_apply]
  rw [show _+_+(_+_) = transversePartialKinetic 0 f+transversePartialKinetic 1 f+
      (transversePotentialLinear (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) f.val+
        transversePotentialLinear (transverseCoordinatePotential 1 (p.shiftedSecond E energy)) f.val) by
        simp only [transversePotentialLinear_apply]; abel]
  rw [transversePartialKinetic_sum,h]
  simp only [transversePotentialLinear_apply]
  change freeTransverseKineticApply 0 f.val f.property+
    (transversePotential (p.firstPotential E) (p.firstPotential E).continuous f.val-
      (energy:ℂ) • transversePotential p.mass p.mass.continuous f.val) = _
  abel

theorem firstWeakMode_sum_kernel (E energy : ℝ) (u : TransverseFormVector 0)
    (h : IsWeightedTransverseReferenceMode p.mass (p.firstPotential E) u energy) :
    ∃ hK : u.val ∈ transverseKineticDomain,
      separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) ⟨u.val,hK⟩+
        separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (p.shiftedSecond E energy)) ⟨u.val,hK⟩ = 0 := by
  let g := (energy:ℂ) • transversePotential p.mass p.mass.continuous u.val-
    transversePotential (p.firstPotential E) (p.firstPotential E).continuous u.val
  have hCoeff (n : TransverseFrequency) : (freeTransverseKinetic 0 n:ℂ)*mFourierCoeff u.val n =
      mFourierCoeff g n := by
    rw [show g = _ - _ from rfl]
    simp only [← mFourierBasis_repr,map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have hh := h.fourier n
    simp only [← mFourierBasis_repr] at hh
    linear_combination hh
  have hD := freeTransverseKineticDomain_of_coeff_eq 0 u.val g hCoeff
  have hg : freeTransverseKineticApply 0 u.val hD = g :=
    transverseL2_eq_of_fourierCoeff_eq (fun n => (freeTransverseKineticApply_coeff _ _ _ n).trans (hCoeff n))
  refine ⟨hD,?_⟩
  rw [p.partial_sum_eq,hg]
  dsimp only [g]
  abel

theorem firstWeakMode_of_sum_kernel (E energy : ℝ) (u : TransverseFormVector 0)
    (hK : u.val ∈ transverseKineticDomain)
    (h : separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) ⟨u.val,hK⟩+
      separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (p.shiftedSecond E energy)) ⟨u.val,hK⟩ = 0) :
    IsWeightedTransverseReferenceMode p.mass (p.firstPotential E) u energy := by
  rw [p.partial_sum_eq,sub_eq_zero] at h
  intro v
  rw [transverseWeakForm_one_kinetic _ _ _ hK,← inner_add_right,h,inner_smul_right,
    inner_transversePotential_weightedPair]

end LiouvilleProfiles

end PeriodicAcoustic.Class69

