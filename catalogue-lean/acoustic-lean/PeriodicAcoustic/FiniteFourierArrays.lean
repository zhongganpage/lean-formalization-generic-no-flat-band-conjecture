import PeriodicAcoustic.FiniteCoefficientArrays
import PeriodicAcoustic.GenericMeanPath

/-! A concrete real Fourier parameter space. Each real parameter weights
a prescribed complex symmetric Fourier array. This includes independent
sine and cosine coefficients by choosing the corresponding coordinate arrays. -/

noncomputable section
open MeasureTheory UnitAddTorus Set
open scoped BigOperators
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

structure FourierArrayFamily (ι : Type*) where
  support : Finset Index
  excludesZero : 0 ∉ support
  background : Fin 3 → Fin 3 → ℝ
  backgroundSymmetric : ∀ i j, background i j=background j i
  amplitude : ι → Index → Fin 3 → Fin 3 → ℂ
  amplitudeSymmetric : ∀ l g, g ∈ support → ∀ i j, amplitude l g i j=amplitude l g j i

namespace FourierArrayFamily
variable {ι : Type*} [Fintype ι]

/-- The individual Fourier directions have zero constant part. -/
def basisTensor (F : FourierArrayFamily ι) (l : ι) : TrigTensor where
  frequencies := F.support
  background := 0
  background_symm _ _ := rfl
  amplitude := F.amplitude l
  amplitude_symm := F.amplitudeSymmetric l

def tensor (F : FourierArrayFamily ι) (v : ι → ℝ) : TrigTensor where
  frequencies := F.support
  background := F.background
  background_symm := F.backgroundSymmetric
  amplitude g i j := ∑ l, (v l:ℂ) * F.amplitude l g i j
  amplitude_symm g hg i j := Finset.sum_congr rfl fun l _ => by rw [F.amplitudeSymmetric l g hg i j]

/-- The finite complex amplitude model and the real affine field agree exactly. -/
theorem tensor_field (F : FourierArrayFamily ι) (v : ι → ℝ) :
    (F.tensor v).field = coefficientField (fun _=>F.background) (fun l => (F.basisTensor l).field) v := by
  funext x i j
  simp only [tensor,basisTensor,TrigTensor.field,coefficientField,coefficientDirection,Pi.zero_apply,zero_add,
    Finset.sum_mul,mul_assoc,Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro g _; ring

/-- Excluding the zero frequency fixes the *actual* spatial mean,
independently of every real coefficient. -/
theorem tensor_meanMatrix (F : FourierArrayFamily ι) (v : ι → ℝ) (i j : Fin 3) :
    (F.tensor v).meanMatrix i j = F.background i j := by
  apply Complex.ofReal_injective
  rw [← TrigTensor.coefficient_zero_eq_meanMatrix]
  classical
  simp only [TrigTensor.coefficient,ite_true,tensor]
  have hz (g : Index) (hg : g ∈ F.support) : g ≠ 0 := fun he => F.excludesZero (he ▸ hg)
  rw [Finset.sum_eq_zero (fun g hg => by simp [hz g hg])]
  simp

theorem admissible_isOpen (F : FourierArrayFamily ι) :
    IsOpen {v : ι → ℝ | ∃ a>0, RealElliptic (F.tensor v).field a} := by
  simp_rw [F.tensor_field]
  exact admissibleCoefficientSet_isOpen _ _ (fun l i j => (F.basisTensor l).field_continuous i j)

end FourierArrayFamily
end PeriodicAcoustic
