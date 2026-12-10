import PeriodicAcoustic.Class120LiteralCoordinateCode
import PeriodicAcoustic.EffectiveCoefficientSpectralBoxes

/-! Class 120 in the independent real sine and cosine coordinates,
including every independent entry of the constant coefficient. -/

open MeasureTheory Set

namespace PeriodicAcoustic.Class120

open EffectiveCoefficients

variable {n : ℕ}

/-- The actual tensor, with its coefficient labels enumerated by `Fin n`. -/
noncomputable def enumeratedTensor (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) (v : Fin n → ℝ) : TrigTensor :=
  tensor S hzero (v ∘ order.symm)

/-- Positivity for all physical points and nonzero real vectors. -/
def enumeratedAdmissible (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) : Set (Fin n → ℝ) :=
  {v | positiveField (enumeratedTensor S hzero order v).field}

theorem enumeratedAdmissible_isOpen (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) : IsOpen (enumeratedAdmissible S hzero order) := by
  change IsOpen ((fun v : Fin n → ℝ => v ∘ order.symm) ⁻¹' admissible S hzero)
  exact (admissible_isOpen S hzero).preimage
    (continuous_pi fun j => continuous_apply (order.symm j))

/-- The finite checker enumerates the good sets on all bounded energy
windows of the joint mean and oscillatory coefficient coordinates. -/
theorem literal_hasEffectiveGoodWindows (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) :
    HasEffectiveGoodWindows (fun v => (enumeratedTensor S hzero order v).field)
      (enumeratedAdmissible S hzero order) := by
  refine hasEffectiveGoodWindows_of_coefficientBoxName (literalCoordinateBoxName S order)
    (fun v => (enumeratedTensor S hzero order v).field) (enumeratedAdmissible S hzero order)
    (fun v => (enumeratedTensor S hzero order v).field_continuous)
    (fun v => (enumeratedTensor S hzero order v).field_symmetric) ?_ ?_ ?_
  · intro l u q v hv
    exact tensorAt_box_error S hzero (l ∘ order.symm) (u ∘ order.symm) (q ∘ order.symm)
      (fun j => hv (order.symm j))
  · intro v hv η hη
    obtain ⟨l,u,q,hcoords,_,_,herror⟩ := exists_small_box S (admissible_isOpen S hzero)
      (show v ∘ order.symm ∈ admissible S hzero from hv) hη
    refine ⟨l ∘ order,u ∘ order,q ∘ order,?_,?_⟩
    · intro i
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hcoords (order i)
    · have hL : (l ∘ order) ∘ order.symm = l :=
        funext fun j => congrArg l (order.apply_symm_apply j)
      have hU : (u ∘ order) ∘ order.symm = u :=
        funext fun j => congrArg u (order.apply_symm_apply j)
      have hQ : (q ∘ order) ∘ order.symm = q :=
        funext fun j => congrArg q (order.apply_symm_apply j)
      change (boxError S ((l ∘ order) ∘ order.symm) ((u ∘ order) ∘ order.symm)
        ((q ∘ order) ∘ order.symm) : ℝ) < η
      rwa [hL,hU,hQ]
  · intro v hv
    exact (positiveField_iff_uniform (enumeratedTensor S hzero order v).field_continuous).mp hv

/-- Every admissible flat vector is in an effectively closed Lebesgue-null
set in the full coefficient space. -/
theorem literal_exists_effectivelyClosed_null_of_flat (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) {v : Fin n → ℝ}
    (hv : v ∈ enumeratedAdmissible S hzero order) {E : ℝ}
    (hf : Flat (enumeratedTensor S hzero order v).field E) :
    ∃ C, EffectivelyClosed C ∧ volume C = 0 ∧ v ∈ C := by
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform (enumeratedTensor S hzero order v).field_continuous).mp hv
  exact EffectiveCoefficients.exists_effectivelyClosed_null_of_flat
    (fun w => (enumeratedTensor S hzero order w).field) (enumeratedAdmissible S hzero order)
    (enumeratedAdmissible_isOpen S hzero order) (volume_bad_on_enumerated_coordinates S hzero order)
    (literal_hasEffectiveGoodWindows S hzero order) hv
    (present_nonneg ha.le (enumeratedTensor S hzero order v).boundedField hell (hf 0)) hf

/-- Kurtz randomness of the full independent real Fourier coefficient
vector gives no flat energy on the elliptic locus. -/
theorem literal_noFlatOn_of_kurtzRandom (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) {v : Fin n → ℝ}
    (hv : v ∈ enumeratedAdmissible S hzero order) (hrandom : KurtzRandom v) :
    NoFlatOn (enumeratedTensor S hzero order v).field univ := by
  refine (noFlatOn_iff_not_flat _ _).mpr fun E _ hf => ?_
  obtain ⟨C,hC,hnull,hmem⟩ := literal_exists_effectivelyClosed_null_of_flat S hzero order hv hf
  exact hrandom C hC hnull hmem

end PeriodicAcoustic.Class120
