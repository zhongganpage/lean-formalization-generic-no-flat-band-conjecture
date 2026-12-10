import PeriodicAcoustic.Class574QuarterScrewPhysical

/-! The physical quarter screw acts on the entire weak axial fibre. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class574

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

def screwIndexPerm : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def screwDerivativeSign (i : Fin 3) : ℝ := if i = 2 then -1 else 1

/-- Signed permutation covariance for the physical conductivity under the screw. -/
def QuarterScrewInvariant (A : Field) : Prop :=
  ∀ x i j, A (quarterScrewMap x) (screwIndexPerm i) (screwIndexPerm j) =
    screwDerivativeSign i * A x i j * screwDerivativeSign j

private theorem screw_momentum (s : ℝ) (n : Index) (i : Fin 3) :
    (screwDerivativeSign i : ℂ) *
      (momentum (screwAxialPhase s) (quarterRotation n) (screwIndexPerm i) : ℂ) =
    (momentum (screwAxialPhase s) n i : ℂ) := by
  fin_cases i <;>
    simp [screwDerivativeSign,screwIndexPerm,momentum,screwAxialPhase,
      Equiv.swap_apply_of_ne_of_ne]

/-- Apply the screw to the value and the signed, reindexed covariant gradient. -/
def quarterScrewForm (s : ℝ) (u : FormVector (screwAxialPhase s)) :
    FormVector (screwAxialPhase s) where
  val := quarterScrewValue s u.val
  grad i := (screwDerivativeSign i : ℂ) • quarterScrewValue s (u.grad (screwIndexPerm i))
  grad_coeff i n := by
    have hc (a : ℂ) (f : CellL2) :
        mFourierCoeff (a • f) n = a * mFourierCoeff f n := by
      rw [← coefficientCLM_apply,map_smul,coefficientCLM_apply,smul_eq_mul]
    rw [hc,quarterScrewValue_coeff,quarterScrewValue_coeff,u.grad_coeff]
    rw [show (screwDerivativeSign i : ℂ) *
        (Complex.exp (↑(2 * Real.pi * ↑(n 0) + s) * Complex.I * (1/4)) *
          (↑(momentum (screwAxialPhase s) (quarterRotation n) (screwIndexPerm i)) *
            mFourierCoeff u.val (quarterRotation n))) =
        ((screwDerivativeSign i : ℂ) *
          ↑(momentum (screwAxialPhase s) (quarterRotation n) (screwIndexPerm i))) *
            (Complex.exp (↑(2 * Real.pi * ↑(n 0) + s) * Complex.I * (1/4)) *
              mFourierCoeff u.val (quarterRotation n)) by ring]
    rw [screw_momentum]

theorem quarterScrewMap_measurePreserving :
    MeasurePreserving quarterScrewMap (volume : Measure Cell) volume :=
  (measurePreserving_add_right _ _).comp quarterRotation_measurePreserving

private theorem quarterScrewMap_integral (f : Cell → ℂ) :
    (∫ x, f (quarterScrewMap x)) = ∫ x, f x := by
  unfold quarterScrewMap
  rw [quarterRotation_integral (fun x => f (x + coordinateShift 0 (1/4))),
    integral_add_right_eq_self]

theorem quarterScrewValue_norm (s : ℝ) (u : CellL2) :
    ‖quarterScrewValue s u‖ = ‖u‖ := by
  change ‖quarterRotationValue (Class42.axialShift (screwAxialPhase s) (1/4) u)‖ = _
  rw [LinearIsometry.norm_map,Class42.axialShift_norm]

def quarterScrewIsometry (s : ℝ) : CellL2 →ₗᵢ[ℂ] CellL2 :=
  { quarterScrewValue s with norm_map' := quarterScrewValue_norm s }

private theorem quarterRotation_four (n : Index) :
    quarterRotation (quarterRotation (quarterRotation (quarterRotation n))) = n := by
  funext i
  fin_cases i <;> simp

/-- Four applications of the physical screw are exactly a full axial Bloch period. -/
theorem quarterScrewValue_four (s : ℝ) (u : CellL2) :
    quarterScrewValue s (quarterScrewValue s (quarterScrewValue s (quarterScrewValue s u))) =
      Complex.exp ((s : ℂ)*Complex.I) • u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mFourierBasis_repr,
    quarterScrewValue_coeff,quarterRotation_zero,quarterRotation_four]
  simp only [← mul_assoc,← Complex.exp_add]
  congr 1
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  exact ⟨n 0,by push_cast; ring⟩

private def scaleScrewForm {s : ℝ} (z : ℂ) (u : FormVector (screwAxialPhase s)) :
    FormVector (screwAxialPhase s) where
  val := z • u.val
  grad i := z • u.grad i
  grad_coeff i n := by
    simp_rw [← coefficientCLM_apply,map_smul,smul_eq_mul,coefficientCLM_apply]
    rw [u.grad_coeff,mul_left_comm]

theorem quarterScrewForm_surjective (s : ℝ) :
    Function.Surjective (quarterScrewForm s) := by
  intro u
  let z := Complex.exp (-(s : ℂ)*Complex.I)
  let v := quarterScrewForm s (quarterScrewForm s (quarterScrewForm s u))
  refine ⟨scaleScrewForm z v,FormVector.val_injective _ ?_⟩
  change quarterScrewValue s (z • quarterScrewValue s
    (quarterScrewValue s (quarterScrewValue s u.val))) = u.val
  rw [map_smul,quarterScrewValue_four,smul_smul]
  have hz : z * Complex.exp ((s : ℂ)*Complex.I) = 1 := by
    dsimp only [z]
    rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
  rw [hz,one_smul]

private theorem screw_pairing (A : Field) (hA : QuarterScrewInvariant A) (s : ℝ)
    (x : Cell) (v u : Fin 3 → ℂ) :
    let z := Complex.exp ((s : ℂ)*Complex.I*(1/4))
    pairing A x (fun i => (screwDerivativeSign i : ℂ) * (z * v (screwIndexPerm i)))
      (fun j => (screwDerivativeSign j : ℂ) * (z * u (screwIndexPerm j))) =
        pairing A (quarterScrewMap x) v u := by
  dsimp only
  let z := Complex.exp ((s : ℂ)*Complex.I*(1/4))
  have hz : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm]
    norm_num [z,Complex.norm_exp,Complex.div_re,Complex.mul_re,Complex.mul_im]
  unfold pairing
  let F (i j : Fin 3) := (A (quarterScrewMap x) i j : ℂ)*inner ℂ (v i) (u j)
  change (∑ i, ∑ j, (A x i j : ℂ) *
    inner ℂ ((screwDerivativeSign i : ℂ) * (z * v (screwIndexPerm i)))
      ((screwDerivativeSign j : ℂ) * (z * u (screwIndexPerm j)))) =
      ∑ i, ∑ j, F i j
  calc
    _ = ∑ i, ∑ j, F (screwIndexPerm i) (screwIndexPerm j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      rw [hA x i j]
      simp only [RCLike.inner_apply,map_mul,Complex.ofReal_mul,Complex.conj_ofReal]
      linear_combination ((A x i j : ℂ) * (screwDerivativeSign i : ℂ) *
        (screwDerivativeSign j : ℂ) * conj (v (screwIndexPerm i)) * u (screwIndexPerm j)) * hz
    _ = ∑ i, ∑ j, F (screwIndexPerm i) j :=
      Finset.sum_congr rfl (fun i _ => Equiv.sum_comp screwIndexPerm (F (screwIndexPerm i)))
    _ = _ := Equiv.sum_comp screwIndexPerm (fun i => ∑ j, F i j)

theorem quarterScrewForm_grad_ae (s : ℝ) (w : FormVector (screwAxialPhase s)) (i : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell), (quarterScrewForm s w).grad i x =
      (screwDerivativeSign i : ℂ) *
        (Complex.exp ((s : ℂ)*Complex.I*(1/4)) * w.grad (screwIndexPerm i) (quarterScrewMap x)) := by
  filter_upwards [Lp.coeFn_smul (screwDerivativeSign i : ℂ)
    (quarterScrewValue s (w.grad (screwIndexPerm i))),
    quarterScrewValue_ae s (w.grad (screwIndexPerm i))] with x h₁ h₂
  change ((screwDerivativeSign i : ℂ) • quarterScrewValue s (w.grad (screwIndexPerm i))) x = _
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂]

theorem weakForm_quarterScrew {A : Field} (hA : QuarterScrewInvariant A) (s : ℝ)
    (v u : FormVector (screwAxialPhase s)) :
    weakForm A (quarterScrewForm s v) (quarterScrewForm s u) = weakForm A v u := by
  let f : Cell → ℂ := fun x => pairing A x (fun i => v.grad i x) (fun j => u.grad j x)
  calc
    weakForm A (quarterScrewForm s v) (quarterScrewForm s u) = ∫ x, f (quarterScrewMap x) := by
      unfold weakForm
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (quarterScrewForm_grad_ae s v),
        ae_all_iff.mpr (quarterScrewForm_grad_ae s u)] with x hv hu
      have h := screw_pairing A hA s x (fun i => v.grad i (quarterScrewMap x))
        (fun i => u.grad i (quarterScrewMap x))
      exact (congrArg₂ (pairing A x) (funext hv) (funext hu)).trans h
    _ = _ := quarterScrewMap_integral f

theorem quarterScrew_weakEigenvector {A : Field} (hA : QuarterScrewInvariant A) (s E : ℝ)
    (u : FormVector (screwAxialPhase s))
    (hu : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    ∀ v, weakForm A v (quarterScrewForm s u) =
      (E : ℂ) * inner ℂ v.val (quarterScrewForm s u).val := by
  intro v
  obtain ⟨w,rfl⟩ := quarterScrewForm_surjective s v
  rw [weakForm_quarterScrew hA,hu]
  change _ = (E : ℂ) * inner ℂ (quarterScrewIsometry s w.val) (quarterScrewIsometry s u.val)
  rw [LinearIsometry.inner_map_map]

end PeriodicAcoustic.Class574
