import PeriodicAcoustic.Class38LayeredFirstChannelShell
import PeriodicAcoustic.Class44RowMultiplier
import PeriodicAcoustic.ScalarLimits

/-! Exact Fourier blocks of a transverse multiplier on the padded axial row. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class35 Class38

attribute [local instance] circleHaarMeasureSpace
local instance rowBlockCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Pull the transverse multiplier on the two physical circles back to the cell. -/
def rowTransverseSymbol (e : C(UnitAddCircle × UnitAddCircle, ℂ)) : C(Cell, ℂ) :=
  ⟨fun x => e (x 1, x 2), e.continuous.comp ((continuous_apply 1).prodMk (continuous_apply 2))⟩

/-- The first-coordinate Fourier coefficient, with the final coordinate held fixed. -/
def rowFourierCoefficient (e : C(UnitAddCircle × UnitAddCircle, ℂ)) (h : ℤ) :
    C(UnitAddCircle, ℂ) := by
  let g (z : UnitAddCircle) : C(UnitAddCircle, ℂ) :=
    ⟨fun X => e (X, z), e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  exact ⟨fun z => fourierCoeff (g z) h, continuous_firstRowCoefficient g
    (fun _ => e.continuous.comp (continuous_const.prodMk continuous_id)) ‖e‖
    (fun _ _ => e.norm_coe_le_norm _) h⟩

theorem rowFourierCoefficient_apply (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (h : ℤ) (z : UnitAddCircle) :
    rowFourierCoefficient e h z = fourierCoeff (fun X => e (X,z)) h := rfl

/-- The symbol multiplying only in the last coordinate. -/
def rowLastSymbol (v : C(UnitAddCircle, ℂ)) : C(Cell, ℂ) :=
  ⟨fun x => v (x 2), v.continuous.comp (continuous_apply 2)⟩

private def rowShiftSymbol (v : C(UnitAddCircle, ℂ)) (h : ℤ) :
    C(UnitAddCircle × UnitAddCircle, ℂ) :=
  ⟨fun x => fourier h x.1 * v x.2,
    ((fourier h).continuous.comp continuous_fst).mul (v.continuous.comp continuous_snd)⟩

private theorem rowFourierCoefficient_shift (v : C(UnitAddCircle, ℂ)) (h : ℤ) :
    rowFourierCoefficient (rowShiftSymbol v h) h = v := by
  ext z
  rw [rowFourierCoefficient_apply]
  have he (X : UnitAddCircle) : fourier (-h) X • rowShiftSymbol v h (X,z) = v z := by
    change fourier (-h) X * (fourier h X * v z) = v z
    rw [← mul_assoc, ← fourier_add, neg_add_cancel, fourier_zero, one_mul]
  simp_rw [fourierCoeff, he]
  simp

private theorem integral_rowTransverse (F : UnitAddCircle × UnitAddCircle → ℂ)
    (hF : Continuous F) :
    (∫ x : Cell, F (x 1,x 2)) =
      ∫ z : UnitAddCircle, (∫ X : UnitAddCircle, F (X,z) ∂AddCircle.haarAddCircle)
        ∂AddCircle.haarAddCircle := by
  have hp : MeasurePreserving (fun x : Cell => (x 1,x 2)) volume
      ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) :=
    (measurePreserving_finTwoArrow (AddCircle.haarAddCircle : Measure UnitAddCircle)).comp
      transversePoint_measurePreserving
  have hm : AEStronglyMeasurable F (Measure.map (fun x : Cell => (x 1,x 2)) volume) := by
    rw [hp.map_eq]
    exact hF.aestronglyMeasurable
  have hmap := integral_map hp.aemeasurable hm
  rw [hp.map_eq] at hmap
  exact hmap.symm.trans (integral_prod_symm _ (hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F)))

private theorem rowTransverseSymbol_coeff (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (n : Index) (h : ℤ) (h0 : n 0 = 0) (h1 : n 1 = h) :
    mFourierCoeff (rowTransverseSymbol e) n = fourierCoeff (rowFourierCoefficient e h) (n 2) := by
  let F (x : UnitAddCircle × UnitAddCircle) := fourier (-(n 2)) x.2 * (fourier (-h) x.1 * e x)
  have hFc : Continuous F := ((fourier (-(n 2))).continuous.comp continuous_snd).mul
    (((fourier (-h)).continuous.comp continuous_fst).mul e.continuous)
  have he (x : Cell) : mFourier (-n) x • rowTransverseSymbol e x = F (x 1,x 2) := by
    simp only [rowTransverseSymbol, ContinuousMap.coe_mk, F, smul_eq_mul, mFourier,
      Fin.prod_univ_three, Pi.neg_apply, h0, h1, neg_zero, fourier_zero, one_mul]
    ring
  unfold mFourierCoeff
  simp_rw [he]
  rw [integral_rowTransverse F hFc]
  unfold fourierCoeff
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (∫ X : UnitAddCircle, F (X,z) ∂AddCircle.haarAddCircle) =
    fourier (-(n 2)) z • rowFourierCoefficient e h z
  rw [rowFourierCoefficient_apply, fourierCoeff, smul_eq_mul, ← integral_const_mul]
  simp only [F, smul_eq_mul]

private theorem rowShiftSymbol_mul (v : C(UnitAddCircle, ℂ)) (h : ℤ) :
    continuousScalarL2Mul (rowTransverseSymbol (rowShiftSymbol v h)) =
      (continuousScalarL2Mul (rowLastSymbol v)).comp (characterL2Mul (![0,h,0] : Index)) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [continuousScalarL2Mul_ae (rowTransverseSymbol (rowShiftSymbol v h)) u,
    continuousScalarL2Mul_ae (rowLastSymbol v) (characterL2Mul (![0,h,0] : Index) u),
    characterL2Mul_ae (![0,h,0] : Index) u] with x hx hy hz
  rw [ContinuousLinearMap.comp_apply, hx, hy, hz]
  have hχ : mFourier (![0,h,0] : Index) x = fourier h (x 1) := by
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three]
    change fourier 0 (x 0) * fourier h (x 1) * fourier 0 (x 2) = _
    simp only [fourier_zero, one_mul, mul_one]
  simp only [rowTransverseSymbol, rowShiftSymbol, rowLastSymbol, ContinuousMap.coe_mk, hχ]
  ring

private theorem cellL2_eq_of_coeff {u v : CellL2}
    (h : ∀ n, mFourierCoeff u n = mFourierCoeff v n) : u = v := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem coeff_scalarMul_on_basis (e : C(Cell, ℂ)) (n k : Index) :
    mFourierCoeff (continuousScalarL2Mul e (mFourierBasis n)) k = mFourierCoeff e (k-n) := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [continuousScalarL2Mul_ae e (mFourierBasis n),
    coeFn_mFourierLp (d := Fin 3) 2 n] with x hx hn
  rw [hx, coe_mFourierBasis, hn]
  rw [show -(k-n) = -k+n by abel, mFourier_add]
  simp only [smul_eq_mul]
  ring

/-- Keep the zero axial label and the specified first transverse label. -/
def paddedFirstChannelProjection (m : ℤ) : CellL2 →L[ℂ] CellL2 :=
  (firstChannelL2Projection m).comp (axialL2Projection 0)

private theorem paddedFirstChannelProjection_coeff (m : ℤ) (u : CellL2) (n : Index) :
    mFourierCoeff (paddedFirstChannelProjection m u) n =
      if n 0 = 0 ∧ n 1 = m then mFourierCoeff u n else 0 := by
  simp only [paddedFirstChannelProjection, ContinuousLinearMap.comp_apply,
    firstChannelL2Projection_coeff, axialL2Projection_coeff]
  split_ifs <;> simp_all

private theorem paddedFirstChannelProjection_basis (m : ℤ) (n : Index) :
    paddedFirstChannelProjection m (mFourierBasis n) =
      if n 0 = 0 ∧ n 1 = m then mFourierBasis n else 0 := by
  apply cellL2_eq_of_coeff
  intro k
  by_cases hk : k = n
  · subst k
    rw [paddedFirstChannelProjection_coeff]
    split_ifs <;> simp only [← coefficientCLM_apply, map_zero]
  · have hz : mFourierCoeff (mFourierBasis n) k = 0 := by
      rw [← mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_apply, ite_eq_right hk]
    rw [paddedFirstChannelProjection_coeff, hz, ite_self]
    split_ifs <;> simp only [hz, ← coefficientCLM_apply, map_zero]

/-- The block between channels m and m+h on the zero axial row is
exactly the h-th Fourier coefficient in the first transverse
coordinate, composed with the character shift. -/
theorem paddedFirstChannel_mul_eq_fourierBlock
    (e : C(UnitAddCircle × UnitAddCircle, ℂ)) (m h : ℤ) :
    (paddedFirstChannelProjection (m+h)).comp
      ((continuousScalarL2Mul (rowTransverseSymbol e)).comp (paddedFirstChannelProjection m)) =
    (paddedFirstChannelProjection (m+h)).comp
      (((continuousScalarL2Mul (rowLastSymbol (rowFourierCoefficient e h))).comp
        (characterL2Mul (![0,h,0] : Index))).comp (paddedFirstChannelProjection m)) := by
  rw [← rowShiftSymbol_mul]
  let v := rowFourierCoefficient e h
  let A := (paddedFirstChannelProjection (m+h)).comp
    ((continuousScalarL2Mul (rowTransverseSymbol e)).comp (paddedFirstChannelProjection m))
  let B := (paddedFirstChannelProjection (m+h)).comp
    ((continuousScalarL2Mul (rowTransverseSymbol (rowShiftSymbol v h))).comp
      (paddedFirstChannelProjection m))
  change A = B
  have hEq (n : Index) : A (mFourierBasis n) = B (mFourierBasis n) := by
    change paddedFirstChannelProjection (m+h)
      (continuousScalarL2Mul (rowTransverseSymbol e) (paddedFirstChannelProjection m (mFourierBasis n))) =
      paddedFirstChannelProjection (m+h) (continuousScalarL2Mul
        (rowTransverseSymbol (rowShiftSymbol v h)) (paddedFirstChannelProjection m (mFourierBasis n)))
    rw [paddedFirstChannelProjection_basis]
    by_cases hn : n 0 = 0 ∧ n 1 = m
    · rw [ite_eq_left hn]
      apply cellL2_eq_of_coeff
      intro k
      rw [paddedFirstChannelProjection_coeff, paddedFirstChannelProjection_coeff]
      by_cases hk : k 0 = 0 ∧ k 1 = m+h
      · have h0 : (k-n) 0 = 0 := by rw [Pi.sub_apply, hk.1, hn.1, sub_zero]
        have h1 : (k-n) 1 = h := by rw [Pi.sub_apply, hk.2, hn.2]; omega
        rw [ite_eq_left hk, ite_eq_left hk, coeff_scalarMul_on_basis, coeff_scalarMul_on_basis,
          rowTransverseSymbol_coeff e _ h h0 h1,
          rowTransverseSymbol_coeff (rowShiftSymbol v h) _ h h0 h1, rowFourierCoefficient_shift]
      · rw [ite_eq_right hk, ite_eq_right hk]
    · rw [ite_eq_right hn, map_zero, map_zero, map_zero, map_zero]
  ext u : 1
  have hA := A.hasSum (mFourierBasis.hasSum_repr u)
  have hB := B.hasSum (mFourierBasis.hasSum_repr u)
  exact hA.unique (hB.congr_fun (fun n => by simp only [map_smul, hEq]))

/-- On the actual padded input and output channels, the transverse
multiplier's weak pairing is the pairing with its one Fourier block. -/
theorem inner_rowTransverseSymbol_eq_fourierBlock
    (e : C(UnitAddCircle × UnitAddCircle, ℂ)) (m h : ℤ) (u v : CellL2)
    (hua : axialL2Projection 0 u = u) (huc : firstChannelL2Projection m u = u)
    (hva : axialL2Projection 0 v = v) (hvc : firstChannelL2Projection (m+h) v = v) :
    inner ℂ v (continuousScalarL2Mul (rowTransverseSymbol e) u) =
      inner ℂ v ((continuousScalarL2Mul (rowLastSymbol (rowFourierCoefficient e h)))
        (characterL2Mul (![0,h,0] : Index) u)) := by
  have hu : paddedFirstChannelProjection m u = u := by
    simp only [paddedFirstChannelProjection, ContinuousLinearMap.comp_apply, hua, huc]
  have hv (w : CellL2) : inner ℂ v (paddedFirstChannelProjection (m+h) w) = inner ℂ v w := by
    simp only [paddedFirstChannelProjection, ContinuousLinearMap.comp_apply,
      ← firstChannelL2Projection_inner, hvc, ← axialL2Projection_inner, hva]
  have he := congrArg (fun T : CellL2 →L[ℂ] CellL2 => inner ℂ v (T u))
    (paddedFirstChannel_mul_eq_fourierBlock e m h)
  simpa only [ContinuousLinearMap.comp_apply, hu, hv] using he

end PeriodicAcoustic.Class44

