import PeriodicAcoustic.Class37AxialOffBlock
import PeriodicAcoustic.VariableScalarConductivity

/-! The smooth product rule gives both axial off-diagonal maps with no
finite Fourier support assumption on the coefficient. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- The bounded finite axial momentum acts on the form graph by using
the same Fourier mask on the value and each weak gradient. -/
def bandAxialMomentumGraph (N : ℕ) (s : ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (((2*Real.pi*(r : ℝ) : ℝ) : ℂ)+s) • axialProjection r

theorem bandAxialMomentumGraph_value (N : ℕ) (s : ℂ) (u : formGraph 0) :
    formGraphValue 0 (bandAxialMomentumGraph N s u) =
      bandAxialMomentum N s (formGraphValue 0 u) := by
  simp only [bandAxialMomentumGraph,bandAxialMomentum,sum_apply,
    smul_apply,map_sum,map_smul,axialProjection_value]

theorem bandAxialMomentumGraph_support (N : ℕ) (s : ℂ) (u : formGraph 0) :
    AxialBandSupported N (bandAxialMomentumGraph N s u) := by
  intro n hn
  rw [bandAxialMomentumGraph_value,bandAxialMomentum_coeff,ite_eq_right (not_le.mpr hn)]

private theorem axialShiftedMomentum_pairing (s : ℂ) (v u : formGraph 0) :
    inner ℂ (axialShiftedMomentum (conj s) v) (formGraphValue 0 u) =
      inner ℂ (formGraphValue 0 v) (axialShiftedMomentum s u) := by
  simp only [axialShiftedMomentum,inner_add_left,inner_smul_left,Complex.conj_conj,
    formGraphGrad_pairing,inner_add_right,inner_smul_right]

theorem axialProfileMultiplier_eq_smooth (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    axialProfileMultiplier α hα = smoothL2Mul (fun x => (α x : ℂ)) hs := by
  ext1 f
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    continuousScalarL2Mul_ae ⟨fun x => (α x : ℂ),hs.continuous⟩ f] with x hlo hhi
  exact hlo.trans hhi.symm

/-- Physical operator for the whole axial column with a central input.
For `Q = (D₀+s)P` the product rule gives `Mα Q² + M(D₀α)Q`. -/
def smoothAxialCoupling (N : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) : CellL2 →L[ℂ] CellL2 :=
  let Q := bandAxialMomentum N s
  (axialProfileMultiplier α hα).comp (Q.comp Q) +
    (smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)).comp Q

theorem smoothAxialCoupling_opNorm_le (N : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    ‖smoothAxialCoupling N s α hα hs‖ ≤
      ‖axialProfileMultiplier α hα‖ * (2*Real.pi*N+‖s‖)^2 +
      ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)‖ *
        (2*Real.pi*N+‖s‖) := by
  let L := axialProfileMultiplier α hα
  let M := smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)
  let Q := bandAxialMomentum N s
  let d : ℝ := 2*Real.pi*N+‖s‖
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hQ : ‖Q‖ ≤ d := bandAxialMomentum_opNorm_le N s
  have hQQ : ‖Q.comp Q‖ ≤ d^2 := (Q.opNorm_comp_le Q).trans
    (by rw [pow_two]; exact mul_le_mul hQ hQ (norm_nonneg Q) hd)
  change ‖L.comp (Q.comp Q) + M.comp Q‖ ≤ ‖L‖*d^2 + ‖M‖*d
  exact (norm_add_le _ _).trans (add_le_add
    ((L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hQQ (norm_nonneg L)))
    ((M.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg M))))

theorem smoothAxialCoupling_from_center_pairing {N : ℕ} (s : ℂ) {α : Cell → ℝ}
    (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {u : formGraph 0} (hu : AxialBandSupported N u) (v : formGraph 0) :
    inner ℂ (formGraphValue 0 v) (smoothAxialCoupling N s α hα hs (formGraphValue 0 u)) =
      inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) := by
  let f := fun x => (α x : ℂ)
  let M := smoothL2Mul f hs
  let D := smoothL2Mul (scalarMomentum 0 f) (smooth_scalarMomentum hs 0)
  let Q := bandAxialMomentum N s
  let q := bandAxialMomentumGraph N s u
  let V := formGraphValue 0
  obtain ⟨T,hT⟩ := exists_smoothGraphMultiplier 0 f hs
  have hM : axialProfileMultiplier α hα = M := axialProfileMultiplier_eq_smooth α hα hs
  have hq : V q = Q (V u) := bandAxialMomentumGraph_value N s u
  have hqu : Q (V u) = axialShiftedMomentum s u := bandAxialMomentum_eq_shifted_of_support hu s
  have hqq : Q (V q) = axialShiftedMomentum s q :=
    bandAxialMomentum_eq_shifted_of_support (bandAxialMomentumGraph_support N s u) s
  have hprod (w : formGraph 0) :
      axialShiftedMomentum s (T w) = M (axialShiftedMomentum s w)+D (V w) := by
    simp only [axialShiftedMomentum,hT.grad,hT.value,M,D,V,map_add,map_smul]
    abel
  calc
    _ = inner ℂ (V v) (M (Q (Q (V u))) + D (Q (V u))) := by
      simp only [smoothAxialCoupling,ContinuousLinearMap.comp_apply,add_apply,hM,Q,D,f,V]
    _ = inner ℂ (V v) (axialShiftedMomentum s (T q)) := by
      rw [← hq,hqq,← hprod]
    _ = inner ℂ (axialShiftedMomentum (conj s) v) (V (T q)) :=
      (axialShiftedMomentum_pairing s v (T q)).symm
    _ = _ := by
      rw [show V (T q) = M (V q) from hT.value q,hq,hqu,hM]

private theorem real_axialProfileMultiplier_pairing (α : Cell → ℝ) (hα : Continuous α)
    (f g : CellL2) :
    inner ℂ (axialProfileMultiplier α hα f) g = inner ℂ f (axialProfileMultiplier α hα g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 g] with x hf hg
  change inner ℂ ((axialProfileMultiplier α hα f) x) (g x) =
    inner ℂ (f x) ((axialProfileMultiplier α hα g) x)
  change (axialProfileMultiplier α hα f) x = (α x : ℂ)*f x at hf
  change (axialProfileMultiplier α hα g) x = (α x : ℂ)*g x at hg
  simp only [hf,hg,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- Interchanging the test and input takes the adjoint at the conjugate
height. This also gives the reverse cross norm from the same bound. -/
theorem smoothAxialCoupling_to_center_pairing {N : ℕ} (s : ℂ) {α : Cell → ℝ}
    (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {v : formGraph 0} (hv : AxialBandSupported N v) (u : formGraph 0) :
    inner ℂ (formGraphValue 0 v)
      ((smoothAxialCoupling N (conj s) α hα hs).adjoint (formGraphValue 0 u)) =
      inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) := by
  rw [← inner_conj_symm,ContinuousLinearMap.adjoint_inner_left,
    smoothAxialCoupling_from_center_pairing (conj s) hα hs hv u,Complex.conj_conj,inner_conj_symm,
    real_axialProfileMultiplier_pairing]

theorem smoothAxialCoupling_conj_adjoint_opNorm_le
    (N : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    ‖(smoothAxialCoupling N (conj s) α hα hs).adjoint‖ ≤
      ‖axialProfileMultiplier α hα‖ * (2*Real.pi*N+‖s‖)^2 +
      ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)‖ *
        (2*Real.pi*N+‖s‖) := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  simpa only [Complex.norm_conj] using smoothAxialCoupling_opNorm_le N (conj s) α hα hs

/-- The smooth coupling factors through the central projection on its
input. The pairing theorem therefore uses the same bounded column for
central and outer tests. -/
theorem smoothAxialCoupling_comp_of_center_mask (N : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (P : CellL2 →L[ℂ] CellL2)
    (hP : ∀ f n, mFourierCoeff (P f) n =
      if |n 0| ≤ (N : ℤ) then mFourierCoeff f n else 0) :
    (smoothAxialCoupling N s α hα hs).comp P = smoothAxialCoupling N s α hα hs := by
  have hQ (f : CellL2) : bandAxialMomentum N s (P f) = bandAxialMomentum N s f := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    change mFourierBasis.repr (bandAxialMomentum N s (P f)) n =
      mFourierBasis.repr (bandAxialMomentum N s f) n
    simp only [mFourierBasis_repr,bandAxialMomentum_coeff,hP]
    split_ifs <;> rfl
  ext1 f
  simp only [smoothAxialCoupling,ContinuousLinearMap.comp_apply,add_apply,hQ]

/-- The reverse weak coupling takes values in the central physical
subspace when the common value mask is orthogonal. -/
theorem center_mask_comp_smoothAxialCoupling_adjoint (N : ℕ) (s : ℂ) (α : Cell → ℝ)
    (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (P : CellL2 →L[ℂ] CellL2) (hself : P.adjoint = P)
    (hP : ∀ f n, mFourierCoeff (P f) n =
      if |n 0| ≤ (N : ℤ) then mFourierCoeff f n else 0) :
    P.comp (smoothAxialCoupling N s α hα hs).adjoint =
      (smoothAxialCoupling N s α hα hs).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint
    (smoothAxialCoupling_comp_of_center_mask N s α hα hs P hP)
  simpa only [ContinuousLinearMap.adjoint_comp,hself] using h

end PeriodicAcoustic.Class37
