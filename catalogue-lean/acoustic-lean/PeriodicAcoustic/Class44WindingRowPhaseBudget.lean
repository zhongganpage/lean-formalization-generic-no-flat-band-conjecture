import PeriodicAcoustic.Class44RowPhaseBudget
import PeriodicAcoustic.Class44WindingRowTransfer
import PeriodicAcoustic.Class44LayeredRowAssembly

/-! Literal Cartesian winding rows satisfy the modewise and square-mass
hypotheses for the averaged physical shell estimate. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Classical ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class37 Class39 Class41

attribute [local instance] circleHaarMeasureSpace

local notation "μc" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private abbrev Profile := UnitAddTorus (Fin 4) → ℝ

/-- The sum of the principal and scalar correction traces with their
respective fixed axial weights. -/
def opticalWindingRowSymbol {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (wA wU : C(UnitAddCircle, ℂ)) (A U : Profile)
    (hA : ContDiff ℝ ∞ (A ∘ fastTorusProjection)) (hU : ContDiff ℝ ∞ (U ∘ fastTorusProjection))
    (N : ℕ) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  ⟨fun y => axialWeightedOpticalWindingRow C wA A N y + axialWeightedOpticalWindingRow C wU U N y,
    (axialWeightedOpticalWindingRow_continuous C wA hA N).add
      (axialWeightedOpticalWindingRow_continuous C wU hU N)⟩

private theorem windingVertical_smooth_mean {f : Profile}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (hM : ∀ x : Cell, (∫ u : UnitAddCircle, f (fastCirclePoint x u)) = 0) (n : ℕ) :
    ContDiff ℝ ∞ (((slowFastDerivative 2)^[n] f) ∘ fastTorusProjection) ∧
      ∀ x : Cell, (∫ u : UnitAddCircle, ((slowFastDerivative 2)^[n] f) (fastCirclePoint x u)) = 0 := by
  induction n with
  | zero => exact ⟨hf,hM⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨slowFastDerivative_smooth 2 ih.1, slowFastDerivative_fastMeanZero 2 ih.1 ih.2⟩

/-- Fixed weighted axial traces of two smooth zero-mean winding
profiles produce the square budgets used by Class 44. The weights
may differ across a finite set of retained row labels. -/
theorem exists_opticalWindingRowSymbols_phaseBudget
    {J : ℝ → ℝ} (C : AxialOpticalChart J) (hJ : Function.Periodic J 1)
    (hJc : Continuous J) (hpos : ∀ t, 0 < J t)
    {R : Type*} [Fintype R] (wA wU : R → C(UnitAddCircle, ℂ))
    (A U : Profile) (hA : ContDiff ℝ ∞ (A ∘ fastTorusProjection))
    (hU : ContDiff ℝ ∞ (U ∘ fastTorusProjection))
    (hMA : ∀ x : Cell, (∫ u : UnitAddCircle, A (fastCirclePoint x u)) = 0)
    (hMU : ∀ x : Cell, (∫ u : UnitAddCircle, U (fastCirclePoint x u)) = 0) :
    let e (i : ℕ) (r : R) := opticalWindingRowSymbol C (wA r) (wU r) A U hA hU i
    ∃ (cap : ℕ → R → ℤ → ℝ) (mass : ℕ → ℤ → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ i r h, 0 ≤ cap i r h) ∧
      (∀ i r h x, ‖rowLastSymbol (rowFourierCoefficient (e i r) h) x‖ ≤ cap i r h) ∧
      (∀ i r h x, ‖scalarMomentum 2 (rowLastSymbol (rowFourierCoefficient (e i r) h)) x‖ ≤ cap i r h) ∧
      (∀ i h, 0 ≤ mass i h) ∧ (∀ i r h, (cap i r h)^2 ≤ mass i h) ∧
      (∀ i, Summable (mass i)) ∧ (∀ i, (∑' h, mass i h) ≤ B) ∧
      (∀ h, Tendsto (fun i => mass i h) atTop (𝓝 0)) := by
  classical
  dsimp only
  let e (i : ℕ) (r : R) := opticalWindingRowSymbol C (wA r) (wU r) A U hA hU i
  let a (k : ℕ) := (slowFastDerivative 2)^[k] A
  let u (k : ℕ) := (slowFastDerivative 2)^[k] U
  let fA (i : ℕ) (r : R) (k : ℕ) := axialWeightedOpticalWindingRow C (wA r) (a k) i
  let fU (i : ℕ) (r : R) (k : ℕ) := axialWeightedOpticalWindingRow C (wU r) (u k) i
  let f (i : ℕ) (r : R) (k : Fin 4) (p : UnitAddCircle × UnitAddCircle) :=
    fA i r k.val (p.2,p.1) + fU i r k.val (p.2,p.1)
  have ha (k : ℕ) : ContDiff ℝ ∞ (a k ∘ fastTorusProjection) :=
    (windingVertical_smooth_mean hA hMA k).1
  have hu (k : ℕ) : ContDiff ℝ ∞ (u k ∘ fastTorusProjection) :=
    (windingVertical_smooth_mean hU hMU k).1
  have hAc (i : ℕ) (r : R) (k : ℕ) : Continuous (fA i r k) :=
    axialWeightedOpticalWindingRow_continuous C (wA r) (ha k) i
  have hUc (i : ℕ) (r : R) (k : ℕ) : Continuous (fU i r k) :=
    axialWeightedOpticalWindingRow_continuous C (wU r) (hu k) i
  have hfc (i : ℕ) (r : R) (k : Fin 4) : Continuous (f i r k) :=
    ((hAc i r k.val).comp continuous_swap).add ((hUc i r k.val).comp continuous_swap)
  choose BA _ hAB using fun (r : R) (k : Fin 4) =>
    exists_axialWeightedOpticalWindingRow_bound C (wA r) (ha k.val)
  choose BU _ hUB using fun (r : R) (k : Fin 4) =>
    exists_axialWeightedOpticalWindingRow_bound C (wU r) (hu k.val)
  have hD (i : ℕ) (r : R) (j : Fin 3) (t : ℝ) (X : UnitAddCircle) :
      HasDerivAt (fun s : ℝ => f i r j.castSucc ((s : UnitAddCircle),X))
        (f i r j.succ ((t : UnitAddCircle),X)) t := by
    have hD1 := axialWeightedOpticalWindingRow_hasDerivAt C (wA r) (ha j.val) i X t
    have hD2 := axialWeightedOpticalWindingRow_hasDerivAt C (wU r) (hu j.val) i X t
    have ha' : a (j.val+1) = slowFastDerivative 2 (a j.val) := Function.iterate_succ_apply' ..
    have hu' : u (j.val+1) = slowFastDerivative 2 (u j.val) := Function.iterate_succ_apply' ..
    change HasDerivAt (fun s : ℝ => fA i r j.val (X,(s : UnitAddCircle)) +
        fU i r j.val (X,(s : UnitAddCircle)))
      (fA i r (j.val+1) (X,(t : UnitAddCircle)) +
        fU i r (j.val+1) (X,(t : UnitAddCircle))) t
    have hdA : fA i r (j.val+1) (X,(t : UnitAddCircle)) =
        axialWeightedOpticalWindingRow C (wA r) (slowFastDerivative 2 (a j.val)) i
          (X,(t : UnitAddCircle)) := by simp only [fA,ha']
    have hdU : fU i r (j.val+1) (X,(t : UnitAddCircle)) =
        axialWeightedOpticalWindingRow C (wU r) (slowFastDerivative 2 (u j.val)) i
          (X,(t : UnitAddCircle)) := by simp only [fU,hu']
    rw [hdA,hdU]
    exact hD1.add hD2
  have hBd (i : ℕ) (r : R) (k : Fin 4) (z X : UnitAddCircle) :
      ‖f i r k (z,X)‖ ≤ BA r k + BU r k :=
    (norm_add_le _ _).trans (add_le_add (hAB r k i _) (hUB r k i _))
  have hvan (r : R) (h : ℤ) (j : Fin 3) : TendstoUniformly
      (fun i z => fourierCoeff (fun X => f i r j.castSucc (z,X)) h) 0 atTop := by
    have h1 := tendstoUniformly_fourierCoeff_axialWeightedOpticalWindingRow C hJ hJc hpos (wA r)
      (ha j.val) (windingVertical_smooth_mean hA hMA j.val).2 h
    have h2 := tendstoUniformly_fourierCoeff_axialWeightedOpticalWindingRow C hJ hJc hpos (wU r)
      (hu j.val) (windingVertical_smooth_mean hU hMU j.val).2 h
    rw [Metric.tendstoUniformly_iff] at h1 h2 ⊢
    intro ε hε
    filter_upwards [h1 (ε/2) (by positivity), h2 (ε/2) (by positivity)] with i hiA hiU
    intro z
    have hIA : Integrable (fun X => fA i r j.val (X,z)) μc :=
      ((hAc i r j.val).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hIU : Integrable (fun X => fU i r j.val (X,z)) μc :=
      ((hUc i r j.val).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hFourier := congrFun (fourierCoeff.add hIA hIU) h
    change fourierCoeff (fun X => f i r j.castSucc (z,X)) h =
      fourierCoeff (fun X => fA i r j.val (X,z)) h +
        fourierCoeff (fun X => fU i r j.val (X,z)) h at hFourier
    rw [Pi.zero_apply, dist_zero_left, hFourier]
    have hAb : ‖fourierCoeff (fun X => fA i r j.val (X,z)) h‖ < ε/2 := by
      simpa only [Pi.zero_apply, dist_zero_left] using hiA z
    have hUb : ‖fourierCoeff (fun X => fU i r j.val (X,z)) h‖ < ε/2 := by
      simpa only [Pi.zero_apply, dist_zero_left] using hiU z
    exact (norm_add_le _ _).trans_lt ((add_lt_add hAb hUb).trans_le (by linarith))
  exact exists_rowPhase_squareBudget atTop e f hfc (fun _ _ _ _ => rfl)
    hD (fun r k => BA r k + BU r k) hBd hvan

/-- The axial weight in the omitted principal entry, including its two
shifted momenta. -/
def omittedWindingPrincipalWeight (K : ℕ) (s : ℂ) (r m : ℤ) : C(UnitAddCircle, ℂ) :=
  if IsOmittedAxialPair K r m then
    (class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m) • fourier (-(r-m))
  else 0

/-- The axial weight in the omitted product-rule entry. -/
def omittedWindingCorrectionWeight (K : ℕ) (r m : ℤ) : C(UnitAddCircle, ℂ) :=
  if IsOmittedAxialPair K r m then fourier (-(r-m)) else 0

/-- The weighted winding symbol is the actual transverse envelope of
the omitted matrix entry whenever its principal and scalar profiles
are the given optical windings. -/
theorem opticalWindingRowSymbol_eq_omittedEnvelope
    {J : ℝ → ℝ} (C : AxialOpticalChart J) (K : ℕ) (s : ℂ) (r m : ℤ) (N : ℕ)
    (A U : Profile) (hA : ContDiff ℝ ∞ (A ∘ fastTorusProjection))
    (hU : ContDiff ℝ ∞ (U ∘ fastTorusProjection))
    (d V : Cell → ℝ) (hd : Continuous d) (hV : Continuous V)
    (hdEq : firstOpticalTransport C (fun x : Cell => A (fastCirclePoint x (N • x 1))) = d)
    (hVEq : firstOpticalTransport C (fun x : Cell => U (fastCirclePoint x (N • x 1))) = V) :
    opticalWindingRowSymbol C (omittedWindingPrincipalWeight K s r m)
      (omittedWindingCorrectionWeight K r m) A U hA hU N =
    layeredRowOnTwoCircles (omittedShellMatrixEnvelope K s d V hd hV r m) := by
  ext p
  by_cases hc : IsOmittedAxialPair K r m
  · simp only [opticalWindingRowSymbol, omittedWindingPrincipalWeight, omittedWindingCorrectionWeight,
      omittedShellMatrixEnvelope, hc, ite_true, ContinuousMap.coe_mk, layeredRowOnTwoCircles]
    let q := class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m
    change axialWeightedOpticalWindingRow C (q • fourier (-(r-m))) A N p +
        axialWeightedOpticalWindingRow C (fourier (-(r-m))) U N p =
      q*axialSliceFourierCoeff d ![p.1,p.2] (r-m) + axialSliceFourierCoeff V ![p.1,p.2] (r-m)
    rw [← hdEq, ← hVEq, axialSliceFourierCoeff, axialSliceFourierCoeff, fourierCoeff, fourierCoeff,
      ← integral_const_mul]
    apply congrArg₂ (· + ·)
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    · rfl
  · simp [opticalWindingRowSymbol, omittedWindingPrincipalWeight, omittedWindingCorrectionWeight,
      omittedShellMatrixEnvelope, hc, layeredRowOnTwoCircles, axialWeightedOpticalWindingRow]

end PeriodicAcoustic.Class44

