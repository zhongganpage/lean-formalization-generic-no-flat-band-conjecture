import PeriodicAcoustic.Class39ShellMatrixPhysical

/-! The coefficient mass used in the shell average is the exact Parseval
mass of the finite matrix of transverse multiplier envelopes. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Classical ENNReal Topology

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def sliceEnvelope (d : Cell → ℝ) (hd : Continuous d) (j : ℤ) :
    C(TransverseCell,ℂ) :=
  ⟨fun y => axialSliceFourierCoeff d y j, axialSliceFourierCoeff_continuous d hd j⟩

/-- Ordinary transverse continuous function in each omitted matrix entry. -/
def omittedShellMatrixEnvelope (N : ℕ) (z : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U) (r s : ℤ) : C(TransverseCell,ℂ) :=
  if IsOmittedAxialPair N r s then
    (class39ShiftedAxialMomentum z r * class39ShiftedAxialMomentum z s) •
      sliceEnvelope d hd (r-s) + sliceEnvelope U hU (r-s)
  else 0

private def transverseFourierCLM (q : TransverseIndex) : TransverseL2 →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : TransverseIndex => ℂ) 2 q).comp
    (mFourierBasis (d := Fin 2)).repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem transverseFourierCLM_apply (q : TransverseIndex) (f : TransverseL2) :
    transverseFourierCLM q f = mFourierCoeff f q := by
  change ((mFourierBasis (d := Fin 2)).repr f) q = _
  rw [mFourierBasis_repr]

/-- The entries in the physical compressed operator are exactly the
Fourier coefficients of the continuous transverse matrix. -/
theorem omittedShellMatrixEnvelope_coeff (N : ℕ) (z : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U) (r s : ℤ) (q : TransverseIndex) :
    mFourierCoeff ((omittedShellMatrixEnvelope N z d U hd hU r s).toLp 2 volume ℂ) q =
      omittedShellMatrixCoeff N z d U r s q := by
  rw [← transverseFourierCLM_apply]
  unfold omittedShellMatrixEnvelope omittedShellMatrixCoeff
  split_ifs
  · rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,
      transverseFourierCLM_apply,transverseFourierCLM_apply,mFourierCoeff_toLp,mFourierCoeff_toLp]
    rfl
  · rw [map_zero,map_zero]

/-- Exact unweighted mass of the coefficient matrix, obtained using
Parseval on each retained pair. -/
theorem omittedShellMatrixCoefficientMass_hasSum (N : ℕ) (z : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U) (rows : Finset ℤ) :
    HasSum (shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z d U))
      (∑ r ∈ rows, ∑ s ∈ rows,
        ‖(omittedShellMatrixEnvelope N z d U hd hU r s).toLp 2 volume ℂ‖^2) := by
  unfold shellMatrixCoefficientMass
  apply hasSum_sum
  intro r _
  apply hasSum_sum
  intro s _
  let f : TransverseL2 := (omittedShellMatrixEnvelope N z d U hd hU r s).toLp 2 volume ℂ
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,mFourierBasis_repr,LinearIsometryEquiv.norm_map,
    f,omittedShellMatrixEnvelope_coeff] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((mFourierBasis (d := Fin 2)).repr f)

/-- At each fixed transverse displacement, convergence of the joint
physical Fourier coefficients gives convergence of the finite matrix mass. -/
theorem tendsto_omittedShellMatrixCoefficientMass_of_jointCoeff {κ : Type*}
    (l : Filter κ) (N : ℕ) (z : ℂ) (rows : Finset ℤ)
    (d U : κ → Cell → ℝ) (hd : ∀ j, Continuous (d j)) (hU : ∀ j, Continuous (U j))
    (hd₀ : ∀ n : Index, Tendsto (fun j => axialProfileCoeff (d j) n) l (𝓝 0))
    (hU₀ : ∀ n : Index, Tendsto (fun j => axialProfileCoeff (U j) n) l (𝓝 0))
    (q : TransverseIndex) :
    Tendsto (fun j => shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z (d j) (U j)) q)
      l (𝓝 0) := by
  have hentry (r s : ℤ) :
      Tendsto (fun j => omittedShellMatrixCoeff N z (d j) (U j) r s q) l (𝓝 0) := by
    by_cases hp : IsOmittedAxialPair N r s
    · have hEq (j : κ) :
          omittedShellMatrixCoeff N z (d j) (U j) r s q =
            (class39ShiftedAxialMomentum z r * class39ShiftedAxialMomentum z s) *
              axialProfileCoeff (d j) (Fin.cases (r-s) q) +
              axialProfileCoeff (U j) (Fin.cases (r-s) q) := by
        rw [omittedShellMatrixCoeff,ite_eq_left hp,mFourierCoeff_axialSliceFourierCoeff _ (hd j),
          mFourierCoeff_axialSliceFourierCoeff _ (hU j)]
      simp_rw [hEq]
      simpa only [mul_zero,add_zero] using
        (tendsto_const_nhds.mul (hd₀ (Fin.cases (r-s) q))).add (hU₀ (Fin.cases (r-s) q))
    · simpa only [omittedShellMatrixCoeff,ite_eq_right hp] using
        (tendsto_const_nhds : Tendsto (fun _ : κ => (0 : ℂ)) l (𝓝 0))
  unfold shellMatrixCoefficientMass
  simpa only [norm_zero,zero_pow (show (2 : ℕ) ≠ 0 by decide),Finset.sum_const_zero] using
    (tendsto_finsetSum rows fun r _ => tendsto_finsetSum rows fun s _ => (hentry r s).norm.pow 2)

end PeriodicAcoustic.Class39
