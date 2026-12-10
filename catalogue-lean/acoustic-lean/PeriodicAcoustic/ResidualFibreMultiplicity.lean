import PeriodicAcoustic.ResidualMultiplicity
import PeriodicAcoustic.ResidualCompleteness
import PeriodicAcoustic.SelfAdjointFibre

/-! The finite least-squares multiplicity comparison for the actual
Fourier columns and mass eigenspace of a periodic elliptic tensor. -/

noncomputable section

open MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def fourierFiniteSynthesis (S : Finset Index) (v : S → FourierL2) :
    EuclideanSpace ℂ S →L[ℂ] FourierL2 :=
  ((EuclideanSpace.basisFun S ℂ).toBasis.constr ℂ v).toContinuousLinearMap

private theorem fourierFiniteSynthesis_apply (S : Finset Index) (v : S → FourierL2) (x : EuclideanSpace ℂ S) :
    fourierFiniteSynthesis S v x = ∑ j, x j • v j := by
  change (EuclideanSpace.basisFun S ℂ).toBasis.constr ℂ v x = _
  rw [Module.Basis.constr_apply_fintype]
  rfl

/-- The column action of the normalized shifted fibre on a finite trial
space, embedded in full Fourier mass space. -/
def TrigTensor.finiteShiftedTrial (A : TrigTensor) (q : Phase) (s : ℝ) (F : Finset Index) :
    EuclideanSpace ℂ F →L[ℂ] FourierL2 :=
  fourierFiniteSynthesis F (fun j => A.shiftedColumn q s j.1)

theorem TrigTensor.finiteShiftedTrial_entrywise (A : TrigTensor) (q : Phase) (s : ℝ) (F : Finset Index)
    (x : EuclideanSpace ℂ F) (m : Index) :
    A.finiteShiftedTrial q s F x m = ∑ j : F,
      (A.normalizedEntry q m j.1 - (if m = j.1 then (s : ℂ) else 0)) * x j := by
  classical
  rw [finiteShiftedTrial, fourierFiniteSynthesis_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, A.shiftedColumn_apply, mul_comm]

/-- No row outside the union of outgoing rows can contribute to a finite
trial. In particular the rows chosen in the residual include the output. -/
theorem TrigTensor.finiteShiftedTrial_zero_outside (A : TrigTensor) (q : Phase) (s : ℝ)
    (F Y : Finset Index) (x : EuclideanSpace ℂ F) {m : Index} (hm : m ∉ A.residualRows Y F) :
    A.finiteShiftedTrial q s F x m = 0 := by
  classical
  rw [A.finiteShiftedTrial_entrywise]
  apply Finset.sum_eq_zero
  intro j _
  have h : m ∉ A.outgoing j.1 := fun h => hm (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j.1,j.2,h⟩))
  have hz := shifted_blochEntry_zero_outside A (physicalPhase q) (4 * Real.pi^2*s) h
  rw [A.shifted_entry_scaled] at hz
  have hs : ((4 * Real.pi^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (4 * Real.pi^2 : ℝ) ≠ 0 by positivity)
  rw [(mul_eq_zero.mp hz).resolve_left hs,zero_mul]

/-- The inclusion of the finite observation space into Fourier mass space. -/
def fourierObservationInclusion (Y : Finset Index) : EuclideanSpace ℂ Y →L[ℂ] FourierL2 :=
  fourierFiniteSynthesis Y (fun j => lp.single 2 j.1 1)

theorem fourierObservationInclusion_single (Y : Finset Index) (j : Y) :
    fourierObservationInclusion Y (EuclideanSpace.single j (1 : ℂ)) = lp.single 2 j.1 1 := by
  classical
  rw [fourierObservationInclusion, fourierFiniteSynthesis_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

theorem fourierObservationInclusion_adjoint_apply (Y : Finset Index) (c : FourierL2) (j : Y) :
    ((fourierObservationInclusion Y).adjoint c) j = c j.1 := by
  classical
  calc
    _ = inner ℂ (EuclideanSpace.single j (1 : ℂ)) ((fourierObservationInclusion Y).adjoint c) := by
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    _ = inner ℂ (lp.single 2 j.1 (1 : ℂ)) c := by
      rw [adjoint_inner_right, fourierObservationInclusion_single]
    _ = _ := by simp [lp.inner_single_left, RCLike.inner_apply]

theorem fourierObservationInclusion_adjoint_norm_sq (Y : Finset Index) (c : FourierL2) :
    ‖(fourierObservationInclusion Y).adjoint c‖ ^ 2 = ∑ j ∈ Y, ‖c j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [fourierObservationInclusion_adjoint_apply]
  exact Y.sum_attach (fun j => ‖c j‖^2)

/-- The Fourier mass-space kernel is the common annihilator of all
finitely supported shifted trial columns. Its agreement with the
unbounded fibre eigen-equation is checked below. -/
def TrigTensor.fourierFibreKernel (A : TrigTensor) (q : Phase) (s : ℝ) : Submodule ℂ FourierL2 :=
  (A.trialAction q s).rangeᗮ

instance (A : TrigTensor) (q : Phase) (s : ℝ) : CompleteSpace (A.fourierFibreKernel q s) :=
  ((A.trialAction q s).range.isClosed_orthogonal).completeSpace_coe

theorem TrigTensor.mem_fourierFibreKernel_iff (A : TrigTensor) (q : Phase) (s : ℝ) (c : FourierL2) :
    c ∈ A.fourierFibreKernel q s ↔ ∀ j, inner ℂ (A.shiftedColumn q s j) c = 0 := by
  rw [fourierFibreKernel, Submodule.mem_orthogonal]
  constructor
  · intro h j
    exact h _ ⟨Finsupp.single j 1,by simp [trialAction]⟩
  · rintro h _ ⟨w,rfl⟩
    simp only [trialAction, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_smul_left, h, mul_zero, Finset.sum_const_zero]

theorem TrigTensor.fourierFibreKernel_le_finiteTrial_orthogonal (A : TrigTensor) (q : Phase) (s : ℝ)
    (F : Finset Index) : A.fourierFibreKernel q s ≤ (A.finiteShiftedTrial q s F).toLinearMap.rangeᗮ := by
  intro c hc
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x,rfl⟩
  have h := (A.mem_fourierFibreKernel_iff q s c).mp hc
  change inner ℂ (A.finiteShiftedTrial q s F x) c = 0
  simp only [finiteShiftedTrial,fourierFiniteSynthesis_apply,sum_inner,inner_smul_left,h,mul_zero,Finset.sum_const_zero]

set_option maxHeartbeats 1900000 in
/-- Reconstruct the exact Fourier coefficients of every kernel vector as
a weak solution. The column cutoff argument supplies the form domain. -/
theorem TrigTensor.exists_weak_with_fourierFibreKernel (A : TrigTensor) (q : Phase) (s a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ i, |q i| ≤ 1/2)
    (c : FourierL2) (hc : c ∈ A.fourierFibreKernel q s) :
    ∃ u : FormVector (physicalPhase q), (∀ n, mFourierCoeff u.val n = c n) ∧
      ∀ v, weakForm A.field v u = (↑(4*Real.pi^2*s : ℝ) : ℂ) * inner ℂ v.val u.val := by
  have hnull := (A.mem_fourierFibreKernel_iff q s c).mp hc
  have hkin := A.summable_kinetic_of_column_null q s a ha hell hq c hnull
  have hm : Summable fun n => ‖c n‖^2 := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp c.property
  obtain ⟨u,hu⟩ := (exists_formVector_iff (physicalPhase q) c).mpr ⟨hm,hkin⟩
  refine ⟨u,hu,weak_equation_of_mode_tests A.boundedField _ u ?_⟩
  intro n
  have hn : n ∈ A.outgoing n := Finset.mem_insert_self _ _
  have hs := hnull n
  rw [A.inner_shiftedColumn] at hs
  have hscaled : (∑ m ∈ A.outgoing n, conj
      (A.blochEntry (physicalPhase q) m n - (if m = n then ((4 * Real.pi^2 * s : ℝ) : ℂ) else 0)) *
        mFourierCoeff u.val m) = 0 := by
    simp_rw [A.shifted_entry_scaled, hu, map_mul, mul_assoc, ← Finset.mul_sum]
    rw [hs,mul_zero]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib] at hscaled
  simp only [apply_ite, Complex.conj_ofReal, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', ite_eq_left hn] at hscaled
  rw [weakForm_outgoing]
  change _ = _ * inner ℂ (mFourierBasis (d := Fin 3) n) u.val
  rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
  exact sub_eq_zero.mp hscaled

set_option maxHeartbeats 1900000 in
/-- Fourier synthesis identifies the column kernel exactly with the
eigenspace of the unbounded self-adjoint real fibre in mass space. -/
theorem TrigTensor.mem_fourierFibreKernel_iff_operator_eigenvector (A : TrigTensor) (q : Phase) (s a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ i, |q i| ≤ 1/2) (c : FourierL2) :
    c ∈ A.fourierFibreKernel q s ↔
      (mFourierBasis.repr.symm c, (↑(4*Real.pi^2*s : ℝ) : ℂ) • mFourierBasis.repr.symm c) ∈
        (realFibreOperator A.field A.boundedField a ha hell (physicalPhase q)).graph := by
  rw [realFibreOperator_mem_graph_iff_weak]
  constructor
  · intro hc
    obtain ⟨u,hu,hw⟩ := A.exists_weak_with_fourierFibreKernel q s a ha hell hq c hc
    have hu' : mFourierBasis.repr u.val = c := by
      ext n
      rw [mFourierBasis_repr,hu]
    have hv : u.val = mFourierBasis.repr.symm c := by rw [← hu',LinearIsometryEquiv.symm_apply_apply]
    exact ⟨u,hv,fun v => by rw [hw v,inner_smul_right,hv]⟩
  · rintro ⟨u,hu,hw⟩
    apply (A.mem_fourierFibreKernel_iff q s c).mpr
    have hu' (n : Index) : mFourierCoeff u.val n = c n := by
      rw [← mFourierBasis_repr,hu,LinearIsometryEquiv.apply_symm_apply]
    have hw' (v : FormVector (physicalPhase q)) : weakForm A.field v u =
        (↑(4*Real.pi^2*s : ℝ) : ℂ) * inner ℂ v.val u.val := by rw [hw v,inner_smul_right,hu]
    intro n
    rw [A.inner_shiftedColumn]
    have hh := weak_eigen_outgoing A (physicalPhase q) (4 * Real.pi^2 * s) u hw' n
    simp_rw [A.shifted_entry_scaled, hu', map_mul, mul_assoc, ← Finset.mul_sum] at hh
    have hscale : ((4 * Real.pi^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (4 * Real.pi^2 : ℝ) ≠ 0 by positivity)
    exact (mul_eq_zero.mp hh).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hscale)

set_option maxHeartbeats 2100000 in
/-- The low-mode observed squared norm is at least the stated fraction of
the mass of every vector in the true Fourier eigenspace. -/
theorem TrigTensor.fourierFibreKernel_low_mode_mass (A : TrigTensor) (q : Phase) (s a B : ℝ) (K : ℕ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ i, |q i| ≤ 1/2) (hsB : s ≤ B)
    (c : A.fourierFibreKernel q s) :
    (1-B/(a*((K : ℝ)+1/2)^2))*‖(c : FourierL2)‖^2 ≤
      ‖(fourierObservationInclusion (modeCube K)).adjoint c.1‖^2 := by
  obtain ⟨u,hu,hw⟩ := A.exists_weak_with_fourierFibreKernel q s a ha hell hq c.1 c.property
  let E := 4 * Real.pi^2
  let w := ((K : ℝ)+1/2)^2
  let C := a*w
  have hE : 0 < E := by dsimp [E]; positivity
  have hC : 0 < C := by dsimp [C,w]; positivity
  have hzone (j : Fin 3) : |physicalPhase q j| ≤ Real.pi := by
    rw [physicalPhase,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc
      _ ≤ (2 * Real.pi)*(1/2) := mul_le_mul_of_nonneg_left (hq j) (by positivity)
      _ = _ := by ring
  have hfloor (n : Index) (hn : n ∉ modeCube K) : E*w ≤ modeWeight (physicalPhase q) n := by
    convert outside_modeCube_floor K _ hzone n hn using 1
    dsimp [E,w]
    ring
  have hm := weak_solution_low_mode_mass ha.le A.boundedField hell _ hfloor u hw
  have hcoeff : mFourierCoeff u.val = c.1 := funext hu
  rw [hcoeff] at hm
  have hmass : mass c.1 = ‖(c : FourierL2)‖^2 := by
    simpa [mass] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c.1).symm
  rw [hmass,← fourierObservationInclusion_adjoint_norm_sq] at hm
  let M := ‖(c : FourierL2)‖^2
  let L := ‖(fourierObservationInclusion (modeCube K)).adjoint c.1‖^2
  have hscaled : C*(M-L) ≤ s*M := by
    apply le_of_mul_le_mul_left _ hE
    calc
      _ = a*(E*w)*(M-L) := by dsimp [C]; ring
      _ ≤ E*s*M := hm
      _ = _ := by ring
  change (1-B/C)*M ≤ L
  apply le_of_mul_le_mul_left _ hC
  have hdiv : C*(1-B/C) = C-B := by field_simp [hC.ne']
  rw [← mul_assoc,hdiv]
  have hBM : s*M ≤ B*M := mul_le_mul_of_nonneg_right hsB (sq_nonneg _)
  nlinarith only [hscaled,hBM]

open ResidualLeastSquares

/-- The residual for the exact finite Fourier section dominates the true
low-mode kernel projection. Both associated Gram operators have at least
the full eigenspace dimension of eigenvalues above or at the mass floor. -/
theorem TrigTensor.finiteSection_residual_multiplicity (A : TrigTensor) (q : Phase) (s a B : ℝ)
    (K : ℕ) (F : Finset Index) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hq : ∀ i, |q i| ≤ 1/2) (hsB : s ≤ B) (heta : 0 < 1-B/(a*((K : ℝ)+1/2)^2)) :
    let Y := modeCube K
    let I := fourierObservationInclusion Y
    let D := A.finiteShiftedTrial q s F
    let N := A.fourierFibreKernel q s
    let η := 1-B/(a*((K : ℝ)+1/2)^2)
    (∀ y, (inner ℂ y (kernelCompression N I y)).re ≤ (inner ℂ y (residualGram (optimalOperatorResidual D I) y)).re) ∧
    Module.finrank ℂ N ≤ {i : Fin (Module.finrank ℂ (EuclideanSpace ℂ Y)) | η ≤
      (residualGram_isSymmetric (N.orthogonalProjectionOnto.comp I)).eigenvalues rfl i}.ncard ∧
    Module.finrank ℂ N ≤ {i : Fin (Module.finrank ℂ (EuclideanSpace ℂ Y)) | η ≤
      (residualGram_isSymmetric (optimalOperatorResidual D I)).eigenvalues rfl i}.ncard := by
  dsimp only
  exact ⟨kernelCompression_form_le_optimalGram _ _ _ (A.fourierFibreKernel_le_finiteTrial_orthogonal q s F),
    kernel_and_optimalGram_count_ge _ _ _ (A.fourierFibreKernel_le_finiteTrial_orthogonal q s F)
      heta (fun c => A.fourierFibreKernel_low_mode_mass q s a B K ha hell hq hsB c)⟩

end PeriodicAcoustic
