import PeriodicAcoustic.FirstShellSaturation
import PeriodicAcoustic.LowMassCoordinates
import PeriodicAcoustic.ScaledEntries
import Mathlib.Analysis.Matrix.Spectrum

/-! The six-mode Gram matrix and its least Rayleigh value on the physical
periodic first shell. -/

noncomputable section

open Set UnitAddTorus Matrix
open scoped BigOperators InnerProductSpace ComplexConjugate Matrix

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The material form tested against the six actual periodic Fourier waves. -/
def firstShellGram (D : Field) : Matrix firstPeriodicShellModes firstPeriodicShellModes ℂ :=
  fun m n => weakForm D (modeVector 0 m.1) (modeVector 0 n.1)

theorem firstShellGram_isHermitian (D : Field) (hs : ∀ x i j, D x i j = D x j i) :
    (firstShellGram D).IsHermitian := by
  unfold Matrix.IsHermitian
  ext m n
  exact Inertia.weakForm_conjugate hs _ _

theorem TrigTensor.firstShellGram_eq_normalizedEntry (D : TrigTensor)
    (m n : firstPeriodicShellModes) :
    firstShellGram D.field m n =
      ((4*Real.pi^2 : ℝ) : ℂ) * D.normalizedEntry 0 m.1 n.1 := by
  rw [← D.physical_entry_eq_scaled]
  have hphase : physicalPhase 0 = 0 := by ext j; simp [physicalPhase]
  rw [hphase]
  exact weakForm_matrix_element D 0 m.1 n.1

/-- The real quadratic form of the first-shell matrix in Euclidean
mass coordinates. -/
def firstShellGramEnergy (D : Field) (z : EuclideanSpace ℂ firstPeriodicShellModes) : ℝ :=
  (∑ m : firstPeriodicShellModes, conj (z m) *
    ∑ n : firstPeriodicShellModes, firstShellGram D m n * z n).re

private theorem continuous_firstShellGramEnergy (D : Field) :
    Continuous (firstShellGramEnergy D) := by
  unfold firstShellGramEnergy
  have hc (i : firstPeriodicShellModes) :
      Continuous (fun z : EuclideanSpace ℂ firstPeriodicShellModes => z i) :=
    PiLp.continuous_apply 2 (fun _ : firstPeriodicShellModes => ℂ) i
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun m _ =>
    (Complex.continuous_conj.comp (hc m)).mul
      (continuous_finsetSum _ fun n _ => continuous_const.mul (hc n)))

private theorem firstShellGramEnergy_smul (D : Field) (s : ℝ)
    (z : EuclideanSpace ℂ firstPeriodicShellModes) :
    firstShellGramEnergy D ((s : ℂ) • z) = s^2*firstShellGramEnergy D z := by
  simp only [firstShellGramEnergy,PiLp.smul_apply,smul_eq_mul]
  have he :
      (∑ m : firstPeriodicShellModes, conj ((s : ℂ)*z m) *
        ∑ n : firstPeriodicShellModes, firstShellGram D m n * ((s : ℂ)*z n)) =
      ((s^2 : ℝ) : ℂ) * (∑ m : firstPeriodicShellModes, conj (z m) *
        ∑ n : firstPeriodicShellModes, firstShellGram D m n * z n) := by
    simp only [map_mul,Complex.conj_ofReal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [he,Complex.re_ofReal_mul]

/-- A first-shell wave paired with itself equals its actual matrix energy. -/
theorem firstShellGramEnergy_eq_weakForm (D : Field) (hD : BoundedField D)
    (hs : ∀ x i j, D x i j = D x j i) (u : FormVector 0)
    (hu : ∀ n ∉ firstPeriodicShellModes, mFourierCoeff u.val n = 0)
    (z : EuclideanSpace ℂ firstPeriodicShellModes)
    (hz : ∀ n : firstPeriodicShellModes, z n = mFourierCoeff u.val n.1) :
    firstShellGramEnergy D z = (weakForm D u u).re := by
  let S := firstPeriodicShellModes
  have hrow (m : S) : weakForm D (modeVector 0 m.1) u =
      ∑ n : S, firstShellGram D m n * z n := by
    rw [← Inertia.weakForm_conjugate hs (modeVector 0 m.1) u,
      weakForm_eq_sum_of_fourier_support hD u (modeVector 0 m.1) S hu, ← Finset.sum_coe_sort S]
    simp only [map_sum,map_mul,starRingEnd_self_apply, ← hz,
      Inertia.weakForm_conjugate hs, firstShellGram,mul_comm]
  rw [weakForm_eq_sum_of_fourier_support hD u u S hu, ← Finset.sum_coe_sort S]
  simp only [firstShellGramEnergy,hz,hrow]; rfl

/-- The least value of the first-shell matrix on the Euclidean unit sphere. -/
def firstShellGramFloor (D : Field) : ℝ :=
  sInf (firstShellGramEnergy D '' Metric.sphere (0 : EuclideanSpace ℂ firstPeriodicShellModes) 1)

theorem firstShellGramFloor_isLeast (D : Field) :
    IsLeast (firstShellGramEnergy D '' Metric.sphere (0 : EuclideanSpace ℂ firstPeriodicShellModes) 1)
      (firstShellGramFloor D) := by
  let l : Index := fun i => if i = 0 then 1 else 0
  let n : firstPeriodicShellModes := ⟨l,by decide +kernel⟩
  let z : EuclideanSpace ℂ firstPeriodicShellModes := EuclideanSpace.single n 1
  have hz : z ∈ Metric.sphere (0 : EuclideanSpace ℂ firstPeriodicShellModes) 1 := by
    simp only [Metric.mem_sphere,dist_zero_right,z,EuclideanSpace.single,PiLp.norm_single,norm_one]
  have hcompact := isCompact_sphere (0 : EuclideanSpace ℂ firstPeriodicShellModes) 1
  obtain ⟨v,hv,hmin⟩ := hcompact.exists_isMinOn ⟨z,hz⟩ (continuous_firstShellGramEnergy D).continuousOn
  have hleast : IsLeast
      (firstShellGramEnergy D '' Metric.sphere (0 : EuclideanSpace ℂ firstPeriodicShellModes) 1)
      (firstShellGramEnergy D v) := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hmin hw
  simpa only [firstShellGramFloor,hleast.csInf_eq] using hleast

theorem firstShellGramFloor_le_energy_mul_norm (D : Field) (z : EuclideanSpace ℂ firstPeriodicShellModes) :
    firstShellGramFloor D * ‖z‖^2 ≤ firstShellGramEnergy D z := by
  by_cases hz : z = 0
  · simp [hz,firstShellGramEnergy]
  have hnorm := norm_pos_iff.mpr hz
  let z₀ := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hz₀ : z₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ firstPeriodicShellModes) 1 := by
    dsimp only [z₀]
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm),inv_mul_cancel₀ hnorm.ne']
  have h := (firstShellGramFloor_isLeast D).2 ⟨z₀,hz₀,rfl⟩
  have he : z = (‖z‖ : ℂ) • z₀ := by
    dsimp only [z₀]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm.ne',Complex.ofReal_one,one_smul]
  calc
    _ ≤ ‖z‖^2*firstShellGramEnergy D z₀ := by
      simpa only [mul_comm (‖z‖^2) (firstShellGramFloor D)] using
        mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)
    _ = firstShellGramEnergy D z := by
      rw [← firstShellGramEnergy_smul, ← he]

/-- The least Gram value is a valid lower Rayleigh bound on every physical
first-shell vector. -/
theorem firstShellGramFloor_le_weakForm (D : Field) (hD : BoundedField D)
    (hs : ∀ x i j, D x i j = D x j i) (u : FormVector 0)
    (hu : ∀ n ∉ firstPeriodicShellModes, mFourierCoeff u.val n = 0) :
    firstShellGramFloor D * ‖u.val‖^2 ≤ (weakForm D u u).re := by
  let w : lowGraph 0 firstPeriodicShellModes :=
    ⟨(formGraphEquiv 0).symm u, (fourierGraphSupported_iff_mem_lowGraph _ _).mp hu⟩
  let z := lowMassCoordinates firstPeriodicShellModes w
  have hnorm : ‖z‖^2 = ‖u.val‖^2 := lowMassCoordinates_norm_sq _ w
  have hz (n : firstPeriodicShellModes) : z n = mFourierCoeff u.val n.1 :=
    lowMassCoordinates_apply _ w n
  have hq := firstShellGramFloor_le_energy_mul_norm D z
  rwa [hnorm, firstShellGramEnergy_eq_weakForm D hD hs u hu z hz] at hq

/-- The least Gram value is attained by an actual first-shell wave of
unit mass. -/
theorem firstShellGramFloor_attained (D : Field) (hD : BoundedField D)
    (hs : ∀ x i j, D x i j = D x j i) :
    ∃ u : FormVector 0, ‖u.val‖ = 1 ∧
      (∀ n ∉ firstPeriodicShellModes, mFourierCoeff u.val n = 0) ∧
      (weakForm D u u).re = firstShellGramFloor D := by
  obtain ⟨z,hz,hE⟩ := (firstShellGramFloor_isLeast D).1
  let u := formGraphEquiv 0 (lowMassChart firstPeriodicShellModes z).1
  have hcoeff (n : Index) :
      mFourierCoeff u.val n = if hn : n ∈ firstPeriodicShellModes then z ⟨n,hn⟩ else 0 :=
    lowMassChart_coeff _ z n
  have hu (n : Index) (hn : n ∉ firstPeriodicShellModes) : mFourierCoeff u.val n = 0 := by
    rw [hcoeff,dite_eq_right hn]
  have hnorm : ‖u.val‖ = 1 := (lowMassChart_norm _ z).trans (by
    rwa [Metric.mem_sphere,dist_zero_right] at hz)
  refine ⟨u,hnorm,hu,?_⟩
  rw [← firstShellGramEnergy_eq_weakForm D hD hs u hu z
    (fun n => by rw [hcoeff,dite_eq_left n.property])]
  exact hE

/-- The least unit-mass Rayleigh value is exactly the least real
eigenvalue of the six-by-six Hermitian Gram matrix. -/
theorem firstShellGramFloor_isLeast_spectrum (D : Field) (hs : ∀ x i j, D x i j = D x j i) :
    IsLeast (spectrum ℝ (firstShellGram D)) (firstShellGramFloor D) := by
  let G := firstShellGram D
  let T := G.toEuclideanLin.toContinuousLinearMap
  have hsym : T.toLinearMap.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (firstShellGram_isHermitian D hs)
  have hT := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym
  have henergy (z : EuclideanSpace ℂ firstPeriodicShellModes) :
      T.reApplyInnerSelf z = firstShellGramEnergy D z := by
    calc
      _ = (inner ℂ z (T z)).re := congrArg Complex.re (hsym z z)
      _ = _ := by rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]; rfl
  obtain ⟨z,hz,he⟩ := (firstShellGramFloor_isLeast D).1
  have hz₁ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  have hmin : IsMinOn T.reApplyInnerSelf (Metric.sphere 0 ‖z‖) z := by
    rw [isMinOn_iff,hz₁]
    intro w hw
    simp only [henergy,he]
    exact (firstShellGramFloor_isLeast D).2 ⟨w,hw,rfl⟩
  have hzeig := hT.eq_smul_self_of_isLocalExtrOn (Or.inl hmin.localize)
  have hev : Module.End.HasEigenvector G.toEuclideanLin (firstShellGramFloor D : ℂ) z := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change T z = (firstShellGramFloor D : ℂ) • z
      rw [ContinuousLinearMap.rayleighQuotient,henergy,he,hz₁,one_pow,div_one] at hzeig
      exact hzeig
    · exact norm_ne_zero_iff.mp (hz₁.trans_ne one_ne_zero)
  constructor
  · change firstShellGramFloor D ∈ spectrum ℝ G
    apply (spectrum.algebraMap_mem_iff ℂ).mp
    rw [← Matrix.spectrum_toLpLin 2]
    exact (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
  · intro r hr
    have hh := firstShellGram_isHermitian D hs
    rw [hh.spectrum_real_eq_range_eigenvalues] at hr
    obtain ⟨i,rfl⟩ := hr
    have h := firstShellGramFloor_le_energy_mul_norm D (hh.eigenvectorBasis i)
    rw [hh.eigenvectorBasis.orthonormal.1 i,one_pow,mul_one] at h
    exact h.trans_eq (hh.eigenvalues_eq i).symm

end PeriodicAcoustic
