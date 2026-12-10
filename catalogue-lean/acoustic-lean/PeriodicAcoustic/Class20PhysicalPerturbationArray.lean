import PeriodicAcoustic.Class20PhysicalPerturbationEntries
import PeriodicAcoustic.Class20BoundedFourierArray

/-! The normalized finite physical perturbation and fixed-energy
contribution are bounded on the actual Fourier coefficient space. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class20

/-- The finite Fourier support including zero and the negatives. -/
def physicalPerturbationShifts (A : TrigTensor) : Finset Index :=
  insert 0 (A.frequencies ∪ A.frequencies.image fun g => -g)

theorem physicalPerturbationEntrySum_eq_zero_of_not_mem (A : TrigTensor) {g : Index}
    (hg : g ∉ physicalPerturbationShifts A) :
    A.fourierCoefficientEntrySum g = 0 := by
  have hg₀ : g ≠ 0 := fun h => hg (h ▸ Finset.mem_insert_self _ _)
  have hPlus : g ∉ A.frequencies := fun h => hg
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hMinus : -g ∉ A.frequencies := fun h => hg
    (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-g,h,neg_neg g⟩)))
  simp only [TrigTensor.fourierCoefficientEntrySum,A.coefficient_eq_zero_of_outside g _ _ hg₀ hPlus hMinus,
    norm_zero,Finset.sum_const_zero]

/-- The fixed-energy term on the right-normalized physical diagonal. -/
def normalizedEnergyEntry (E h : ℝ) (r : Phase) (n : Index) : ℂ :=
  ((h^2*E/(momentumLambda h r n)^2 : ℝ) : ℂ)

theorem norm_normalizedEnergyEntry_le (E h : ℝ) (r : Phase) (n : Index) :
    ‖normalizedEnergyEntry E h r n‖ ≤ h^2*|E| := by
  have hΛ : 1 ≤ momentumLambda h r n := by
    unfold momentumLambda
    apply (Real.le_sqrt zero_le_one (by positivity)).mpr
    norm_num only [one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hΛ₂ : 1 ≤ (momentumLambda h r n)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hΛ 2
  rw [normalizedEnergyEntry,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg h),abs_of_nonneg (sq_nonneg (momentumLambda h r n))]
  exact div_le_self (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hΛ₂

/-- Shift coefficients of the h squared physical perturbation with the
fixed-energy contribution. -/
def normalizedPhysicalPerturbationWithEnergy (A : TrigTensor) (E h : ℝ) (r b : Phase)
    (n g : Index) : ℂ :=
  normalizedPrincipalPerturbationEntry A h r b n (n-g)-
    if g = 0 then normalizedEnergyEntry E h r n else 0

/-- The corresponding entrywise nonnegative envelope has finite
support independent of h and of the real phase. -/
def physicalPerturbationEnvelope (A : TrigTensor) (E h R : ℝ) (g : Index) : ℝ :=
  ((1+R+2*Real.pi*absoluteShiftSum g)*(1+R))*A.fourierCoefficientEntrySum g+
    if g = 0 then h^2*|E| else 0

theorem physicalPerturbationEnvelope_nonneg (A : TrigTensor) (E h : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (g : Index) : 0 ≤ physicalPerturbationEnvelope A E h R g := by
  have hG : 0 ≤ absoluteShiftSum g := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : 0 ≤ A.fourierCoefficientEntrySum g := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  unfold physicalPerturbationEnvelope
  split <;> positivity

theorem norm_normalizedPhysicalPerturbationWithEnergy_le
    (A : TrigTensor) (E : ℝ) {h R : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hR : 0 ≤ R)
    (r b : Phase) (hb : ∀ j, |b j| ≤ R) (n g : Index) :
    ‖normalizedPhysicalPerturbationWithEnergy A E h r b n g‖ ≤ physicalPerturbationEnvelope A E h R g := by
  have hEntry := norm_normalizedPrincipalPerturbationEntry_le A hh hh₁ hR r b hb n (n-g)
  rw [sub_sub_cancel] at hEntry
  unfold normalizedPhysicalPerturbationWithEnergy physicalPerturbationEnvelope
  exact (norm_sub_le _ _).trans (add_le_add hEntry (by
    by_cases hg : g = 0
    · simpa only [ite_eq_left hg] using norm_normalizedEnergyEntry_le E h r n
    · simp only [ite_eq_right hg,norm_zero,le_refl]))

/-- Fourier perturbation plus energy is bounded after every capped
exponential localization weight, with a finite uniform shift envelope. -/
theorem summable_weightedPhysicalPerturbationWithEnergy (A : TrigTensor) (E : ℝ)
    {h R w : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hR : 0 ≤ R) (hw : 0 ≤ w)
    (r b : Phase) (hb : ∀ j, |b j| ≤ R) (S : Set Index) (cap : ℝ) :
    ∃ T : Index → (FourierCoefficients Index →L[ℂ] FourierCoefficients Index),
      Summable T ∧ ‖∑' g, T g‖ ≤
        ∑ g ∈ physicalPerturbationShifts A, Real.exp (w*‖g‖)*physicalPerturbationEnvelope A E h R g ∧
      ∀ g (f : FourierCoefficients Index) n, T g f n =
        ((cappedDistanceWeight S w cap n/cappedDistanceWeight S w cap (n-g) : ℝ) : ℂ)*
          normalizedPhysicalPerturbationWithEnergy A E h r b n g*f (n-g) := by
  let M := physicalPerturbationEnvelope A E h R
  let M' (g : Index) := Real.exp (w*‖g‖)*M g
  let X := normalizedPhysicalPerturbationWithEnergy A E h r b
  have hM (g : Index) : 0 ≤ M g := physicalPerturbationEnvelope_nonneg A E h hR g
  have hX (n g : Index) : ‖X n g‖ ≤ M g :=
    norm_normalizedPhysicalPerturbationWithEnergy_le A E hh hh₁ hR r b hb n g
  have hZ (g : Index) (hg : g ∉ physicalPerturbationShifts A) : M' g = 0 := by
    have hg₀ : g ≠ 0 := fun h => hg (h ▸ Finset.mem_insert_self _ _)
    simp only [M',M,physicalPerturbationEnvelope,physicalPerturbationEntrySum_eq_zero_of_not_mem A hg,
      ite_eq_right hg₀,mul_zero,add_zero]
  have hSum : Summable M' := summable_of_ne_finset_zero hZ
  let Y (n g : Index) := ((cappedDistanceWeight S w cap n/cappedDistanceWeight S w cap (n-g) : ℝ) : ℂ)*X n g
  have hM' (g : Index) : 0 ≤ M' g := mul_nonneg (Real.exp_pos _).le (hM g)
  have hY (n g : Index) : ‖Y n g‖ ≤ M' g := by
    have he := norm_weightedFourierEntry_le S hw cap n (n-g) (X n g)
    rw [dist_eq_norm,sub_sub_cancel] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hX n g) (Real.exp_pos _).le)
  let T (g : Index) := boundedFourierShift g (fun n => Y n g) (M' g) (hM' g) (fun n => hY n g)
  obtain ⟨hS,hNorm⟩ := summable_fourierShiftArray Y M' hM' hY hSum
  refine ⟨T,hS,?_, fun g f n => boundedFourierShift_apply _ _ _ _ _ _ _⟩
  have hEq : (∑' g : Index, M' g) = ∑ g ∈ physicalPerturbationShifts A, M' g :=
    tsum_eq_sum hZ
  exact hNorm.trans_eq hEq

end PeriodicAcoustic.Class20
