import PeriodicAcoustic.ComplexFourierRows
import PeriodicAcoustic.ResidualQuantitativeTruncation

/-! The physical finite-Fourier perturbation has a uniform scale-two
entry bound under the right momentum normalization. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class20

/-- Real semiclassical momentum in one coordinate. -/
def realSemiclassicalMomentum (h : ℝ) (r : Phase) (n : Index) (j : Fin 3) : ℝ :=
  h*(2*Real.pi*(n j : ℝ)+r j)

/-- The Class 20 order-one right weight at input momentum. -/
def momentumLambda (h : ℝ) (r : Phase) (n : Index) : ℝ :=
  Real.sqrt (1+∑ j, (realSemiclassicalMomentum h r n j)^2)

private theorem one_le_momentumLambda (h : ℝ) (r : Phase) (n : Index) :
    1 ≤ momentumLambda h r n := by
  unfold momentumLambda
  apply (Real.le_sqrt zero_le_one (by positivity)).mpr
  norm_num only [one_pow]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem abs_realSemiclassicalMomentum_le (h : ℝ) (r : Phase) (n : Index) (j : Fin 3) :
    |realSemiclassicalMomentum h r n j| ≤ momentumLambda h r n := by
  unfold momentumLambda
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs]
  have he : (realSemiclassicalMomentum h r n j)^2 ≤ ∑ i, (realSemiclassicalMomentum h r n i)^2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  linarith

/-- Real phase plus the order-one imaginary shift divided by h. -/
def semiclassicalPhase (h : ℝ) (r b : Phase) (j : Fin 3) : ℂ :=
  (r j : ℂ)+((b j/h : ℝ) : ℂ)*Complex.I

theorem semiclassical_complexMomentum_eq {h : ℝ} (hh : h ≠ 0)
    (r b : Phase) (n : Index) (j : Fin 3) :
    (h : ℂ)*complexMomentum (semiclassicalPhase h r b) n j =
      (realSemiclassicalMomentum h r n j : ℂ)+(b j : ℂ)*Complex.I := by
  simp only [complexMomentum,semiclassicalPhase,realSemiclassicalMomentum]
  push_cast
  have hh' := Complex.ofReal_ne_zero.mpr hh
  field_simp [hh']
  ring

/-- A finite Fourier hop changes each real component by no more than
its entry in the absolute shift sum. -/
def absoluteShiftSum (g : Index) : ℝ := ∑ j, |(g j : ℝ)|

private theorem abs_realSemiclassicalMomentum_out_le {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (r : Phase) (n m : Index) (j : Fin 3) :
    |realSemiclassicalMomentum h r n j| ≤
      momentumLambda h r m+2*Real.pi*absoluteShiftSum (n-m) := by
  have he : realSemiclassicalMomentum h r n j =
      realSemiclassicalMomentum h r m j+h*(2*Real.pi*((n-m) j : ℝ)) := by
    simp only [realSemiclassicalMomentum,Pi.sub_apply,Int.cast_sub]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (abs_realSemiclassicalMomentum_le h r m j) ?_)
  have hg : |((n-m) j : ℝ)| ≤ absoluteShiftSum (n-m) := by
    unfold absoluteShiftSum
    exact Finset.single_le_sum (f := fun i : Fin 3 => |((n-m) i : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  rw [abs_mul,abs_of_pos hh,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  calc
    _ ≤ 1*(2*Real.pi*|((n-m) j : ℝ)|) := mul_le_mul_of_nonneg_right hh₁ (by positivity)
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hg (by positivity)

/-- Exact physical perturbation entry after multiplying the pencil by
h squared and dividing the input by its momentum weight squared. -/
def normalizedPrincipalPerturbationEntry (A : TrigTensor) (h : ℝ) (r b : Phase)
    (n m : Index) : ℂ :=
  (h : ℂ)^2*A.complexBlochEntry (semiclassicalPhase h r b) n m/
    ((momentumLambda h r m)^2 : ℝ)

/-- Each finite-Fourier coupling has a scale-independent entry bound
with the actual Fourier coefficient entry sum. -/
theorem norm_normalizedPrincipalPerturbationEntry_le
    (A : TrigTensor) {h R : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hR : 0 ≤ R)
    (r b : Phase) (hb : ∀ j, |b j| ≤ R) (n m : Index) :
    ‖normalizedPrincipalPerturbationEntry A h r b n m‖ ≤
      ((1+R+2*Real.pi*absoluteShiftSum (n-m))*(1+R))*A.fourierCoefficientEntrySum (n-m) := by
  let Λ := momentumLambda h r m
  let K := 2*Real.pi*absoluteShiftSum (n-m)
  have hΛ : 1 ≤ Λ := one_le_momentumLambda h r m
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hK : 0 ≤ K := by
    dsimp [K,absoluteShiftSum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let p (q : Index) (j : Fin 3) := (h : ℂ)*complexMomentum (semiclassicalPhase h r b) q j
  have hImag (j : Fin 3) : ‖(b j : ℂ)*Complex.I‖ ≤ R := by
    simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using hb j
  have hNorm (q : Index) (j : Fin 3) : ‖p q j‖ ≤ |realSemiclassicalMomentum h r q j|+R := by
    have hp : p q j = (realSemiclassicalMomentum h r q j : ℂ)+(b j : ℂ)*Complex.I :=
      semiclassical_complexMomentum_eq hh.ne' r b q j
    rw [hp]
    have he := add_le_add_right (hImag j) ‖(realSemiclassicalMomentum h r q j : ℂ)‖
    exact (norm_add_le _ _).trans (by simpa only [Complex.norm_real,Real.norm_eq_abs] using he)
  have hIn (j : Fin 3) : ‖p m j‖ ≤ (1+R)*Λ := by
    have hh' := mul_le_mul_of_nonneg_left hΛ hR
    have hAbs : |realSemiclassicalMomentum h r m j| ≤ Λ := abs_realSemiclassicalMomentum_le h r m j
    linarith only [hNorm m j,hAbs,hh']
  have hOut (j : Fin 3) : ‖p n j‖ ≤ (1+R+K)*Λ := by
    have hh' := mul_le_mul_of_nonneg_left hΛ (add_nonneg hR hK)
    have hAbs : |realSemiclassicalMomentum h r n j| ≤ Λ+K :=
      abs_realSemiclassicalMomentum_out_le hh hh₁ r n m j
    linarith only [hNorm n j,hAbs,hh']
  have hEntry : (h : ℂ)^2*A.complexBlochEntry (semiclassicalPhase h r b) n m =
      ∑ i, ∑ j, p n i*A.coefficient (n-m) i j*p m j := by
    unfold TrigTensor.complexBlochEntry
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [p]
    ring
  unfold normalizedPrincipalPerturbationEntry
  rw [hEntry,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖∑ i, ∑ j, p n i*A.coefficient (n-m) i j*p m j‖/Λ^2 ≤
    ((1+R+K)*(1+R))*A.fourierCoefficientEntrySum (n-m)
  rw [div_le_iff₀ (sq_pos_of_pos hΛ₀),TrigTensor.fourierCoefficientEntrySum,Finset.mul_sum,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ((1+R+K)*Λ)*‖A.coefficient (n-m) i j‖*((1+R)*Λ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hOut i) (norm_nonneg _)) (hIn j)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end PeriodicAcoustic.Class20
