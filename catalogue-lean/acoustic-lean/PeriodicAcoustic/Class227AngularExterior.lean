import PeriodicAcoustic.Class227WeakTurningWell
import PeriodicAcoustic.Class45ShiftedCirclePeriodicity
import Mathlib.Tactic

/-! Class 227's angular exterior estimate in the exact Fourier square
coordinates of its endpoint comparison. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class227

open Class35 Class37 Class38 Class41 Class69
open private circleCharacter circleCharacter_ae circleCharacter_coeff
  from PeriodicAcoustic.Class45ShiftedCirclePeriodicity

attribute [local instance] circleHaarMeasureSpace

private theorem complexNorm_character_sq (δ : ℝ) (hδ : δ^2 = 1)
    (z w : ℂ) (hw : ‖w‖^2 = 1) :
    ‖z+(δ : ℂ)*w*z‖^2 = 2*((1+δ*w.re)*‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hw ⊢
  linear_combination δ^2*(z.re*z.re+z.im*z.im)*hw + (z.re*z.re+z.im*z.im)*hδ

private theorem circleFourier_mass (f : LayeredCircleL2) :
    (∑' n : ℤ, ‖fourierCoeff f n‖^2) = ‖f‖^2 :=
  (tsum_sq_fourierCoeff f).trans (circleFourierLp_norm_sq_eq_integral f).symm

private theorem eq_of_nonneg_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 = b^2) : a = b := by
  have hp : (a-b)*(a+b) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hp with h | h <;> linarith

theorem circleAngularPair_fourier (δ : ℝ) (hδ : δ^2 = 1) (f : LayeredCircleL2) :
    (∫ t : UnitAddCircle, (1+δ*(fourier 1 t).re)*‖f t‖^2) =
      (1/2 : ℝ)*∑' n : ℤ, ‖fourierCoeff f n+(δ : ℂ)*fourierCoeff f (n-1)‖^2 := by
  let F := f+(δ : ℂ) • circleCharacter 1 f
  have hC (n : ℤ) : fourierCoeff F n = fourierCoeff f n+(δ : ℂ)*fourierCoeff f (n-1) := by
    rw [← fourierBasis_repr]
    simp only [F, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, fourierBasis_repr, circleCharacter_coeff]
  have hAE : (fun t : UnitAddCircle => ‖F t‖^2) =ᵐ[AddCircle.haarAddCircle]
      fun t => 2*((1+δ*(fourier 1 t).re)*‖f t‖^2) := by
    filter_upwards [Lp.coeFn_add f ((δ : ℂ) • circleCharacter 1 f),
      Lp.coeFn_smul (δ : ℂ) (circleCharacter 1 f), circleCharacter_ae 1 f] with t h1 h2 h3
    change ‖(f+(δ : ℂ) • circleCharacter 1 f : LayeredCircleL2) t‖^2 = _
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    have hNorm : ‖fourier 1 t‖^2 = 1 := by simp [fourier_apply]
    simpa only [mul_assoc] using complexNorm_character_sq δ hδ (f t) (fourier 1 t) hNorm
  have hSum := tsum_sq_fourierCoeff F
  simp only [hC] at hSum
  change (∫ t : UnitAddCircle, (1+δ*(fourier 1 t).re)*‖f t‖^2 ∂AddCircle.haarAddCircle) = _
  rw [hSum, integral_congr_ae hAE, integral_const_mul]
  ring

private theorem weightedMass_integrable (V : C(UnitAddCircle, ℝ)) (f : LayeredCircleL2) :
    Integrable (fun t : UnitAddCircle => V t*‖f t‖^2) :=
  ((Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).bdd_mul
    V.continuous.aestronglyMeasurable (.of_forall V.norm_coe_le_norm)

def cornerAngularSquare (x : ℤ) : ℝ := (2*(x : ℝ)+1)^2

theorem cornerAngularSquare_one_le (x : ℤ) : 1 ≤ cornerAngularSquare x := by
  unfold cornerAngularSquare
  have hInt : (1 : ℤ) ≤ 2*x+1 ∨ 2*x+1 ≤ -1 := by omega
  rcases hInt with h | h
  · have hx : (1 : ℝ) ≤ 2*(x : ℝ)+1 := by exact_mod_cast h
    nlinarith [sq_nonneg (2*(x : ℝ)+1-1)]
  · have hx : 2*(x : ℝ)+1 ≤ -1 := by exact_mod_cast h
    nlinarith [sq_nonneg (2*(x : ℝ)+1+1)]

theorem cornerAngularSquare_outer (x : ℤ) (hx : x < -5 ∨ 4 < x) :
    121 ≤ cornerAngularSquare x := by
  unfold cornerAngularSquare
  have hInt : 2*x+1 ≤ -11 ∨ 11 ≤ 2*x+1 := by omega
  rcases hInt with h | h
  · have hx' : 2*(x : ℝ)+1 ≤ -11 := by exact_mod_cast h
    nlinarith [sq_nonneg (2*(x : ℝ)+1+11)]
  · have hx' : (11 : ℝ) ≤ 2*(x : ℝ)+1 := by exact_mod_cast h
    nlinarith [sq_nonneg (2*(x : ℝ)+1-11)]

private theorem angularRow_extract_coeff (x z n : ℤ) (f : CellL2) :
    fourierCoeff (modalAxialExtract (mFourierBasis (d := Fin 2) ![x,z]) f) n =
      mFourierCoeff f (![n,x,z] : Index) := by
  rw [modalAxialExtract_coeff, modalAxialCoeff_eq, ← HilbertBasis.repr_apply_apply,
    mFourierBasis_repr]
  exact transverseSectorForcing_coeff n f (![n,x,z] : Index) rfl

/-- Restrict the physical weak three-dimensional state and its axial
momentum to one transverse Fourier row. -/
def physicalAngularRow {k : Phase} (x z : ℤ) (u : FormVector k) : ShiftedCircleGraph (k 0) := by
  let T := modalAxialExtract (mFourierBasis (d := Fin 2) ![x,z])
  refine ⟨(T u.val, T (u.grad 0)), (mem_shiftedCircleGraph_iff _ _).mpr ?_⟩
  intro n
  simp only [T, angularRow_extract_coeff, u.grad_coeff]
  rfl

theorem physicalAngularRow_value_coeff {k : Phase} (x z n : ℤ) (u : FormVector k) :
    fourierCoeff (shiftedCircleValue (k 0) (physicalAngularRow x z u)) n =
      mFourierCoeff u.val (![n,x,z] : Index) :=
  angularRow_extract_coeff x z n u.val

private def angularPairPotential (δ : ℝ) : C(UnitAddCircle, ℝ) :=
  ⟨fun t => 1+δ*(fourier 1 t).re, by fun_prop⟩

private theorem angularPotential_point_compare (m M δ : ℝ) (hm : 1 ≤ m) (hM : 121 ≤ M)
    (hδ : δ^2 = 1) (t : UnitAddCircle) :
    2+angularTurningPotential 120 (-δ) t ≤ 2*m+(M-m)*angularPairPotential δ t := by
  have hδabs : |δ| = 1 := by
    have hSq : |δ|^2 = (1 : ℝ)^2 := by rw [sq_abs, hδ, one_pow]
    exact eq_of_nonneg_of_sq_eq (abs_nonneg _) (by norm_num) hSq
  have hfNorm : ‖fourier 1 t‖ = 1 := by simp [fourier_apply]
  have hRe := (Complex.abs_re_le_norm (fourier 1 t)).trans_eq hfNorm
  have hδRe : |δ*(fourier 1 t).re| ≤ 1 := by rw [abs_mul, hδabs, one_mul]; exact hRe
  obtain ⟨hlo,hhi⟩ := abs_le.mp hδRe
  let w := 1+δ*(fourier 1 t).re
  have hw0 : 0 ≤ w := by dsimp only [w]; linarith
  have hw2 : w ≤ 2 := by dsimp only [w]; linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hw2)
  have h2 := mul_nonneg (sub_nonneg.mpr hM) hw0
  change 2+120*(1-(-δ)*(fourier 1 t).re) ≤ _
  rw [neg_mul, sub_neg_eq_add]
  change 2+120*w ≤ 2*m+(M-m)*w
  nlinarith only [h1, h2]

private theorem angularPotential_compare_integrals (m M δ : ℝ) (hm : 1 ≤ m) (hM : 121 ≤ M)
    (hδ : δ^2 = 1) (f : LayeredCircleL2) :
    2*‖f‖^2+(∫ t : UnitAddCircle, angularTurningPotential 120 (-δ) t*‖f t‖^2) ≤
      2*m*‖f‖^2+(M-m)*(∫ t : UnitAddCircle, angularPairPotential δ t*‖f t‖^2) := by
  let V := angularTurningPotential 120 (-δ)
  let W := angularPairPotential δ
  have hMassIntegrable : Integrable (fun t : UnitAddCircle => ‖f t‖^2) :=
    (Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hMassEq : (∫ t : UnitAddCircle, ‖f t‖^2) = ‖f‖^2 := by
    change (∫ t : UnitAddCircle, ‖f t‖^2 ∂AddCircle.haarAddCircle) = _
    exact (circleFourierLp_norm_sq_eq_integral f).symm
  let L (t : UnitAddCircle) := 2*‖f t‖^2+V t*‖f t‖^2
  let Q (t : UnitAddCircle) := 2*m*‖f t‖^2+(M-m)*(W t*‖f t‖^2)
  have hL : (∫ t, L t) = 2*‖f‖^2+(∫ t : UnitAddCircle, V t*‖f t‖^2) := by
    unfold L
    rw [integral_add (f := fun t => 2*‖f t‖^2) (g := fun t => V t*‖f t‖^2)
      (hMassIntegrable.const_mul 2) (weightedMass_integrable V f),
      integral_const_mul, hMassEq]
  have hQ : (∫ t, Q t) = 2*m*‖f‖^2+(M-m)*(∫ t : UnitAddCircle, W t*‖f t‖^2) := by
    unfold Q
    rw [integral_add (f := fun t => 2*m*‖f t‖^2) (g := fun t => (M-m)*(W t*‖f t‖^2))
      (hMassIntegrable.const_mul (2*m)) ((weightedMass_integrable W f).const_mul (M-m)),
      integral_const_mul, integral_const_mul, hMassEq]
  have hPoint (t : UnitAddCircle) : L t ≤ Q t := by
    have h := mul_le_mul_of_nonneg_right
      (angularPotential_point_compare m M δ hm hM hδ t) (sq_nonneg ‖f t‖)
    simpa only [L, Q, V, W, add_mul, mul_assoc] using h
  have hInt : (∫ t, L t) ≤ ∫ t, Q t := integral_mono (μ := volume)
    ((hMassIntegrable.const_mul 2).add (weightedMass_integrable V f))
    ((hMassIntegrable.const_mul (2*m)).add ((weightedMass_integrable W f).const_mul (M-m))) hPoint
  rw [hL, hQ] at hInt
  exact hInt

private theorem angularPotential_compare (m M δ : ℝ) (hm : 1 ≤ m) (hM : 121 ≤ M)
    (hδ : δ^2 = 1) (f : LayeredCircleL2) :
    2*‖f‖^2+(inner ℂ f
      (layeredCirclePotential (angularTurningPotential 120 (-δ))
        (angularTurningPotential 120 (-δ)).continuous f)).re ≤
      2*m*‖f‖^2+((M-m)/2)*(∑' n : ℤ, ‖fourierCoeff f n+(δ : ℂ)*fourierCoeff f (n-1)‖^2) := by
  rw [layeredCirclePotential_re_eq_integral]
  have hInt := angularPotential_compare_integrals m M δ hm hM hδ f
  change 2*‖f‖^2+(∫ t : UnitAddCircle, angularTurningPotential 120 (-δ) t*‖f t‖^2) ≤
    2*m*‖f‖^2+(M-m)*(∫ t : UnitAddCircle, (1+δ*(fourier 1 t).re)*‖f t‖^2) at hInt
  rw [circleAngularPair_fourier δ hδ] at hInt
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hInt

theorem circleKinetic_fourier (a : ℝ) (u : ShiftedCircleGraph 0) :
    (∑' n : ℤ, a*(n : ℝ)^2*‖fourierCoeff (shiftedCircleValue 0 u) n‖^2) =
      (a/(2*Real.pi)^2)*‖shiftedCircleMomentum 0 u‖^2 := by
  rw [← circleFourier_mass (shiftedCircleMomentum 0 u), ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [shiftedCircleMomentum_coeff, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  field_simp [Real.pi_ne_zero]

private theorem class227_sqrt_product : Real.sqrt (2/25)*Real.sqrt (120/2) = Real.sqrt 120/5 := by
  apply eq_of_nonneg_of_sq_eq (by positivity) (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/25),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 120/2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 120)]
  norm_num

/-- For an angular row outside the box, the uncut adjacent squares and
the positive axial floor yield the literal Class 227 exterior margin. -/
theorem angularExteriorRow_fourier_floor (x z : ℤ)
    (hout : (x < -5 ∨ 4 < x) ∨ (z < -5 ∨ 4 < z))
    (δ : ℝ) (hδ : δ^2 = 1) (u : ShiftedCircleGraph 0) :
    (2+Real.sqrt 120/5-1/50)*(∑' n : ℤ, ‖fourierCoeff (shiftedCircleValue 0 u) n‖^2) ≤
      (∑' n : ℤ, (2/25 : ℝ)*(n : ℝ)^2*‖fourierCoeff (shiftedCircleValue 0 u) n‖^2) +
      2*min (cornerAngularSquare x) (cornerAngularSquare z)*
        (∑' n : ℤ, ‖fourierCoeff (shiftedCircleValue 0 u) n‖^2) +
      (|cornerAngularSquare x-cornerAngularSquare z|/2)*
        (∑' n : ℤ, ‖fourierCoeff (shiftedCircleValue 0 u) n+
          (δ : ℂ)*fourierCoeff (shiftedCircleValue 0 u) (n-1)‖^2) := by
  let f := shiftedCircleValue 0 u
  let m := min (cornerAngularSquare x) (cornerAngularSquare z)
  let M := max (cornerAngularSquare x) (cornerAngularSquare z)
  have hm : 1 ≤ m := le_min (cornerAngularSquare_one_le x) (cornerAngularSquare_one_le z)
  have hM : 121 ≤ M := by
    rcases hout with hx | hz
    · exact (cornerAngularSquare_outer x hx).trans (le_max_left _ _)
    · exact (cornerAngularSquare_outer z hz).trans (le_max_right _ _)
  have hDiff : |cornerAngularSquare x-cornerAngularSquare z| = M-m := by
    unfold M m
    rcases le_total (cornerAngularSquare x) (cornerAngularSquare z) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hInt := angularPotential_compare m M δ hm hM hδ f
  have hNeg : (-δ)^2 = 1 := by simpa only [neg_sq] using hδ
  have hWell := complexTurningWell_shiftedCircleGraph_floor (2/25) 120 0 (-δ)
    (by norm_num) (by norm_num) hNeg u
  rw [class227_sqrt_product] at hWell
  change (Real.sqrt 120/5-(2/25)/4)*‖f‖^2 ≤ _ at hWell
  change _ * (∑' n : ℤ, ‖fourierCoeff f n‖^2) ≤
    (∑' n : ℤ, (2/25 : ℝ)*(n : ℝ)^2*‖fourierCoeff f n‖^2) +
      2*m*(∑' n : ℤ, ‖fourierCoeff f n‖^2) + _
  rw [show f = shiftedCircleValue 0 u from rfl, circleKinetic_fourier, circleFourier_mass, hDiff]
  linarith only [hWell, hInt]


end PeriodicAcoustic.Class227
