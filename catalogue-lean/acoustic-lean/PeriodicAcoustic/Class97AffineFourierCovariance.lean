import PeriodicAcoustic.Class97HullNoReflection
import PeriodicAcoustic.Class97ReflectionDenominators
import PeriodicAcoustic.Class35AxialSectors
import PeriodicAcoustic.Class39RepetitionFourier
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact affine covariance of all finite Fourier coefficients in the
original lattice and real lift coordinates. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class97

open Class31
open private evalTerms evalTerm from PeriodicAcoustic.Class31OpticalFourier
open private coeff_add_continuous from PeriodicAcoustic.Class35AxialSectors
open private integral_mFourier_eq from PeriodicAcoustic.Class39RepetitionFourier

attribute [local instance] circleHaarMeasureSpace

private def indexReal (n : Index) : Fin 3 → ℝ := fun i => n i

private theorem mFourier_lift_eq_exp (n : Index) (x : Fin 3 → ℝ) :
    mFourier n (class97HullCell x) =
      Complex.exp (2 * Real.pi * Complex.I * ((indexReal n ⬝ᵥ x : ℝ) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, class97HullCell, fourier_coe_apply, Complex.ofReal_one,
    div_one, dotProduct, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  simp only [indexReal, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

private theorem dual_matrix_index_cast (T : HullMatrix) (n : Index) :
    indexReal n ᵥ* class97HullSpatialLinear T = indexReal (T *ᵥ n) := by
  funext i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, class97HullSpatialLinear, Matrix.map_apply,
    Matrix.transpose_apply, indexReal, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The spatial transpose action on Bloch characters is the integral
matrix action T on Fourier labels. The affine shift contributes a unit
complex coefficient depending only on the original label. -/
theorem mFourier_class97_affineLift (T : HullMatrix) (b x : Fin 3 → ℝ) (n : Index) :
    mFourier n (class97HullCell (class97HullSpatialLift T b x)) =
      mFourier (T *ᵥ n) (class97HullCell x) * mFourier n (class97HullCell b) := by
  rw [mFourier_lift_eq_exp, mFourier_lift_eq_exp, mFourier_lift_eq_exp, ← Complex.exp_add]
  congr 1
  rw [show class97HullSpatialLift T b x = class97HullSpatialLinear T *ᵥ x + b from rfl,
    dotProduct_add, Matrix.dotProduct_mulVec, dual_matrix_index_cast, Complex.ofReal_add]
  ring

private theorem coeff_smul_character (c : ℂ) (n m : Index) :
    mFourierCoeff (fun x => c * mFourier n x) m = if n = m then c else 0 := by
  have he (x : Cell) : mFourier (-m) x • (c * mFourier n x) = c * mFourier (n-m) x := by
    rw [sub_eq_add_neg, mFourier_add]
    simp only [smul_eq_mul]
    ring
  unfold mFourierCoeff
  simp_rw [he]
  rw [integral_const_mul, integral_mFourier_eq]
  by_cases h : n = m <;> simp [h, sub_eq_zero]

private theorem evalTerms_continuous (L : List OpticalFourierTerm) :
    Continuous (fun x => evalTerms x L) :=
  (FiniteComplexFourier.smooth ⟨L, fun _ => rfl⟩).continuous

private def affineTerm (T : HullMatrix) (b : Fin 3 → ℝ) (t : OpticalFourierTerm) : OpticalFourierTerm :=
  (T *ᵥ t.1, mFourier t.1 (class97HullCell b) * t.2)

private theorem affine_evalTerms (T : HullMatrix) (b x : Fin 3 → ℝ) (L : List OpticalFourierTerm) :
    evalTerms (class97HullCell (class97HullSpatialLift T b x)) L =
      evalTerms (class97HullCell x) (L.map (affineTerm T b)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change evalTerm _ a + evalTerms _ L = evalTerm _ (affineTerm T b a) + evalTerms _ (L.map _)
    rw [ih]
    simp only [evalTerm, mFourier_class97_affineLift, affineTerm]
    ring

private theorem mulVec_injective_of_inverse (S T : HullMatrix) (hInv : S * T = 1) :
    Function.Injective (fun v : Index => T *ᵥ v) := by
  intro a b h
  have h' := congrArg (fun v : Index => S *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec] using h'

private theorem coeff_affine_evalTerms (S T : HullMatrix) (b : Fin 3 → ℝ) (hInv : S * T = 1)
    (L : List OpticalFourierTerm) (n : Index) :
    mFourierCoeff (fun x => evalTerms x (L.map (affineTerm T b))) (T *ᵥ n) =
      mFourier n (class97HullCell b) * mFourierCoeff (fun x => evalTerms x L) n := by
  have hinj := mulVec_injective_of_inverse S T hInv
  induction L with
  | nil =>
    simp [evalTerms, mFourierCoeff]
  | cons a L ih =>
    change mFourierCoeff (fun x => evalTerm x (affineTerm T b a) + evalTerms x (L.map _)) _ =
      _ * mFourierCoeff (fun x => evalTerm x a + evalTerms x L) _
    have hcont (t : OpticalFourierTerm) : Continuous (fun x => evalTerm x t) :=
      continuous_const.mul (mFourier t.1).continuous
    rw [coeff_add_continuous _ _ (hcont _) (evalTerms_continuous _),
      coeff_add_continuous _ _ (hcont _) (evalTerms_continuous _), ih]
    simp only [evalTerm, affineTerm, coeff_smul_character]
    by_cases he : a.1 = n
    · simp [he, mul_add]
    · have he' : T *ᵥ a.1 ≠ T *ᵥ n := fun h => he (hinj h)
      simp [he, he']

/-- The finite Fourier coefficient transformation under a lattice affine
change uses the full normalized physical Fourier coefficient. -/
theorem mFourierCoeff_class97_affineLift (f g : Cell → ℂ) (hf : FiniteComplexFourier f)
    (S T : HullMatrix) (hInv : S * T = 1) (b : Fin 3 → ℝ)
    (hCov : ∀ x : Fin 3 → ℝ, g (class97HullCell x) =
      f (class97HullCell (class97HullSpatialLift T b x))) (n : Index) :
    mFourierCoeff g (T *ᵥ n) = mFourier n (class97HullCell b) * mFourierCoeff f n := by
  obtain ⟨L, hL⟩ := hf
  have hs : Function.Surjective class97HullCell := torusProjection_quotient.surjective
  have hg : g = fun x => evalTerms x (L.map (affineTerm T b)) := by
    funext x
    obtain ⟨y, rfl⟩ := hs x
    rw [hCov, hL, affine_evalTerms]
  rw [hg, show f = _ from funext hL]
  exact coeff_affine_evalTerms S T b hInv L n


/-- Exact Fourier coefficient matrix of a physical torus tensor. -/
def class97TensorCoeff (A : HullCircleTensor) (n : Index) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => mFourierCoeff (fun x : Cell => (A x i j : ℂ)) n

private theorem coeff_const_mul (f : Cell → ℂ) (c : ℂ) (n : Index) :
    mFourierCoeff (fun x => c * f x) n = c * mFourierCoeff f n := by
  unfold mFourierCoeff
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [smul_eq_mul]
  ring

private theorem coeff_sum_cont {ι : Type*} (V : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ V, Continuous (f i)) (n : Index) :
    mFourierCoeff (fun x => ∑ i ∈ V, f i x) n =
      ∑ i ∈ V, mFourierCoeff (f i) n := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [mFourierCoeff]
  | @insert a V ha ih =>
    simp only [Finset.sum_insert ha]
    rw [coeff_add_continuous _ _ (hf a (Finset.mem_insert_self _ _))
      (continuous_finsetSum _ (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem coeff_matrix_congruence (A : HullCircleTensor)
    (hA : ∀ i j, Continuous (fun x : Cell => (A x i j : ℂ)))
    (L : Matrix (Fin 3) (Fin 3) ℝ) (n : Index) (i j : Fin 3) :
    mFourierCoeff (fun x : Cell => ((L * A x * Lᵀ) i j : ℂ)) n =
      (L.map Complex.ofRealHom * class97TensorCoeff A n * (L.map Complex.ofRealHom)ᵀ) i j := by
  let Z := L.map Complex.ofRealHom
  let f (k l : Fin 3) (x : Cell) : ℂ := (Z i l * Z j k) * (A x l k : ℂ)
  have hf (k l : Fin 3) : Continuous (f k l) := continuous_const.mul (hA l k)
  have he (x : Cell) : ((L * A x * Lᵀ) i j : ℂ) = ∑ k, ∑ l, f k l x := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [f, Z, Matrix.map_apply]
    change (L i l : ℂ) * (A x l k : ℂ) * (L j k : ℂ) =
      (L i l : ℂ) * (L j k : ℂ) * (A x l k : ℂ)
    ring
  simp_rw [he]
  rw [coeff_sum_cont _ _ (fun k _ => continuous_finsetSum _ (fun l _ => hf k l))]
  simp_rw [coeff_sum_cont _ _ (fun l _ => hf _ l), f, coeff_const_mul]
  change _ = (Z * class97TensorCoeff A n * Zᵀ) i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, class97TensorCoeff]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Under affine tensor congruence the shifted Fourier coefficient is
related by the same congruence, with the exact translation character. -/
theorem class97_affineTensor_fourier_congruence
    (A : HullCircleTensor) (hFinite : ∀ i j, FiniteComplexFourier (fun x : Cell => (A x i j : ℂ)))
    (S T : HullMatrix) (hInv : S * T = 1) (b : Fin 3 → ℝ)
    (hCov : ∀ x, A (class97HullCell (class97HullSpatialLift T b x)) =
      class97HullSpatialLinear T * A (class97HullCell x) * (class97HullSpatialLinear T)ᵀ) (n : Index) :
    let Z := (class97HullSpatialLinear T).map Complex.ofRealHom
    Z * class97TensorCoeff A (T *ᵥ n) * Zᵀ =
      mFourier n (class97HullCell b) • class97TensorCoeff A n := by
  intro Z
  let L := class97HullSpatialLinear T
  ext i j
  rw [← coeff_matrix_congruence A (fun k l => (hFinite k l).smooth.continuous) L (T *ᵥ n) i j]
  exact mFourierCoeff_class97_affineLift (fun x => (A x i j : ℂ))
    (fun x => ((L * A x * Lᵀ) i j : ℂ)) (hFinite i j) S T hInv b
    (fun x => congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => (M i j : ℂ)) (hCov x).symm) n

private theorem complexSpatial_leftInverse (S T : HullMatrix) (hInv : S * T = 1) :
    (class97HullSpatialLinear S).map Complex.ofRealHom *
      (class97HullSpatialLinear T).map Complex.ofRealHom = 1 := by
  have hi : Sᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, (mul_eq_one_comm.mp hInv), Matrix.transpose_one]
  have hk : class97HullSpatialLinear S * class97HullSpatialLinear T = 1 := by
    change Sᵀ.map (Int.castRingHom ℝ) * Tᵀ.map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, hi, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]
  have hc := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.map Complex.ofRealHom) hk
  simpa only [Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] using hc

/-- The genuine Fourier support is preserved, including coefficients that
could cancel in a nonminimal finite expansion. -/
theorem class97_affineTensor_support_iff
    (A : HullCircleTensor) (hFinite : ∀ i j, FiniteComplexFourier (fun x : Cell => (A x i j : ℂ)))
    (S T : HullMatrix) (hInv : S * T = 1) (b : Fin 3 → ℝ)
    (hCov : ∀ x, A (class97HullCell (class97HullSpatialLift T b x)) =
      class97HullSpatialLinear T * A (class97HullCell x) * (class97HullSpatialLinear T)ᵀ) (n : Index) :
    class97TensorCoeff A (T *ᵥ n) ≠ 0 ↔ class97TensorCoeff A n ≠ 0 := by
  let Z := (class97HullSpatialLinear T).map Complex.ofRealHom
  let W := (class97HullSpatialLinear S).map Complex.ofRealHom
  have hWZ : W * Z = 1 := complexSpatial_leftInverse S T hInv
  have hZW : Zᵀ * Wᵀ = 1 := by
    rw [← Matrix.transpose_mul, hWZ, Matrix.transpose_one]
  have hF := class97_affineTensor_fourier_congruence A hFinite S T hInv b hCov n
  change Z * class97TensorCoeff A (T *ᵥ n) * Zᵀ =
    mFourier n (class97HullCell b) • class97TensorCoeff A n at hF
  have hPhase : mFourier n (class97HullCell b) ≠ 0 := by rw [mFourier_lift_eq_exp]; exact Complex.exp_ne_zero _
  constructor
  · intro hN hZ
    rw [hZ, smul_zero] at hF
    apply hN
    calc
      _ = (W * Z) * class97TensorCoeff A (T *ᵥ n) * (Zᵀ * Wᵀ) := by
        rw [hWZ, hZW, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Z * class97TensorCoeff A (T *ᵥ n) * Zᵀ) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hF, Matrix.mul_zero, Matrix.zero_mul]
  · intro hN hZ
    rw [hZ, Matrix.mul_zero, Matrix.zero_mul] at hF
    exact hN ((smul_eq_zero.mp hF.symm).resolve_left hPhase)


/-- The real span of Fourier indices carries the same lattice-label map. -/
def class97RealLabelEquiv (S T : HullMatrix) (hInv : S * T = 1) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := by
  have hM (U V : HullMatrix) (h : U * V = 1) :
      U.map (Int.castRingHom ℝ) * V.map (Int.castRingHom ℝ) = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]
  exact Matrix.toLin'OfInv (hM S T hInv) (hM T S (mul_eq_one_comm.mp hInv))

theorem class97RealLabelEquiv_at_integer (S T : HullMatrix) (hInv : S * T = 1) (n : Index) :
    class97RealLabelEquiv S T hInv (fun i => (n i : ℝ)) = fun i => ((T *ᵥ n) i : ℝ) := by
  change T.map (Int.castRingHom ℝ) *ᵥ (fun i => (n i : ℝ)) = _
  funext i
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Matrix.map_apply, Int.cast_mul, Int.coe_castRingHom]

/-- Nonzero matrix Fourier coefficients in the real label space. -/
def class97RealTensorSupport (A : HullCircleTensor) : Set (Fin 3 → ℝ) :=
  (fun n : Index => fun i => (n i : ℝ)) '' {n | class97TensorCoeff A n ≠ 0}

/-- The affine reflection permutes the exact support before taking its
convex hull. -/
theorem class97_affineTensor_support_image
    (A : HullCircleTensor) (hFinite : ∀ i j, FiniteComplexFourier (fun x : Cell => (A x i j : ℂ)))
    (S T : HullMatrix) (hInv : S * T = 1) (b : Fin 3 → ℝ)
    (hCov : ∀ x, A (class97HullCell (class97HullSpatialLift T b x)) =
      class97HullSpatialLinear T * A (class97HullCell x) * (class97HullSpatialLinear T)ᵀ) :
    class97RealLabelEquiv S T hInv '' class97RealTensorSupport A = class97RealTensorSupport A := by
  have hs (n : Index) := class97_affineTensor_support_iff A hFinite S T hInv b hCov n
  ext x
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨T *ᵥ n, (hs n).2 hn, (class97RealLabelEquiv_at_integer S T hInv n).symm⟩
  · rintro ⟨n, hn, rfl⟩
    let m := S *ᵥ n
    have hmn : T *ᵥ m = n := by
      rw [show m = S *ᵥ n from rfl, Matrix.mulVec_mulVec, (mul_eq_one_comm.mp hInv), Matrix.one_mulVec]
    have hm : class97TensorCoeff A m ≠ 0 := (hs m).1 (hmn.symm ▸ hn)
    exact ⟨fun i => (m i : ℝ), ⟨m, hm, rfl⟩, by rw [class97RealLabelEquiv_at_integer, hmn]⟩

end PeriodicAcoustic.Class97
