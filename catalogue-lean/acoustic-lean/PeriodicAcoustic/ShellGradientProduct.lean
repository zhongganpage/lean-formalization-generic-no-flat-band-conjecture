import PeriodicAcoustic.ResidualPolynomialSupport
import PeriodicAcoustic.AxialResistanceFibre

/-! A finite support obstruction to pointwise bilinear orthogonality of
two Bloch gradients, with both gradients expressed in the unit-cell gauge. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A finite double Fourier sum with mode label given by the sum of the
two input labels. -/
def pairedFourierPolynomial (S T : Finset Index) (c : Index → Index → ℂ) : CellL2 :=
  ∑ n ∈ S, ∑ m ∈ T, c n m • mFourierBasis (n+m)

theorem pairedFourierPolynomial_coeff (S T : Finset Index) (c : Index → Index → ℂ)
    (r : Index) :
    mFourierCoeff (pairedFourierPolynomial S T c) r =
      ∑ n ∈ S, ∑ m ∈ T, if r = n + m then c n m else 0 := by
  rw [← coefficientCLM_apply]
  simp only [pairedFourierPolynomial,map_sum,map_smul,coefficientCLM_apply,smul_eq_mul,
    ← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply,mul_ite,mul_one,mul_zero]

private theorem fourierBasis_smul_ae (n : Index) (a : ℂ) :
    ∀ᵐ x ∂(volume : Measure Cell), (a • mFourierBasis n : CellL2) x = a * mFourier n x := by
  filter_upwards [Lp.coeFn_smul a (mFourierBasis (d := Fin 3) n),coeFn_mFourierLp 2 n]
    with x hx hχ
  rw [hx]
  simpa only [Pi.smul_apply,smul_eq_mul,coe_mFourierBasis] using
    congrArg (fun z : ℂ => a*z) hχ

theorem pairedFourierPolynomial_ae (S T : Finset Index) (c : Index → Index → ℂ) :
    ∀ᵐ x ∂(volume : Measure Cell),
      pairedFourierPolynomial S T c x =
        ∑ n ∈ S, ∑ m ∈ T, c n m * mFourier (n+m) x := by
  have hinner (n : Index) : ∀ᵐ x ∂(volume : Measure Cell),
      (∑ m ∈ T, (c n m • mFourierBasis (n+m) : CellL2)) x =
        ∑ m ∈ T, c n m * mFourier (n+m) x := by
    filter_upwards [Lp.coeFn_finsetSum T (fun m => (c n m • mFourierBasis (n+m) : CellL2)),
      ae_all_iff.mpr fun m => fourierBasis_smul_ae (n+m) (c n m)] with x hx hterm
    simp only [hx,Finset.sum_apply,hterm]
  filter_upwards [Lp.coeFn_finsetSum S (fun n => ∑ m ∈ T,
    (c n m • mFourierBasis (n+m) : CellL2)),ae_all_iff.mpr hinner] with x hx hn
  simp only [pairedFourierPolynomial,hx,Finset.sum_apply,hn]

/-- Two nonempty finite lattice supports have a sum attained by just one
pair. An integral height selecting unique maxima on both supports supplies it. -/
theorem exists_unique_pair_sum (S T : Finset Index) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ n ∈ S, ∃ m ∈ T, ∀ i ∈ S, ∀ j ∈ T, i+j = n+m → i = n ∧ j = m := by
  classical
  obtain ⟨height,hinj⟩ := ResidualPolynomialSupport.exists_injective_additive_height (S ∪ T)
  obtain ⟨n,hn,hnmax⟩ := S.exists_max_image height hS
  obtain ⟨m,hm,hmmax⟩ := T.exists_max_image height hT
  refine ⟨n,hn,m,hm,fun i hi j hj hs => ?_⟩
  have h := congrArg height hs
  simp only [map_add] at h
  have h₁ := hnmax i hi
  have h₂ := hmmax j hj
  exact ⟨hinj (Finset.mem_union_left T hi) (Finset.mem_union_left T hn) (by omega),
    hinj (Finset.mem_union_right S hj) (Finset.mem_union_right S hm) (by omega)⟩

theorem pairedFourierPolynomial_coeff_unique (S T : Finset Index) (c : Index → Index → ℂ)
    {n m : Index} (hn : n ∈ S) (hm : m ∈ T)
    (hunique : ∀ i ∈ S, ∀ j ∈ T, i+j = n+m → i = n ∧ j = m) :
    mFourierCoeff (pairedFourierPolynomial S T c) (n+m) = c n m := by
  rw [pairedFourierPolynomial_coeff,Finset.sum_eq_single_of_mem n hn]
  · rw [Finset.sum_eq_single_of_mem m hm,ite_eq_left rfl]
    intro j hj hjm
    exact ite_eq_right (fun he => hjm (hunique n hn j hj he.symm).2)
  · intro i hi hin
    exact Finset.sum_eq_zero fun j hj =>
      ite_eq_right (fun he => hin (hunique i hi j hj he.symm).1)

private theorem finite_fourier_expansion_ae (f : CellL2) (S : Finset Index)
    (hf : ∀ n ∉ S, mFourierCoeff f n = 0) :
    ∀ᵐ x ∂(volume : Measure Cell), f x = ∑ n ∈ S, mFourierCoeff f n * mFourier n x := by
  have he : f = fourierPolynomial S (mFourierCoeff f) := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    rw [mFourierBasis_repr,mFourierBasis_repr,fourierCoeff_polynomial]
    by_cases hn : n ∈ S <;> simp [hn,hf]
  have h := AxialResistance.polynomial_ae S (mFourierCoeff f)
  rw [← he] at h
  exact h

/-- With finite support of the Bloch value, the shifted gradient component
has exactly the corresponding momentum-weighted Fourier expansion. -/
theorem shiftedGradient_finite_fourier_ae {k : Phase} (u : FormVector k)
    (S : Finset Index) (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0) (i : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell), u.grad i x =
      ∑ n ∈ S, ((momentum k n i : ℂ) * mFourierCoeff u.val n) * mFourier n x := by
  have h := finite_fourier_expansion_ae (u.grad i) S (fun n hn => by
    rw [u.grad_coeff,hS n hn,mul_zero])
  simpa only [u.grad_coeff] using h

/-- The Fourier coefficient contributed by a pair of input modes to the
bilinear product of two shifted gradients. -/
def shiftedGradientDotCoefficient {k l : Phase} (u : FormVector k) (v : FormVector l)
    (n m : Index) : ℂ :=
  ((∑ i, momentum k n i * momentum l m i : ℝ) : ℂ) *
    mFourierCoeff u.val n * mFourierCoeff v.val m

theorem shiftedGradientDot_pairedFourierPolynomial_ae {k l : Phase}
    (u : FormVector k) (v : FormVector l) (S T : Finset Index)
    (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0) (hT : ∀ m ∉ T, mFourierCoeff v.val m = 0) :
    ∀ᵐ x ∂(volume : Measure Cell),
      pairedFourierPolynomial S T (shiftedGradientDotCoefficient u v) x =
        ∑ i, u.grad i x * v.grad i x := by
  filter_upwards [pairedFourierPolynomial_ae S T (shiftedGradientDotCoefficient u v),
    ae_all_iff.mpr (shiftedGradient_finite_fourier_ae u S hS),
    ae_all_iff.mpr (shiftedGradient_finite_fourier_ae v T hT)] with x hp hu hv
  simp only [hp,hu,hv]
  symm
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [shiftedGradientDotCoefficient,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,
    mFourier_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem filter_nonzero_fourier_support {f : CellL2} (hf : f ≠ 0)
    (S : Finset Index) (hS : ∀ n ∉ S, mFourierCoeff f n = 0) :
    (S.filter fun n => mFourierCoeff f n ≠ 0).Nonempty ∧
      ∀ n ∉ S.filter (fun n => mFourierCoeff f n ≠ 0), mFourierCoeff f n = 0 := by
  classical
  have hzero (n : Index) (hn : n ∉ S.filter fun n => mFourierCoeff f n ≠ 0) :
      mFourierCoeff f n = 0 := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨by_contra fun hns => h (hS n hns),h⟩)
  refine ⟨?_,hzero⟩
  by_contra h
  apply hf
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,lp.coeFn_zero,Pi.zero_apply]
  exact hzero n (fun hn => h ⟨n,hn⟩)

/-- In the unit-cell gauge, two nonzero finite Fourier Bloch gradients
cannot be bilinearly orthogonal almost everywhere if every momentum dot
product between the two proposed supports is nonzero. -/
theorem shiftedGradient_dot_not_ae_zero {k l : Phase}
    (u : FormVector k) (v : FormVector l) (hu : u.val ≠ 0) (hv : v.val ≠ 0)
    (S T : Finset Index) (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0)
    (hT : ∀ m ∉ T, mFourierCoeff v.val m = 0)
    (hDot : ∀ n ∈ S, ∀ m ∈ T, (∑ i, momentum k n i * momentum l m i) ≠ 0) :
    ¬ ∀ᵐ x ∂(volume : Measure Cell), ∑ i, u.grad i x * v.grad i x = 0 := by
  classical
  obtain ⟨hS₀,hs⟩ := filter_nonzero_fourier_support hu S hS
  obtain ⟨hT₀,ht⟩ := filter_nonzero_fourier_support hv T hT
  let S₀ := S.filter fun n => mFourierCoeff u.val n ≠ 0
  let T₀ := T.filter fun m => mFourierCoeff v.val m ≠ 0
  obtain ⟨n,hn,m,hm,hunique⟩ := exists_unique_pair_sum S₀ T₀ hS₀ hT₀
  let P := pairedFourierPolynomial S₀ T₀ (shiftedGradientDotCoefficient u v)
  intro hortho
  have hP : P = 0 := by
    apply Lp.ext
    filter_upwards [shiftedGradientDot_pairedFourierPolynomial_ae u v S₀ T₀ hs ht,hortho,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx ho hz
    exact hx.trans (ho.trans hz.symm)
  have hcoeff : mFourierCoeff P (n+m) = 0 := by
    rw [hP,← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]
  rw [show P = pairedFourierPolynomial S₀ T₀ (shiftedGradientDotCoefficient u v) from rfl,
    pairedFourierPolynomial_coeff_unique _ _ _ hn hm hunique] at hcoeff
  obtain ⟨hns,hnc⟩ := Finset.mem_filter.mp hn
  obtain ⟨hmt,hmc⟩ := Finset.mem_filter.mp hm
  exact (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hDot n hns m hmt)) hnc) hmc)
    hcoeff


end PeriodicAcoustic
