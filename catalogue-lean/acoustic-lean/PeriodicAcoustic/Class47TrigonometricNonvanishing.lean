import Mathlib.Algebra.Polynomial.Roots
import PeriodicAcoustic.Class36SliceEnvelope
import PeriodicAcoustic.Class37AxialDegreeShear
import PeriodicAcoustic.Class47AxialBoundaryTrace

/-! A nonzero finite transverse Fourier polynomial vanishes on a Haar-null set.
The circle argument clears negative exponents and uses the finite root set of
an ordinary polynomial. Fubini then gives the two-dimensional result. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class47

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

local instance trigNonvanishingCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance trigNonvanishingNullSingleton : NullSingletonClass (volume : Measure UnitAddCircle) :=
  ⟨fun x => by
    change AddCircle.haarAddCircle (T := 1) {x} = 0
    have hnorm := AddCircle.volume_eq_smul_haarAddCircle (T := 1)
    simp only [ENNReal.ofReal_one, one_smul] at hnorm
    simpa [hnorm] using AddCircle.volume_closedBall (T := 1) (x := x) 0⟩

private theorem fourier_natCast_eq_pow (n : ℕ) (x : UnitAddCircle) :
    fourier (n : ℤ) x = fourier 1 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- A one-dimensional Laurent polynomial with a nonzero coefficient has
only finitely many zeros on the unit circle. -/
theorem finite_zeroSet_circleFourier_sum (S : Finset ℤ) (c : ℤ → ℂ)
    (hc : ∃ n ∈ S, c n ≠ 0) :
    {x : UnitAddCircle | (∑ n ∈ S, c n * fourier n x) = 0}.Finite := by
  classical
  let N : ℕ := ∑ n ∈ S, n.natAbs
  let j : ℤ → ℕ := fun n => (n + (N : ℤ)).toNat
  have hj (n : ℤ) (hn : n ∈ S) : (j n : ℤ) = n + (N : ℤ) := by
    have hnN : (n.natAbs : ℤ) ≤ (N : ℤ) := by
      exact Int.ofNat_le.mpr
        (Finset.single_le_sum (f := fun k : ℤ => k.natAbs) (fun _ _ => Nat.zero_le _) hn)
    rw [Int.natCast_natAbs] at hnN
    have hneg := (abs_le.mp hnN).1
    exact Int.toNat_of_nonneg (by omega)
  have hinj : Set.InjOn j (↑S : Set ℤ) := by
    intro n hn m hm h
    have h' := congrArg (fun k : ℕ => (k : ℤ)) h
    rw [hj n hn, hj m hm] at h'
    omega
  let P : Polynomial ℂ := ∑ n ∈ S, Polynomial.monomial (j n) (c n)
  obtain ⟨n, hn, hcn⟩ := hc
  have hcoeff : P.coeff (j n) = c n := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m hm hmn
      exact ite_eq_right fun h => hmn (hinj hm hn h)
    · exact fun h => (h hn).elim
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact hcn hcoeff.symm
  have heval (x : UnitAddCircle) :
      P.eval (fourier 1 x) = (∑ n ∈ S, c n * fourier n x) * fourier 1 x ^ N := by
    dsimp only [P]
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Polynomial.eval_monomial, ← fourier_natCast_eq_pow, hj m hm, fourier_add,
      fourier_natCast_eq_pow, mul_assoc]
  have hfourier : Function.Injective (fourier 1 : UnitAddCircle → ℂ) := by
    intro x y h
    rw [fourier_one, fourier_one] at h
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.coe_injective h)
  refine ((P.roots.toFinset.finite_toSet).preimage hfourier.injOn).subset ?_
  intro x hx
  refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr ?_)
  change P.eval (fourier 1 x) = 0
  change (∑ n ∈ S, c n * fourier n x) = 0 at hx
  rw [heval, hx, zero_mul]

/-- The one-dimensional finite zero set is Haar-null. -/
theorem ae_circleFourier_sum_ne_zero (S : Finset ℤ) (c : ℤ → ℂ)
    (hc : ∃ n ∈ S, c n ≠ 0) :
    ∀ᵐ x : UnitAddCircle ∂volume, (∑ n ∈ S, c n * fourier n x) ≠ 0 := by
  apply ae_iff.mpr
  simpa only [not_ne_iff] using
    (finite_zeroSet_circleFourier_sum S c hc).measure_zero volume

/-- A finite trigonometric polynomial with rectangular support on the
product of two circles is nonzero almost everywhere if one coefficient is nonzero. -/
theorem ae_prod_circleFourier_sum_ne_zero (S T : Finset ℤ) (c : ℤ → ℤ → ℂ)
    (hc : ∃ m ∈ S, ∃ n ∈ T, c m n ≠ 0) :
    ∀ᵐ x : UnitAddCircle × UnitAddCircle ∂volume,
      (∑ m ∈ S, fourier m x.1 * ∑ n ∈ T, c m n * fourier n x.2) ≠ 0 := by
  obtain ⟨m, hm, n, hn, hmn⟩ := hc
  have hinner : ∀ᵐ y : UnitAddCircle ∂volume, (∑ n ∈ T, c m n * fourier n y) ≠ 0 :=
    ae_circleFourier_sum_ne_zero T (c m) ⟨n, hn, hmn⟩
  have hsections : ∀ᵐ y : UnitAddCircle ∂volume, ∀ᵐ x : UnitAddCircle ∂volume,
      (∑ m ∈ S, fourier m x * ∑ n ∈ T, c m n * fourier n y) ≠ 0 := by
    filter_upwards [hinner] with y hy
    simpa only [mul_comm (fourier _ _)] using
      ae_circleFourier_sum_ne_zero S (fun m => ∑ n ∈ T, c m n * fourier n y) ⟨m, hm, hy⟩
  have hcontinuous : Continuous (fun x : UnitAddCircle × UnitAddCircle =>
      ∑ m ∈ S, fourier m x.1 * ∑ n ∈ T, c m n * fourier n x.2) :=
    continuous_finsetSum _ fun m _ =>
      ((fourier m).continuous.comp continuous_fst).mul
        (continuous_finsetSum _ fun n _ =>
          continuous_const.mul ((fourier n).continuous.comp continuous_snd))
  have hmeas : MeasurableSet {x : UnitAddCircle × UnitAddCircle |
      (∑ m ∈ S, fourier m x.1 * ∑ n ∈ T, c m n * fourier n x.2) ≠ 0} :=
    (measurableSet_eq_fun hcontinuous.measurable measurable_const).compl
  exact (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hsections)

/-- A finite two-torus Fourier polynomial with a nonzero coefficient is
nonzero almost everywhere with respect to normalized Haar measure. -/
theorem ae_transverseFourier_sum_ne_zero (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) (hc : ∃ q ∈ Q, c q ≠ 0) :
    ∀ᵐ y : TransverseCell ∂volume, (∑ q ∈ Q, c q * mFourier q y) ≠ 0 := by
  classical
  let S := Q.image (fun q => q 0)
  let T := Q.image (fun q => q 1)
  let e : (ℤ × ℤ) ↪ TransverseIndex :=
    ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℤ) ≃ᵐ ℤ × ℤ).symm.toEquiv).toEmbedding
  have he (q : TransverseIndex) : e (q 0, q 1) = q :=
    (MeasurableEquiv.finTwoArrow : (Fin 2 → ℤ) ≃ᵐ ℤ × ℤ).symm_apply_apply q
  let a : ℤ → ℤ → ℂ := fun m n => if e (m, n) ∈ Q then c (e (m, n)) else 0
  have ha : ∃ m ∈ S, ∃ n ∈ T, a m n ≠ 0 := by
    obtain ⟨q, hq, hcq⟩ := hc
    exact ⟨q 0, Finset.mem_image_of_mem _ hq, q 1, Finset.mem_image_of_mem _ hq,
      by simpa [a, he, hq] using hcq⟩
  have hrect (y : TransverseCell) :
      (∑ q ∈ Q, c q * mFourier q y) =
        ∑ m ∈ S, fourier m (y 0) * ∑ n ∈ T, a m n * fourier n (y 1) := by
    let R := (S ×ˢ T).map e
    have hQR : Q ⊆ R := by
      intro q hq
      exact Finset.mem_map.mpr ⟨(q 0, q 1), Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩, he q⟩
    calc
      (∑ q ∈ Q, c q * mFourier q y) =
          ∑ q ∈ R, (if q ∈ Q then c q else 0) * mFourier q y := by
        rw [← Finset.sum_subset hQR]
        · apply Finset.sum_congr rfl
          intro q hq
          rw [ite_eq_left hq]
        · intro q _ hq
          rw [ite_eq_right hq, zero_mul]
      _ = ∑ m ∈ S, fourier m (y 0) * ∑ n ∈ T, a m n * fourier n (y 1) := by
        dsimp only [R]
        rw [Finset.sum_map, Finset.sum_product]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        change a m n * (∏ i : Fin 2, fourier (e (m, n) i) (y i)) =
          fourier m (y 0) * (a m n * fourier n (y 1))
        rw [Fin.prod_univ_two]
        change a m n * (fourier m (y 0) * fourier n (y 1)) =
          fourier m (y 0) * (a m n * fourier n (y 1))
        ring
  have hp := (volume_preserving_finTwoArrow UnitAddCircle).quasiMeasurePreserving.ae
    (ae_prod_circleFourier_sum_ne_zero S T a ha)
  filter_upwards [hp] with y hy
  exact hrect y ▸ hy

/-- Nontriviality of the function suffices in place of a named coefficient. -/
theorem ae_transverseFourier_sum_ne_zero_of_exists (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) (hnz : ∃ y : TransverseCell, (∑ q ∈ Q, c q * mFourier q y) ≠ 0) :
    ∀ᵐ y : TransverseCell ∂volume, (∑ q ∈ Q, c q * mFourier q y) ≠ 0 := by
  apply ae_transverseFourier_sum_ne_zero Q c
  by_contra! hc
  obtain ⟨y, hy⟩ := hnz
  exact hy (Finset.sum_eq_zero fun q hq => by rw [hc q hq, zero_mul])

/-- The positive-degree boundary trace is injective when the top axial
coefficient is a nonzero finite transverse Fourier polynomial. -/
theorem injOn_axialBoundaryTrace_stationaryKernel_of_transverseFourier_sum
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {M : ℕ} (hM : 0 < M) (hdegree : AxialProfileDegree M α)
    (Q : Finset TransverseIndex) (a : TransverseIndex → ℂ) (ha : ∃ q ∈ Q, a q ≠ 0)
    (htop : ∀ y : TransverseCell,
      axialSliceFourierCoeff α y (M : ℤ) = ∑ q ∈ Q, a q * mFourier q y) :
    InjOn (axialBoundaryTrace M)
      {u : formGraph 0 | formPencil (stationaryField α G c) hA E (linkedPhase b c 0) u = 0 ∧
        axialL2Projection 0 (formGraphValue 0 u) = 0} := by
  apply injOn_axialBoundaryTrace_stationaryKernel α hα G hG b c hA hB E hM hdegree
  simpa only [htop] using ae_transverseFourier_sum_ne_zero Q a ha

/-- A transverse shear preserves the almost-everywhere nonvanishing of
each axial Fourier coefficient. -/
theorem ae_transportedAxialProfile_axialSliceFourierCoeff_ne_zero
    (α : Cell → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (j : ℤ)
    (ha : ∀ᵐ y : TransverseCell ∂volume, axialSliceFourierCoeff α y j ≠ 0) :
    ∀ᵐ y : TransverseCell ∂volume,
      axialSliceFourierCoeff (transportedAxialProfile α ψ) y j ≠ 0 := by
  filter_upwards [ha] with y hy
  rw [← norm_ne_zero_iff, transportedAxialProfile_axialSliceFourierCoeff_norm α hp,
    norm_ne_zero_iff]
  exact hy

/-- The boundary trace is injective after a smooth transverse shear when
the original top axial coefficient is a nonzero finite Fourier polynomial. -/
theorem injOn_axialBoundaryTrace_transportedKernel_of_transverseFourier_sum
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField (transportedAxialProfile α ψ) G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ)
    {M : ℕ} (hM : 0 < M) (hdegree : AxialProfileDegree M α)
    (Q : Finset TransverseIndex) (a : TransverseIndex → ℂ) (ha : ∃ q ∈ Q, a q ≠ 0)
    (htop : ∀ y : TransverseCell,
      axialSliceFourierCoeff α y (M : ℤ) = ∑ q ∈ Q, a q * mFourier q y) :
    InjOn (axialBoundaryTrace M)
      {u : formGraph 0 |
        formPencil (stationaryField (transportedAxialProfile α ψ) G c) hA E
            (linkedPhase b c 0) u = 0 ∧ axialL2Projection 0 (formGraphValue 0 u) = 0} := by
  apply injOn_axialBoundaryTrace_stationaryKernel _ (transportedAxialProfile_continuous α ψ hα hψ)
    G hG b c hA hB E hM (transportedAxialProfile_degree hα hp hψ hdegree)
  apply ae_transportedAxialProfile_axialSliceFourierCoeff_ne_zero α hp
  simpa only [htop] using ae_transverseFourier_sum_ne_zero Q a ha

end PeriodicAcoustic.Class47
