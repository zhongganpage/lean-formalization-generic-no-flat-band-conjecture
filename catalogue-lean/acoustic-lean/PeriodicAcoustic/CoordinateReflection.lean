import PeriodicAcoustic.FormPencil
import PeriodicAcoustic.PhasePeriodicity
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Actual weak-fibre covariance for a coordinate reflection. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped InnerProductSpace BigOperators ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- Negate the given coordinate without changing the other coordinates. -/
def coordinateReflection {X : Type*} [Neg X] (j : Fin 3) (x : Fin 3 → X) : Fin 3 → X :=
  fun i => if i = j then -x i else x i

theorem coordinateReflection_involutive {X : Type*} [InvolutiveNeg X] (j : Fin 3) :
    Function.Involutive (coordinateReflection (X := X) j) := by
  intro x
  funext i
  by_cases h : i = j <;> simp [coordinateReflection, h]

theorem coordinateReflection_measurePreserving (j : Fin 3) :
    MeasurePreserving (coordinateReflection (X := UnitAddCircle) j) volume volume := by
  apply volume_preserving_pi (f := fun i (x : UnitAddCircle) => if i = j then -x else x)
  intro i
  by_cases h : i = j
  · simpa only [h, ite_true] using Measure.measurePreserving_neg (volume : Measure UnitAddCircle)
  · simp only [h, ite_false]
    exact MeasurePreserving.id (volume : Measure UnitAddCircle)

def coordinateReflectionEquiv (j : Fin 3) : Cell ≃ᵐ Cell where
  toFun := coordinateReflection j
  invFun := coordinateReflection j
  left_inv := coordinateReflection_involutive j
  right_inv := coordinateReflection_involutive j
  measurable_toFun := (coordinateReflection_measurePreserving j).measurable
  measurable_invFun := (coordinateReflection_measurePreserving j).measurable

theorem coordinateReflection_integral (j : Fin 3) (f : Cell → ℂ) :
    (∫ x, f (coordinateReflection j x)) = ∫ x, f x :=
  (coordinateReflection_measurePreserving j).integral_comp
    (coordinateReflectionEquiv j).measurableEmbedding f

def reflectedValue (j : Fin 3) : CellL2 →ₗᵢ[ℂ] CellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (coordinateReflection j)
    (coordinateReflection_measurePreserving j)

theorem reflectedValue_ae (j : Fin 3) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), reflectedValue j u x = u (coordinateReflection j x) :=
  Lp.coeFn_compMeasurePreserving u (coordinateReflection_measurePreserving j)

theorem reflectedValue_involutive (j : Fin 3) : Function.Involutive (reflectedValue j) := by
  intro u
  apply Lp.ext
  filter_upwards [reflectedValue_ae j (reflectedValue j u),
    (coordinateReflection_measurePreserving j).quasiMeasurePreserving.ae (reflectedValue_ae j u)]
    with x hx hy
  exact hx.trans (hy.trans (congrArg u (coordinateReflection_involutive j x)))

theorem mFourier_coordinateReflection (j : Fin 3) (n : Index) (x : Cell) :
    mFourier n (coordinateReflection j x) = mFourier (coordinateReflection j n) x := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = j <;> simp only [coordinateReflection, h, ite_true, ite_false, smul_neg, neg_smul]

theorem reflectedValue_coeff (j : Fin 3) (u : CellL2) (n : Index) :
    mFourierCoeff (reflectedValue j u) n = mFourierCoeff u (coordinateReflection j n) := by
  unfold mFourierCoeff
  rw [← coordinateReflection_integral j (fun x => mFourier (-coordinateReflection j n) x • u x)]
  apply integral_congr_ae
  filter_upwards [reflectedValue_ae j u] with x hx
  rw [hx, mFourier_coordinateReflection]
  have hn : coordinateReflection j (-coordinateReflection j n) = -n := by
    funext i
    by_cases h : i = j <;> simp [coordinateReflection, h]
  rw [hn]

/-- Entry of the diagonal reflection matrix on the chosen coordinate. -/
def reflectionSign (j i : Fin 3) : ℝ := if i = j then -1 else 1

def ReflectionInvariant (j : Fin 3) (A : Field) : Prop :=
  ∀ x i l, A (coordinateReflection j x) i l =
    reflectionSign j i * A x i l * reflectionSign j l

def reflectFormVector (j : Fin 3) {k : Phase} (u : FormVector k) :
    FormVector (coordinateReflection j k) where
  val := reflectedValue j u.val
  grad i := (reflectionSign j i : ℂ) • reflectedValue j (u.grad i)
  grad_coeff i n := by
    have hm : reflectionSign j i * momentum k (coordinateReflection j n) i =
        momentum (coordinateReflection j k) n i := by
      by_cases h : i = j
      · simp [reflectionSign, coordinateReflection, momentum, h, mul_neg]
        ring
      · simp [reflectionSign, coordinateReflection, momentum, h]
    have hm' : (reflectionSign j i : ℂ) * (momentum k (coordinateReflection j n) i : ℂ) =
        (momentum (coordinateReflection j k) n i : ℂ) := by exact_mod_cast hm
    rw [← mFourierBasis_repr, map_smul]
    simp only [lp.coeFn_smul, Pi.smul_apply, mFourierBasis_repr, reflectedValue_coeff, u.grad_coeff,
      smul_eq_mul, ← mul_assoc, hm']

private theorem reflection_pairing {j : Fin 3} {A : Field}
    (hA : ReflectionInvariant j A) (x : Cell) (u v : Fin 3 → ℂ) :
    pairing A x (fun i => (reflectionSign j i : ℂ) * u i)
        (fun i => (reflectionSign j i : ℂ) * v i) =
      pairing A (coordinateReflection j x) u v := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [hA x i l]
  simp only [RCLike.inner_apply, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  ring

theorem weakForm_reflect {j : Fin 3} {A : Field} (hA : ReflectionInvariant j A)
    {k : Phase} (u v : FormVector k) :
    weakForm A (reflectFormVector j u) (reflectFormVector j v) = weakForm A u v := by
  unfold weakForm
  rw [← coordinateReflection_integral j
    (fun x => pairing A x (fun i => u.grad i x) (fun i => v.grad i x))]
  apply integral_congr_ae
  have hgrad (w : FormVector k) (i : Fin 3) :
      ∀ᵐ x ∂(volume : Measure Cell), (reflectFormVector j w).grad i x =
        (reflectionSign j i : ℂ) * w.grad i (coordinateReflection j x) := by
    filter_upwards [Lp.coeFn_smul (reflectionSign j i : ℂ) (reflectedValue j (w.grad i)),
      reflectedValue_ae j (w.grad i)] with x hx hy
    change ((reflectionSign j i : ℂ) • reflectedValue j (w.grad i)) x = _
    rw [hx]
    exact congrArg ((reflectionSign j i : ℂ) * ·) hy
  filter_upwards [ae_all_iff.mpr (hgrad u), ae_all_iff.mpr (hgrad v)] with x hu hv
  simp only [hu, hv]
  exact reflection_pairing hA _ _ _

theorem reflectedValue_inner (j : Fin 3) (u v : CellL2) :
    inner ℂ (reflectedValue j u) (reflectedValue j v) = inner ℂ u v :=
  (reflectedValue j).inner_map_map u v

private def rephaseFormVector {k l : Phase} (h : k = l) (u : FormVector k) : FormVector l :=
  h ▸ u

private theorem rephaseFormVector_value {k l : Phase} (h : k = l) (u : FormVector k) :
    (rephaseFormVector h u).val = u.val := by
  subst l
  rfl

private theorem formVector_eq_of_value_eq {k : Phase} (u v : FormVector k) (hv : u.val = v.val) :
    u = v := by
  have hg : u.grad = v.grad := by
    funext i
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [mFourierBasis_repr, u.grad_coeff, v.grad_coeff, hv]
  cases u
  cases v
  cases hv
  cases hg
  rfl

theorem reflectFormVector_surjective (j : Fin 3) (k : Phase) :
    Function.Surjective (reflectFormVector j (k := k)) := by
  intro v
  refine ⟨rephaseFormVector (coordinateReflection_involutive j k) (reflectFormVector j v),?_⟩
  apply formVector_eq_of_value_eq
  change reflectedValue j (rephaseFormVector _ (reflectFormVector j v)).val = v.val
  rw [rephaseFormVector_value]
  exact reflectedValue_involutive j v.val

private theorem reflection_preserves_present {j : Fin 3} {A : Field}
    (hA : ReflectionInvariant j A) {k : Phase} {E : ℝ} (h : Present A k E) :
    Present A (coordinateReflection j k) E := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨reflectFormVector j u,?_ ,?_⟩
  · change reflectedValue j u.val ≠ 0
    rw [← (reflectedValue j).map_zero]
    exact (reflectedValue j).injective.ne hu
  · intro v
    obtain ⟨w,rfl⟩ := reflectFormVector_surjective j k v
    rw [weakForm_reflect hA, he]
    change _ = (E : ℂ) * inner ℂ (reflectedValue j w.val) (reflectedValue j u.val)
    rw [reflectedValue_inner]

/-- The reflection symmetry identifies the reflected real Bloch spectra. -/
theorem present_reflection_iff {j : Fin 3} {A : Field}
    (hA : ReflectionInvariant j A) (k : Phase) (E : ℝ) :
    Present A (coordinateReflection j k) E ↔ Present A k E := by
  refine ⟨fun h => ?_,reflection_preserves_present hA⟩
  have hr := reflection_preserves_present hA h
  rwa [coordinateReflection_involutive j k] at hr

end PeriodicAcoustic
