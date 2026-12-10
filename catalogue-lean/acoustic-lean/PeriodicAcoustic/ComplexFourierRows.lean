import PeriodicAcoustic.ComplexAnalyticSchur
import PeriodicAcoustic.PhysicalAnalyticPersistence
import PeriodicAcoustic.CutoffCommutator
import PeriodicAcoustic.ConstantTensor
import PeriodicAcoustic.PotentialPencil

/-! Exact Fourier rows of the holomorphic weak pencil, tested on an arbitrary
periodic form-domain vector. The momentum on the test index also contains the
complex phase itself. This follows by holomorphic extension of the real row. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The plane wave, with its derivatives, in the fixed zero-phase form graph. -/
def fourierGraphMode (n : Index) : formGraph 0 := (formGraphEquiv 0).symm (modeVector 0 n)

@[simp] theorem fourierGraphMode_value (n : Index) :
    formGraphValue 0 (fourierGraphMode n) = mFourierBasis (d := Fin 3) n := rfl

theorem FormVector.val_injective (k : Phase) : Function.Injective (FormVector.val (k := k)) := by
  intro u v hv
  have hg : u.grad = v.grad := by
    funext j
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    change mFourierBasis.repr (u.grad j) n = mFourierBasis.repr (v.grad j) n
    rw [mFourierBasis_repr, mFourierBasis_repr, u.grad_coeff, v.grad_coeff, hv]
  cases u
  cases v
  congr

theorem fourierGraphMode_shift (k : Phase) (n : Index) :
    formGraphEquiv k (formGraphShift 0 k (fourierGraphMode n)) = modeVector k n := by
  apply FormVector.val_injective k
  exact formGraphValue_shift 0 k (fourierGraphMode n)

/-- The physical reciprocal-lattice momentum at a complex phase. -/
def complexMomentum (z : Fin 3 → ℂ) (n : Index) (j : Fin 3) : ℂ :=
  ((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ) + z j

@[simp] theorem complexMomentum_ofReal (k : Phase) (n : Index) (j : Fin 3) :
    complexMomentum (fun i => (k i : ℂ)) n j = (momentum k n j : ℂ) := by
  simp only [complexMomentum, momentum, Complex.ofReal_add]

/-- Row index first, column index second. Both momenta depend holomorphically
on the same phase; the material coefficient depends on the row minus the column. -/
def TrigTensor.complexBlochEntry (A : TrigTensor) (z : Fin 3 → ℂ) (n m : Index) : ℂ :=
  ∑ i, ∑ j, complexMomentum z n i * A.coefficient (n - m) i j * complexMomentum z m j

@[simp] theorem TrigTensor.complexBlochEntry_ofReal (A : TrigTensor) (k : Phase) (n m : Index) :
    A.complexBlochEntry (fun i => (k i : ℂ)) n m = A.blochEntry k n m := by
  simp only [complexBlochEntry, blochEntry, complexMomentum_ofReal]

theorem TrigTensor.analyticAt_complexBlochEntry (A : TrigTensor) (n m : Index) (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (fun w => A.complexBlochEntry w n m) z := by
  have hmom (p : Index) (j : Fin 3) : AnalyticAt ℂ (fun w => complexMomentum w p j) z :=
    analyticAt_const.fun_add ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z)
  unfold complexBlochEntry
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((hmom n i).fun_mul analyticAt_const).fun_mul (hmom m j)

private theorem analytic_eq_from_real_phases {f g : (Fin 3 → ℂ) → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hr : ∀ k : Phase, f (fun j => (k j : ℂ)) = g (fun j => (k j : ℂ))) :
    ∀ z, f z = g z := by
  let P := {z | f z = g z}
  have hP : HasLocalHolomorphicTests P := by
    intro z
    exact ⟨Set.univ, Set.mem_univ _, isOpen_univ, isPreconnected_univ, fun w => f w - g w,
      fun w _ => (hf w).fun_sub (hg w), fun w _ => sub_eq_zero.symm⟩
  exact Set.eq_univ_iff_forall.mp (complex_phase_locus_eq_univ hP hr)

private theorem analytic_inner_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : (Fin 3 → ℂ) → H →L[ℂ] H} {z : Fin 3 → ℂ} (hp : AnalyticAt ℂ p z) (v u : H) :
    AnalyticAt ℂ (fun w => inner ℂ v (p w u)) z :=
  ((innerSL ℂ v).analyticAt _).comp (((ContinuousLinearMap.apply ℂ H u).analyticAt _).comp hp)

/-- An exact finite row for the full holomorphic pencil on the physical
periodic form domain. No support restriction is imposed on the vector. -/
theorem TrigTensor.inner_complexFormPencil_fourierRow (A : TrigTensor) (E : ℝ)
    (z : Fin 3 → ℂ) (n : Index) (u : formGraph 0) :
    inner ℂ (fourierGraphMode n) (complexFormPencil A.field A.boundedField E z u) =
      (∑ m ∈ A.outgoing n, A.complexBlochEntry z n m * mFourierCoeff (formGraphValue 0 u) m) -
        (E : ℂ) * mFourierCoeff (formGraphValue 0 u) n := by
  apply analytic_eq_from_real_phases (f := fun w =>
    inner ℂ (fourierGraphMode n) (complexFormPencil A.field A.boundedField E w u))
    (g := fun w => (∑ m ∈ A.outgoing n, A.complexBlochEntry w n m *
      mFourierCoeff (formGraphValue 0 u) m) - (E : ℂ) * mFourierCoeff (formGraphValue 0 u) n)
  · intro w
    exact analytic_inner_eval (analyticAt_complexFormPencil A.field A.boundedField E w) _ _
  · intro w
    apply AnalyticAt.fun_sub _ analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro m _
    exact (A.analyticAt_complexBlochEntry n m w).fun_mul analyticAt_const
  · intro k
    have hv : (formGraphEquiv k (formGraphShift 0 k u)).val = formGraphValue 0 u :=
      formGraphValue_shift 0 k u
    rw [← formPencil_eq_complexFormPencil, inner_formPencil_physical, fourierGraphMode_shift,
      weakForm_outgoing, hv, fourierGraphMode_value, ← HilbertBasis.repr_apply_apply,
      mFourierBasis_repr]
    simp only [A.complexBlochEntry_ofReal, ← A.blochEntry_hermitian]

/-- A vector in the complex-pencil kernel satisfies every finite Fourier row. -/
theorem TrigTensor.complexFourierRow_of_kernel (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ)
    (u : formGraph 0) (hu : complexFormPencil A.field A.boundedField E z u = 0) (n : Index) :
    ∑ m ∈ A.outgoing n, A.complexBlochEntry z n m * mFourierCoeff (formGraphValue 0 u) m =
      (E : ℂ) * mFourierCoeff (formGraphValue 0 u) n := by
  have h := A.inner_complexFormPencil_fourierRow E z n u
  rw [hu, inner_zero_right] at h
  exact sub_eq_zero.mp h.symm

/-- In the graph inner product, a plane wave extracts the usual value
coefficient times its positive squared graph norm. -/
theorem inner_fourierGraphMode (n : Index) (u : formGraph 0) :
    inner ℂ (fourierGraphMode n) u =
      (1 + (modeWeight 0 n : ℂ)) * mFourierCoeff (formGraphValue 0 u) n := by
  change inner ℂ (fourierGraphMode n).val u.val = _
  rw [PiLp.inner_apply, Fintype.sum_option]
  change inner ℂ (mFourierBasis (d := Fin 3) n) (formGraphValue 0 u) +
    (∑ j, inner ℂ ((modeVector 0 n).grad j) ((formGraphEquiv 0 u).grad j)) = _
  rw [← identity_form, weakForm_mode_left]
  change inner ℂ (mFourierBasis n) (formGraphValue 0 u) +
    (modeWeight 0 n : ℂ) * inner ℂ (mFourierBasis n) (formGraphValue 0 u) = _
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr, add_mul, one_mul]

/-- The plane waves separate the vectors of the fixed form graph. -/
theorem eq_zero_of_fourierGraphMode_tests (u : formGraph 0)
    (h : ∀ n, inner ℂ (fourierGraphMode n) u = 0) : u = 0 := by
  have hval : formGraphValue 0 u = 0 := by
    apply mFourierBasis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext n
    change mFourierBasis.repr (formGraphValue 0 u) n = 0
    rw [mFourierBasis_repr]
    have hn := h n
    rw [inner_fourierGraphMode] at hn
    have hpos : 0 < 1 + modeWeight 0 n :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => sq_nonneg _)
    exact (mul_eq_zero.mp hn).resolve_left (by exact_mod_cast hpos.ne')
  apply (formGraphEquiv 0).injective
  apply FormVector.val_injective 0
  exact hval

/-- All rows together characterize the kernel, including for vectors with
infinite Fourier support. -/
theorem TrigTensor.complexFormPencil_kernel_iff_rows (A : TrigTensor) (E : ℝ)
    (z : Fin 3 → ℂ) (u : formGraph 0) :
    complexFormPencil A.field A.boundedField E z u = 0 ↔
      ∀ n, ∑ m ∈ A.outgoing n, A.complexBlochEntry z n m * mFourierCoeff (formGraphValue 0 u) m =
        (E : ℂ) * mFourierCoeff (formGraphValue 0 u) n := by
  refine ⟨A.complexFourierRow_of_kernel E z u, fun h => ?_⟩
  apply eq_zero_of_fourierGraphMode_tests
  intro n
  rw [A.inner_complexFormPencil_fourierRow, h n, sub_self]

/-- A bounded zero-order term adds precisely its Fourier coefficient at the
tested index, including when the potential has infinite Fourier support. -/
theorem TrigTensor.inner_complexPencilWithPotential_fourierRow (A : TrigTensor) (E : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (z : Fin 3 → ℂ) (n : Index) (u : formGraph 0) :
    inner ℂ (fourierGraphMode n) (complexPencilWithPotential A.field A.boundedField E W z u) =
      (∑ m ∈ A.outgoing n, A.complexBlochEntry z n m * mFourierCoeff (formGraphValue 0 u) m) -
        (E : ℂ) * mFourierCoeff (formGraphValue 0 u) n +
          mFourierCoeff (W (formGraphValue 0 u)) n := by
  rw [inner_complexPencilWithPotential, A.inner_complexFormPencil_fourierRow,
    fourierGraphMode_value, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr]

/-- A constant symmetric matrix gives a diagonal complex row with quadratic
symbol, including its off-diagonal principal coefficients. -/
theorem constantTensor_inner_complexFormPencil (B : Fin 3 → Fin 3 → ℝ) (hB)
    (E : ℝ) (z : Fin 3 → ℂ) (n : Index) (u : formGraph 0) :
    inner ℂ (fourierGraphMode n)
      (complexFormPencil (constantTensor B hB).field (constantTensor B hB).boundedField E z u) =
        ((∑ i, ∑ j, complexMomentum z n i * (B i j : ℂ) * complexMomentum z n j) - (E : ℂ)) *
          mFourierCoeff (formGraphValue 0 u) n := by
  rw [(constantTensor B hB).inner_complexFormPencil_fourierRow]
  simp [TrigTensor.outgoing, TrigTensor.complexBlochEntry, TrigTensor.coefficient, constantTensor,
    sub_mul]

end PeriodicAcoustic
