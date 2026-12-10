import PeriodicAcoustic.MatrixElement

/-! The Fourier row of the weak equation for an arbitrary form-domain vector.
The outgoing set includes both signs of every stored frequency. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def TrigTensor.outgoing (A : TrigTensor) (n : Index) : Finset Index :=
  insert n ((A.frequencies.image (fun g => g + n)) ∪ (A.frequencies.image (fun g => -g + n)))

def TrigTensor.blochEntry (A : TrigTensor) (k : Phase) (m n : Index) : ℂ :=
  ∑ i, ∑ j, (momentum k m i : ℂ) * A.coefficient (m - n) i j * (momentum k n j : ℂ)

/-- Matrix entries and the energy shift both vanish outside the outgoing set. -/
theorem shifted_blochEntry_zero_outside (A : TrigTensor) (k : Phase) (E : ℝ) {m n : Index}
    (hm : m ∉ A.outgoing n) :
    A.blochEntry k m n - (if m = n then (E : ℂ) else 0) = 0 := by
  classical
  have hmn : m ≠ n := by
    rintro rfl
    exact hm (Finset.mem_insert_self _ _)
  have hp : m - n ∉ A.frequencies := by
    intro h
    apply hm
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m - n, h, sub_add_cancel _ _⟩)
  have hn : -(m - n) ∉ A.frequencies := by
    intro h
    apply hm
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-(m - n), h, by simp⟩)
  simp [TrigTensor.blochEntry, hmn,
    A.coefficient_eq_zero_of_outside (m - n) _ _ (sub_ne_zero.mpr hmn) hp hn]

private theorem field_mode_outgoing (A : TrigTensor) (n : Index) (i j : Fin 3) (x : Cell) :
    (A.field x i j : ℂ) * mFourier n x =
      ∑ m ∈ A.outgoing n, A.coefficient (m - n) i j * mFourier m x := by
  classical
  have hn : n ∈ A.outgoing n := by simp [TrigTensor.outgoing]
  have hp (g) (hg : g ∈ A.frequencies) : g + n ∈ A.outgoing n := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)
  have hm (g) (hg : g ∈ A.frequencies) : -g + n ∈ A.outgoing n := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  rw [A.field_mul_mode]
  simp only [TrigTensor.coefficient, add_mul, Finset.sum_mul, Finset.sum_add_distrib,
    sub_eq_zero, eq_sub_iff_add_eq, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := A.outgoing n) (t := A.frequencies),
      Finset.sum_comm (s := A.outgoing n) (t := A.frequencies)]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_eq_left hn]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun g hg => by simp [hp g hg, hm g hg]

private theorem basis_ae (n : Index) :
    ∀ᵐ x ∂(volume : Measure Cell), mFourierBasis (d := Fin 3) n x = mFourier n x := by
  filter_upwards [coeFn_mFourierLp 2 n] with x hx
  simpa only [coe_mFourierBasis] using hx

private theorem mode_grad_ae (k : Phase) (n : Index) (i : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell), (modeVector k n).grad i x =
      (momentum k n i : ℂ) * mFourier n x := by
  filter_upwards [Lp.coeFn_smul (momentum k n i : ℂ) (mFourierBasis (d := Fin 3) n), basis_ae n]
    with x h hx
  change ((momentum k n i : ℂ) • mFourierBasis (d := Fin 3) n : CellL2) x = _
  simpa only [Pi.smul_apply, smul_eq_mul, hx] using h

private theorem integrable_mode_product (n : Index) (f : CellL2) :
    Integrable (fun x => mFourier (-n) x * f x) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (mFourierBasis (d := Fin 3) n) f).congr
  filter_upwards [basis_ae n] with x hx
  change inner ℂ ((mFourierBasis (d := Fin 3) n : CellL2) x) (f x) = _
  rw [hx]
  simp only [RCLike.inner_apply, mFourier_neg, mul_comm]

/-- The weak form tested against one plane wave is a finite Fourier row,
even when the other vector has infinite Fourier support. -/
theorem weakForm_outgoing (A : TrigTensor) (k : Phase) (n : Index) (u : FormVector k) :
    weakForm A.field (modeVector k n) u =
      ∑ m ∈ A.outgoing n, conj (A.blochEntry k m n) * mFourierCoeff u.val m := by
  classical
  let F (m : Index) (j i : Fin 3) (x : Cell) : ℂ :=
    ((momentum k n i : ℂ) * conj (A.coefficient (m - n) j i)) *
      (mFourier (-m) x * u.grad j x)
  have hF (m j i) : Integrable (F m j i) :=
    (integrable_mode_product m (u.grad j)).const_mul _
  calc
    weakForm A.field (modeVector k n) u = ∫ x, ∑ m ∈ A.outgoing n, ∑ j, ∑ i, F m j i x := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (mode_grad_ae k n)] with x hx
      unfold pairing
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have hchar := congrArg (starRingEnd ℂ) (field_mode_outgoing A n j i x)
      simp only [map_mul, map_sum, Complex.conj_ofReal] at hchar
      rw [A.field_symmetric x i j]
      simp only [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      calc
        _ = ((A.field x j i : ℂ) * conj (mFourier n x)) *
            ((momentum k n i : ℂ) * u.grad j x) := by ring
        _ = _ := by
          rw [hchar, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          simp only [F, mFourier_neg]
          ring
    _ = ∑ m ∈ A.outgoing n, ∑ j, ∑ i, ∫ x, F m j i x := by
      rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun i _ => hF m j i)))]
      apply Finset.sum_congr rfl
      intro m _
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hF m j i))]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun i _ => hF m j i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [TrigTensor.blochEntry, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [show (∫ x, F m j i x) = _ * mFourierCoeff (u.grad j) m from
        integral_const_mul _ _, u.grad_coeff]
      ring

/-- Every weak eigenvector satisfies each exact finite outgoing column identity. -/
theorem weak_eigen_outgoing (A : TrigTensor) (k : Phase) (E : ℝ) (u : FormVector k)
    (hw : ∀ v : FormVector k, weakForm A.field v u = (E : ℂ) * inner ℂ v.val u.val)
    (n : Index) :
    ∑ m ∈ A.outgoing n, conj (A.blochEntry k m n - (if m = n then (E : ℂ) else 0)) *
        mFourierCoeff u.val m = 0 := by
  classical
  have hn : n ∈ A.outgoing n := by simp [TrigTensor.outgoing]
  have he := hw (modeVector k n)
  rw [weakForm_outgoing] at he
  change _ = (E : ℂ) * inner ℂ (mFourierBasis (d := Fin 3) n) u.val at he
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr] at he
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, he]
  simp only [apply_ite, Complex.conj_ofReal, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', ite_eq_left hn, sub_self]

end PeriodicAcoustic
