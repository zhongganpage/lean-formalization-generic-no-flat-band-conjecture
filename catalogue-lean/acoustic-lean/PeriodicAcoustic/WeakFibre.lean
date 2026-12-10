import PeriodicAcoustic.FourierGap

/-! The real weak Bloch fibre on the unit three-torus, using the graph of the
Fourier gradient to represent its form domain. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

abbrev Cell := UnitAddTorus (Fin 3)
abbrev CellL2 := Lp ℂ 2 (volume : Measure Cell)
abbrev Field := Cell → Fin 3 → Fin 3 → ℝ

/-- The conventional lower bound for a real matrix field. -/
def RealElliptic (A : Field) (a : ℝ) : Prop :=
  ∀ x (v : Fin 3 → ℝ), a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j)

/-- Measurable entries with a common essential supremum bound. -/
structure BoundedField (A : Field) : Prop where
  measurable : ∀ i j, AEStronglyMeasurable (fun x => A x i j) (volume : Measure Cell)
  bound : ∃ b : ℝ, ∀ i j, ∀ᵐ x ∂(volume : Measure Cell), |A x i j| ≤ b

/-- Fourier characterization of the periodic form domain at the real phase k.
The j-th gradient is the L² realization of (D_j + k_j) applied to the value. -/
structure FormVector (k : Phase) where
  val : CellL2
  grad : Fin 3 → CellL2
  grad_coeff : ∀ j n, mFourierCoeff (grad j) n =
    (momentum k n j : ℂ) * mFourierCoeff val n

def pairing (A : Field) (x : Cell) (v u : Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, (A x i j : ℂ) * inner ℂ (v i) (u j)

def weakForm (A : Field) {k : Phase} (v u : FormVector k) : ℂ :=
  ∫ x, pairing A x (fun i => v.grad i x) (fun j => u.grad j x)

def Present (A : Field) (k : Phase) (E : ℝ) : Prop :=
  ∃ u : FormVector k, u.val ≠ 0 ∧
    ∀ v : FormVector k, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val

def Flat (A : Field) (E : ℝ) : Prop := ∀ k, Present A k E

def NoFlatOn (A : Field) (I : Set ℝ) : Prop :=
  ∀ E ∈ I, ∃ k, ¬ Present A k E

/-- Logical equivalence for the all-real-phase definition of a flat energy. -/
theorem noFlatOn_iff_not_flat (A : Field) (I : Set ℝ) :
    NoFlatOn A I ↔ ∀ E ∈ I, ¬ Flat A E := by
  classical
  simp only [NoFlatOn, Flat, not_forall]

/-- A real quadratic lower bound controls the real part for complex gradients
by applying it to the real and imaginary components separately. -/
theorem pairing_floor {A : Field} {a : ℝ} (ha : RealElliptic A a)
    (x : Cell) (v : Fin 3 → ℂ) :
    a * (∑ i, ‖v i‖ ^ 2) ≤ (pairing A x v v).re := by
  have h₁ := ha x (fun i => (v i).re)
  have h₂ := ha x (fun i => (v i).im)
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hinner (c : ℝ) (z w : ℂ) :
      ((c : ℂ) * inner ℂ z w).re = c * (z.re * w.re + z.im * w.im) := by
    simp [RCLike.inner_apply, Complex.mul_re, mul_comm]
  simpa only [pairing, Complex.re_sum, hinner, hnorm, mul_add, Finset.sum_add_distrib]
    using add_le_add h₁ h₂

private theorem pairing_integrable {A : Field} (hA : BoundedField A)
    (v u : Fin 3 → CellL2) :
    Integrable (fun x => pairing A x (fun i => v i x) (fun j => u j x)) := by
  obtain ⟨b, hb⟩ := hA.bound
  apply integrable_finsetSum _; intro i _
  apply integrable_finsetSum _; intro j _
  apply (L2.integrable_inner (𝕜 := ℂ) (v i) (u j)).bdd_mul
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)
  · simpa using hb i j

theorem mass_eq_norm (f : CellL2) :
    mass (mFourierCoeff f) = ‖f‖ ^ 2 := by
  rw [mass_fourierCoeff]
  calc
    _ = ∫ x, RCLike.re (inner ℂ (f x) (f x)) := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    _ = RCLike.re (∫ x, inner ℂ (f x) (f x)) := integral_re (L2.integrable_inner f f)
    _ = ‖f‖ ^ 2 := by
      rw [← L2.inner_def]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

/-- The coercive energy estimate follows from the physical matrix inequality
by integration, with Parseval applied to the actual L² gradient components. -/
theorem weakForm_floor {A : Field} {a : ℝ} (hA : BoundedField A)
    (ha : RealElliptic A a) {k : Phase} (u : FormVector k) :
    a * kinetic k (mFourierCoeff u.val) ≤ (weakForm A u u).re := by
  have hder := gradient_parseval k u.val u.grad u.grad_coeff
  rw [kinetic, hder.tsum_eq]
  change _ ≤ RCLike.re (∫ x, pairing A x (fun i => u.grad i x) (fun j => u.grad j x))
  rw [← integral_re (pairing_integrable hA u.grad u.grad)]
  have hint (j : Fin 3) : Integrable (fun x => ‖u.grad j x‖ ^ 2) :=
    (Lp.memLp (u.grad j)).integrable_norm_pow (by decide : 2 ≠ 0)
  rw [← integral_finsetSum _ (fun i _ => hint i), ← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ (fun j _ => hint j)).const_mul a)
    (pairing_integrable hA u.grad u.grad).re (fun x => pairing_floor ha x _)

private def constantTest : FormVector 0 where
  val := mFourierBasis (d := Fin 3) 0
  grad := fun _ => 0
  grad_coeff := by
    intro j n
    rw [← mFourierBasis_repr, ← mFourierBasis_repr, map_zero, HilbertBasis.repr_self]
    by_cases hn : n = 0
    · subst n; simp [momentum]
    · simp [lp.single_apply, Pi.single, hn]

private theorem test_zero (A : Field) (u : FormVector 0) :
    weakForm A constantTest u = 0 := by
  unfold weakForm
  apply integral_eq_zero_of_ae
  have hz : ∀ᵐ x ∂(volume : Measure Cell), (0 : CellL2) x = 0 :=
    Lp.coeFn_zero ..
  filter_upwards [hz] with x hx
  change pairing A x (fun _ => (0 : CellL2) x) _ = (0 : ℂ)
  simp only [hx]
  simp [pairing]

private theorem mean_zero_of_positive {A : Field} {E : ℝ}
    (hE : 0 < E) (u : FormVector 0)
    (hw : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    mFourierCoeff u.val 0 = 0 := by
  have h := hw constantTest
  rw [test_zero] at h
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hE.ne')

theorem weak_solution_energy_bound {A : Field} {a E : ℝ} (hb : BoundedField A)
    (he : RealElliptic A a) {k : Phase} (u : FormVector k)
    (hw : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    a * kinetic k (mFourierCoeff u.val) ≤ E * mass (mFourierCoeff u.val) := by
  have h := weakForm_floor hb he u
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [mass_eq_norm, norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact h

/-- Every eigenvalue of a real weak fibre with nonnegative conductivity is nonnegative. -/
theorem present_nonneg {A : Field} {a E : ℝ} (ha : 0 ≤ a) (hb : BoundedField A)
    (he : RealElliptic A a) {k : Phase} (h : Present A k E) : 0 ≤ E := by
  obtain ⟨u, hu, hw⟩ := h
  have hm : 0 < mass (mFourierCoeff u.val) := by rw [mass_eq_norm]; positivity
  have hkin : 0 ≤ kinetic k (mFourierCoeff u.val) :=
    tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg k n) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_left ((mul_nonneg ha hkin).trans
    (weak_solution_energy_bound hb he u hw)) hm

/-- A nontrivial twist, expressed as the absence of a reciprocal mode with
zero shifted momentum, excludes energy zero even arbitrarily close to k = 0. -/
theorem zero_omitted_of_nontrivial_phase {A : Field} {a : ℝ} (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a) (k : Phase)
    (htwist : ¬ ∃ n : Index, ∀ j, momentum k n j = 0) : ¬ Present A k 0 := by
  rintro ⟨u, hu, hw⟩
  have hmass : 0 < mass (mFourierCoeff u.val) := by rw [mass_eq_norm]; positivity
  obtain ⟨n, hn⟩ : ∃ n, mFourierCoeff u.val n ≠ 0 := by
    by_contra! hall
    simp [mass, hall] at hmass
  have hnz : ¬ ∀ j, momentum k n j = 0 := fun h => htwist ⟨n, h⟩
  obtain ⟨j, hj⟩ := not_forall.mp hnz
  have hweight : 0 < modeWeight k n :=
    (sq_pos_of_ne_zero hj).trans_le (Finset.single_le_sum (fun i _ =>
      sq_nonneg (momentum k n i)) (Finset.mem_univ j))
  have hkin : 0 < kinetic k (mFourierCoeff u.val) :=
    (gradient_parseval k u.val u.grad u.grad_coeff).summable.tsum_pos
      (fun m => mul_nonneg (modeWeight_nonneg k m) (sq_nonneg _)) n
      (mul_pos hweight (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  have h := weak_solution_energy_bound hb he u hw
  rw [zero_mul] at h
  exact (mul_pos ha hkin).not_ge h

/-- The fixed tensor excludes flat energies on [0,4π²a) in dimension three. -/
theorem low_energy_noFlatOn (A : Field) (a : ℝ) (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a) :
    NoFlatOn A (Set.Ico 0 (4 * Real.pi ^ 2 * a)) := by
  intro E hE
  by_cases hz : E = 0
  · refine ⟨corner, ?_⟩
    rintro ⟨u, hu, hw⟩
    have hm : 0 < mass (mFourierCoeff u.val) := by rw [mass_eq_norm]; positivity
    have hk := corner_gap _ (hasSum_sq_mFourierCoeff u.val).summable
      (gradient_parseval corner u.val u.grad u.grad_coeff).summable
    have h := weak_solution_energy_bound hb he u hw
    rw [hz, zero_mul] at h
    exact (not_lt_of_ge h) (mul_pos ha (lt_of_lt_of_le (by positivity) hk))
  · refine ⟨0, ?_⟩
    rintro ⟨u, hu, hw⟩
    have hm : 0 < mass (mFourierCoeff u.val) := by rw [mass_eq_norm]; positivity
    have hk := periodic_gap _ (mean_zero_of_positive (lt_of_le_of_ne hE.1 (Ne.symm hz)) u hw)
      (hasSum_sq_mFourierCoeff u.val).summable
      (gradient_parseval 0 u.val u.grad u.grad_coeff).summable
    have h := (mul_le_mul_of_nonneg_left hk ha.le).trans (weak_solution_energy_bound hb he u hw)
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hE.2 hm))
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using h)

end PeriodicAcoustic
