import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PeriodicAcoustic.WeakFibre

/-! The physical-momentum gaps on the unit torus in arbitrary positive finite dimension. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Remark041

abbrev Index (d : ℕ) := Fin d → ℤ
abbrev Phase (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def momentum (k : Phase d) (n : Index d) (j : Fin d) : ℝ :=
  2 * Real.pi * (n j : ℝ) + k j

def modeWeight (k : Phase d) (n : Index d) : ℝ :=
  ∑ j, momentum k n j ^ 2

def corner : Phase d := fun _ => Real.pi

def mass (u : Index d → ℂ) : ℝ := ∑' n, ‖u n‖ ^ 2

def kinetic (k : Phase d) (u : Index d → ℂ) : ℝ :=
  ∑' n, modeWeight k n * ‖u n‖ ^ 2

theorem modeWeight_nonneg (k : Phase d) (n : Index d) : 0 ≤ modeWeight k n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Every nonzero integral mode has at least one component of absolute value one or larger. -/
theorem periodic_mode_gap (n : Index d) (hn : n ≠ 0) :
    4 * Real.pi ^ 2 ≤ modeWeight 0 n := by
  classical
  have h : ∃ j, n j ≠ 0 := by
    by_contra! hf
    exact hn (funext hf)
  obtain ⟨j, hj⟩ := h
  have hs : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
    have hi : (1 : ℤ) ≤ (n j) ^ 2 := by
      have hp : 0 < (n j) ^ 2 := sq_pos_of_ne_zero hj
      omega
    exact_mod_cast hi
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
  calc
    4 * Real.pi ^ 2 ≤ momentum 0 n j ^ 2 := by
      simp only [momentum, Pi.zero_apply, add_zero]
      nlinarith only [hmul]
    _ ≤ modeWeight 0 n := Finset.single_le_sum (fun i _ => sq_nonneg (momentum 0 n i))
      (Finset.mem_univ j)

/-- At the corner each momentum is an odd integer times π. -/
theorem corner_mode_gap (n : Index d) : (d : ℝ) * Real.pi ^ 2 ≤ modeWeight corner n := by
  have hcomponent (j : Fin d) : Real.pi ^ 2 ≤ momentum corner n j ^ 2 := by
    have hn : 2 * n j + 1 ≠ 0 := by omega
    have hi : (1 : ℤ) ≤ (2 * n j + 1) ^ 2 := by
      have hp := sq_pos_of_ne_zero hn
      omega
    have hr : (1 : ℝ) ≤ (2 * (n j : ℝ) + 1) ^ 2 := by exact_mod_cast hi
    calc
      Real.pi ^ 2 = Real.pi ^ 2 * 1 := (mul_one _).symm
      _ ≤ Real.pi ^ 2 * (2 * (n j : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = momentum corner n j ^ 2 := by unfold momentum corner; ring
  calc
    (d : ℝ) * Real.pi ^ 2 = ∑ _j : Fin d, Real.pi ^ 2 := by simp
    _ ≤ modeWeight corner n := Finset.sum_le_sum fun j _ => hcomponent j

theorem periodic_mode_gap_attained (hd : 0 < d) :
    ∃ n : Index d, n ≠ 0 ∧ modeWeight 0 n = 4 * Real.pi ^ 2 := by
  classical
  let j : Fin d := ⟨0, hd⟩
  let n : Index d := Pi.single j 1
  refine ⟨n, ?_, ?_⟩
  · intro hz
    have hj := congrFun hz j
    simp [n] at hj
  · unfold modeWeight
    rw [Finset.sum_eq_single j]
    · simp [momentum, n]
      ring
    · intro i _ hi
      simp [momentum, n, Pi.single_eq_of_ne hi]
    · simp

theorem corner_mode_gap_attained :
    modeWeight (corner (d := d)) 0 = (d : ℝ) * Real.pi ^ 2 := by
  simp [modeWeight, momentum, corner]

private theorem sum_gap (k : Phase d) (u : Index d → ℂ) (c : ℝ)
    (hm : Summable fun n => ‖u n‖ ^ 2)
    (hk : Summable fun n => modeWeight k n * ‖u n‖ ^ 2)
    (h : ∀ n, c * ‖u n‖ ^ 2 ≤ modeWeight k n * ‖u n‖ ^ 2) :
    c * mass u ≤ kinetic k u := by
  unfold mass kinetic
  rw [← tsum_mul_left]
  exact (hm.mul_left c).tsum_le_tsum h hk

theorem periodic_gap (u : Index d → ℂ) (h0 : u 0 = 0)
    (hm : Summable fun n => ‖u n‖ ^ 2)
    (hk : Summable fun n => modeWeight 0 n * ‖u n‖ ^ 2) :
    4 * Real.pi ^ 2 * mass u ≤ kinetic 0 u := by
  apply sum_gap 0 u _ hm hk
  intro n
  by_cases hn : n = 0
  · simp [hn, h0]
  · exact mul_le_mul_of_nonneg_right (periodic_mode_gap n hn) (sq_nonneg _)

theorem corner_gap (u : Index d → ℂ)
    (hm : Summable fun n => ‖u n‖ ^ 2)
    (hk : Summable fun n => modeWeight corner n * ‖u n‖ ^ 2) :
    (d : ℝ) * Real.pi ^ 2 * mass u ≤ kinetic corner u := by
  exact sum_gap corner u _ hm hk fun n =>
    mul_le_mul_of_nonneg_right (corner_mode_gap n) (sq_nonneg _)

-- Use the same normalized Haar measure as the torus Fourier basis.
local instance circleHaarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The Fourier-side mass is the physical squared L² integral, in the unit-period convention. -/
theorem mass_fourierCoeff
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    mass (UnitAddTorus.mFourierCoeff f) = ∫ x, ‖f x‖ ^ 2 :=
  (UnitAddTorus.hasSum_sq_mFourierCoeff f).tsum_eq

/-- Componentwise Parseval identifies the Fourier kinetic energy with the physical
energy of the shifted gradient. No summability of that weighted series is assumed. -/
theorem gradient_parseval (k : Phase d)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (G : Fin d → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hg : ∀ j n, UnitAddTorus.mFourierCoeff (G j) n =
      (momentum k n j : ℂ) * UnitAddTorus.mFourierCoeff f n) :
    HasSum (fun n => modeWeight k n * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)
      (∑ j, ∫ x, ‖G j x‖ ^ 2) := by
  have h : HasSum (fun n => ∑ j, ‖UnitAddTorus.mFourierCoeff (G j) n‖ ^ 2)
      (∑ j, ∫ x, ‖G j x‖ ^ 2) :=
    hasSum_sum fun j _ => UnitAddTorus.hasSum_sq_mFourierCoeff (G j)
  simpa only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    modeWeight, Finset.sum_mul] using h

abbrev Cell (d : ℕ) := UnitAddTorus (Fin d)
abbrev CellL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Cell d))
abbrev Field (d : ℕ) := Cell d → Fin d → Fin d → ℝ

/-- The conventional lower bound for a real matrix field. -/
def RealElliptic (A : (Field d)) (a : ℝ) : Prop :=
  ∀ x (v : Fin d → ℝ), a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j)

/-- Measurable entries with a common essential supremum bound. -/
structure BoundedField (A : (Field d)) : Prop where
  measurable : ∀ i j, AEStronglyMeasurable (fun x => A x i j) (volume : Measure (Cell d))
  bound : ∃ b : ℝ, ∀ i j, ∀ᵐ x ∂(volume : Measure (Cell d)), |A x i j| ≤ b

/-- Fourier characterization of the periodic form domain at the real phase k.
The j-th gradient is the L² realization of (D_j + k_j) applied to the value. -/
structure FormVector (k : (Phase d)) where
  val : (CellL2 d)
  grad : Fin d → (CellL2 d)
  grad_coeff : ∀ j n, mFourierCoeff (grad j) n =
    (momentum k n j : ℂ) * mFourierCoeff val n

def pairing (A : (Field d)) (x : (Cell d)) (v u : Fin d → ℂ) : ℂ :=
  ∑ i, ∑ j, (A x i j : ℂ) * inner ℂ (v i) (u j)

def weakForm (A : (Field d)) {k : (Phase d)} (v u : FormVector k) : ℂ :=
  ∫ x, pairing A x (fun i => v.grad i x) (fun j => u.grad j x)

def Present (A : (Field d)) (k : (Phase d)) (E : ℝ) : Prop :=
  ∃ u : FormVector k, u.val ≠ 0 ∧
    ∀ v : FormVector k, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val

def Flat (A : (Field d)) (E : ℝ) : Prop := ∀ k, Present A k E

def NoFlatOn (A : (Field d)) (I : Set ℝ) : Prop :=
  ∀ E ∈ I, ∃ k, ¬ Present A k E

/-- Logical equivalence for the all-real-phase definition of a flat energy. -/
theorem noFlatOn_iff_not_flat (A : (Field d)) (I : Set ℝ) :
    NoFlatOn A I ↔ ∀ E ∈ I, ¬ Flat A E := by
  classical
  simp only [NoFlatOn, Flat, not_forall]

/-- A real quadratic lower bound controls the real part for complex gradients
by applying it to the real and imaginary components separately. -/
theorem pairing_floor {A : (Field d)} {a : ℝ} (ha : RealElliptic A a)
    (x : (Cell d)) (v : Fin d → ℂ) :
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

private theorem pairing_integrable {A : (Field d)} (hA : BoundedField A)
    (v u : Fin d → (CellL2 d)) :
    Integrable (fun x => pairing A x (fun i => v i x) (fun j => u j x)) := by
  obtain ⟨b, hb⟩ := hA.bound
  apply integrable_finsetSum _; intro i _
  apply integrable_finsetSum _; intro j _
  apply (L2.integrable_inner (𝕜 := ℂ) (v i) (u j)).bdd_mul
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)
  · simpa using hb i j

theorem mass_eq_norm (f : (CellL2 d)) :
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
theorem weakForm_floor {A : (Field d)} {a : ℝ} (hA : BoundedField A)
    (ha : RealElliptic A a) {k : (Phase d)} (u : FormVector k) :
    a * kinetic k (mFourierCoeff u.val) ≤ (weakForm A u u).re := by
  have hder := gradient_parseval k u.val u.grad u.grad_coeff
  rw [kinetic, hder.tsum_eq]
  change _ ≤ RCLike.re (∫ x, pairing A x (fun i => u.grad i x) (fun j => u.grad j x))
  rw [← integral_re (pairing_integrable hA u.grad u.grad)]
  have hint (j : Fin d) : Integrable (fun x => ‖u.grad j x‖ ^ 2) :=
    (Lp.memLp (u.grad j)).integrable_norm_pow (by decide : 2 ≠ 0)
  rw [← integral_finsetSum _ (fun i _ => hint i), ← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ (fun j _ => hint j)).const_mul a)
    (pairing_integrable hA u.grad u.grad).re (fun x => pairing_floor ha x _)

private def constantTest : FormVector (d := d) 0 where
  val := mFourierBasis (d := Fin d) 0
  grad := fun _ => 0
  grad_coeff := by
    intro j n
    rw [← mFourierBasis_repr, ← mFourierBasis_repr, map_zero, HilbertBasis.repr_self]
    by_cases hn : n = 0
    · subst n; simp [momentum]
    · simp [lp.single_apply, Pi.single, hn]

private theorem test_zero (A : (Field d)) (u : FormVector (d := d) 0) :
    weakForm A constantTest u = 0 := by
  unfold weakForm
  apply integral_eq_zero_of_ae
  have hz : ∀ᵐ x ∂(volume : Measure (Cell d)), (0 : (CellL2 d)) x = 0 :=
    Lp.coeFn_zero ..
  filter_upwards [hz] with x hx
  change pairing A x (fun _ => (0 : (CellL2 d)) x) _ = (0 : ℂ)
  simp only [hx]
  simp [pairing]

private theorem mean_zero_of_positive {A : (Field d)} {E : ℝ}
    (hE : 0 < E) (u : FormVector (d := d) 0)
    (hw : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    mFourierCoeff u.val 0 = 0 := by
  have h := hw constantTest
  rw [test_zero] at h
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hE.ne')

theorem weak_solution_energy_bound {A : (Field d)} {a E : ℝ} (hb : BoundedField A)
    (he : RealElliptic A a) {k : (Phase d)} (u : FormVector k)
    (hw : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    a * kinetic k (mFourierCoeff u.val) ≤ E * mass (mFourierCoeff u.val) := by
  have h := weakForm_floor hb he u
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [mass_eq_norm, norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact h

/-- Testing by the constant mode eliminates the zero Fourier coefficient at positive
energy. The first nonzero reciprocal momentum fixes the periodic exclusion. -/
theorem omitted_periodic_of_pos_lt {A : Field d} {a E : ℝ} (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a)
    (hE : 0 < E) (hLt : E < 4 * Real.pi ^ 2 * a) : ¬ Present A 0 E := by
  rintro ⟨u, hu, hw⟩
  have hm : 0 < mass (mFourierCoeff u.val) := by rw [mass_eq_norm]; positivity
  have hk := periodic_gap _ (mean_zero_of_positive hE u hw)
    (hasSum_sq_mFourierCoeff u.val).summable
    (gradient_parseval 0 u.val u.grad u.grad_coeff).summable
  have h := (mul_le_mul_of_nonneg_left hk ha.le).trans (weak_solution_energy_bound hb he u hw)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hLt hm))
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using h)

/-- At the antiperiodic corner every dimension contributes one squared
half-reciprocal momentum, including when the energy is zero. -/
theorem omitted_corner_of_lt {A : Field d} {a E : ℝ} (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a)
    (hLt : E < (d : ℝ) * Real.pi ^ 2 * a) : ¬ Present A corner E := by
  rintro ⟨u, hu, hw⟩
  have hm : 0 < mass (mFourierCoeff u.val) := by rw [mass_eq_norm]; positivity
  have hk := corner_gap _ (hasSum_sq_mFourierCoeff u.val).summable
    (gradient_parseval corner u.val u.grad u.grad_coeff).summable
  have h := (mul_le_mul_of_nonneg_left hk ha.le).trans (weak_solution_energy_bound hb he u hw)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hLt hm))
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using h)

/-- The dimension-general explicit interval comes from the two physical weak
fibres on the unit torus, with the zero-energy endpoint tested at the corner. -/
theorem noFlatOn_universal_lowEnergy (hd : 0 < d) {A : Field d} {a : ℝ} (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a) :
    NoFlatOn A (Set.Ico 0 (Real.pi ^ 2 * a * max 4 (d : ℝ))) := by
  intro E hE
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases eq_or_lt_of_le hE.1 with rfl | hpos
  · exact ⟨corner, omitted_corner_of_lt ha hb he (by positivity)⟩
  · rcases le_total (4 : ℝ) (d : ℝ) with hlarge | hsmall
    · exact ⟨corner, omitted_corner_of_lt ha hb he
        (by simpa [max_eq_right hlarge, mul_assoc, mul_comm, mul_left_comm] using hE.2)⟩
    · exact ⟨0, omitted_periodic_of_pos_lt ha hb he hpos
        (by simpa [max_eq_left hsmall, mul_assoc, mul_comm, mul_left_comm] using hE.2)⟩

/-- The zero-energy periodic kernel consists of constant values and zero gradients. -/
theorem periodic_kernel_iff_constants {A : Field d} {a : ℝ} (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a) (u : FormVector (d := d) 0) :
    (∀ v, weakForm A v u = 0) ↔
      ∃ c : ℂ, u.val = c • mFourierBasis (d := Fin d) 0 ∧ ∀ j, u.grad j = 0 := by
  constructor
  · intro hw
    have hE := weak_solution_energy_bound hb he u (E := 0) (by simpa using hw)
    rw [zero_mul] at hE
    have hcoeff (n : Index d) (hn : n ≠ 0) : mFourierCoeff u.val n = 0 := by
      by_contra hnz
      have hp : 0 < modeWeight 0 n :=
        (show 0 < 4 * Real.pi ^ 2 by positivity).trans_le (periodic_mode_gap n hn)
      have hk : 0 < kinetic 0 (mFourierCoeff u.val) :=
        (gradient_parseval 0 u.val u.grad u.grad_coeff).summable.tsum_pos
          (fun m => mul_nonneg (modeWeight_nonneg 0 m) (sq_nonneg _)) n
          (mul_pos hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnz)))
      exact (mul_pos ha hk).not_ge hE
    refine ⟨mFourierCoeff u.val 0, ?_, fun j => ?_⟩
    · apply mFourierBasis.repr.injective
      apply lp.ext
      funext n
      rw [map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        mFourierBasis_repr]
      by_cases hn : n = 0
      · subst n
        simp
      · simp [lp.single_apply, Pi.single, hn, hcoeff n hn]
    · apply mFourierBasis.repr.injective
      rw [map_zero]
      apply lp.ext
      funext n
      rw [mFourierBasis_repr, u.grad_coeff]
      by_cases hn : n = 0
      · subst n
        simp [momentum]
      · simp [hcoeff n hn]
  · rintro ⟨_, _, hgrad⟩ v
    unfold weakForm
    simp_rw [hgrad]
    apply integral_eq_zero_of_ae
    filter_upwards [show ∀ᵐ x ∂(volume : Measure (Cell d)), (0 : CellL2 d) x = 0 from
      Lp.coeFn_zero ..] with x hx
    change pairing A x (fun i => v.grad i x) (fun _ => (0 : CellL2 d) x) = 0
    have hzero : (fun _ : Fin d => (0 : CellL2 d) x) = 0 := funext fun _ => hx
    rw [hzero]
    simp [pairing]

/-- A stronger verified lower bound on the mean-zero periodic form replaces
the universal Fourier threshold in exactly the same periodic test. -/
theorem omitted_periodic_of_meanZero_floor {A : Field d} {E g : ℝ}
    (hE : 0 < E) (hLt : E < g)
    (hFloor : ∀ u : FormVector (d := d) 0, mFourierCoeff u.val 0 = 0 →
      g * ‖u.val‖ ^ 2 ≤ (weakForm A u u).re) :
    ¬ Present A 0 E := by
  rintro ⟨u, hu, hw⟩
  have h := hFloor u (mean_zero_of_positive hE u hw)
  have hmass : (inner ℂ u.val u.val).re = ‖u.val‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
  rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hmass] at h
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hLt (by positivity))) h

/-- The cited flat-fibre to point-spectrum implication transfers the
whole-space exclusion window to the dimension-general Bloch model. -/
theorem noFlatOn_of_disjoint_pointSpectrum {A : Field d} {I pointSpectrum : Set ℝ}
    (hSpec : Disjoint pointSpectrum I) (hFloquet : ∀ E, Flat A E → E ∈ pointSpectrum) :
    NoFlatOn A I := by
  apply (noFlatOn_iff_not_flat A I).2
  exact fun E hE hflat => Set.disjoint_left.1 hSpec (hFloquet E hflat) hE

/-- Analytic continuation propagates presence throughout an open phase
region to a flat energy. Under this cited input, each excluded energy is
omitted at some phase in every nonempty open region. -/
theorem omitted_in_open_of_noFlatOn {A : Field d} {I : Set ℝ} (hNoFlat : NoFlatOn A I)
    (hCont : ∀ (E : ℝ) (U : Set (Phase d)), IsOpen U → U.Nonempty →
      (∀ k ∈ U, Present A k E) → Flat A E)
    {E : ℝ} (hE : E ∈ I) {U : Set (Phase d)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E := by
  by_contra! hall
  exact (noFlatOn_iff_not_flat A I).1 hNoFlat E hE (hCont E U hU hne hall)

/-- In dimension three, the general weak model agrees with the project's
existing weak fibre and its precise momentum convention. -/
theorem present_three_iff (A : Field 3) (k : Phase 3) (E : ℝ) :
    Present A k E ↔ PeriodicAcoustic.Present A k E := by
  constructor
  · rintro ⟨u, hu, hw⟩
    exact ⟨⟨u.val, u.grad, u.grad_coeff⟩, hu, fun v => hw ⟨v.val, v.grad, v.grad_coeff⟩⟩
  · rintro ⟨u, hu, hw⟩
    exact ⟨⟨u.val, u.grad, u.grad_coeff⟩, hu, fun v => hw ⟨v.val, v.grad, v.grad_coeff⟩⟩

end PeriodicAcoustic.Remark041
