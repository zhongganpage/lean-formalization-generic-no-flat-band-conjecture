import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Integer trap directions, their analytic resonant tails, and the
closedness criterion for the stationary angular division. -/

noncomputable section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace PeriodicAcoustic

abbrev AngularLag := ℤ × ℤ

/-- Reciprocal marking for the unimodular physical angular change
`(x',z') ↦ (z', -x' + L*z')`. The trap direction is `(1,L)`. -/
def angularTrapRelabel (L : ℕ) (g : AngularLag) : AngularLag :=
  (-g.2, g.1 + (L : ℤ) * g.2)

def angularTrapUnrelabel (L : ℕ) (g : AngularLag) : AngularLag :=
  ((L : ℤ) * g.1 + g.2, -g.1)

@[simp] theorem angularTrapUnrelabel_relabel (L : ℕ) (g : AngularLag) :
    angularTrapUnrelabel L (angularTrapRelabel L g) = g := by
  apply Prod.ext <;> simp [angularTrapRelabel, angularTrapUnrelabel]

@[simp] theorem angularTrapRelabel_unrelabel (L : ℕ) (g : AngularLag) :
    angularTrapRelabel L (angularTrapUnrelabel L g) = g := by
  apply Prod.ext <;> simp [angularTrapRelabel, angularTrapUnrelabel]

/-- Pairing after the angular re-marking equals the original physical
phase pairing, even when the displayed longitudinal label grows with L. -/
theorem angularTrapRelabel_pairing (L : ℕ) (g : AngularLag) (xp zp : ℝ) :
    ((angularTrapRelabel L g).1 : ℝ) * xp + ((angularTrapRelabel L g).2 : ℝ) * zp =
      (g.1 : ℝ) * zp + (g.2 : ℝ) * (-xp + (L : ℝ) * zp) := by
  simp [angularTrapRelabel]
  ring

/-- The reciprocal label formula is the actual pullback of characters
under the integer shear on the two unit circles. -/
theorem angularTrapRelabel_character (L : ℕ) (g : AngularLag) (xp zp : UnitAddCircle) :
    fourier g.1 zp * fourier g.2 (-xp + (L : ℤ) • zp) =
      fourier (angularTrapRelabel L g).1 xp * fourier (angularTrapRelabel L g).2 zp := by
  simp only [fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add, angularTrapRelabel]
  congr 2
  rw [zsmul_add, zsmul_neg, smul_smul, neg_zsmul, add_zsmul, mul_comm g.2 (L : ℤ)]
  abel

theorem angularTrapResonance_first_coord_ge (L : ℕ) (g : AngularLag) (hg : g ≠ 0)
    (hres : (angularTrapRelabel L g).2 = 0) : (L : ℤ) ≤ |g.1| := by
  have hg₂ : g.2 ≠ 0 := by
    intro h
    apply hg
    have h₁ : g.1 = 0 := by simpa [angularTrapRelabel,h] using hres
    exact Prod.ext h₁ h
  have hab : 1 ≤ |g.2| := by have := abs_pos.mpr hg₂; omega
  have h₁ : g.1 = -((L : ℤ) * g.2) := by
    change g.1 + (L : ℤ) * g.2 = 0 at hres
    omega
  rw [h₁, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hab (Int.natCast_nonneg L)

/-- There is a primitive integer trap direction avoiding all nonzero
resonances of a prescribed finite angular support. -/
theorem exists_angularTrap_avoiding_finite_support (F : Finset AngularLag) :
    ∃ L : ℕ, 0 < L ∧ ∀ g ∈ F, g ≠ 0 → (angularTrapRelabel L g).2 ≠ 0 := by
  classical
  let L := (∑ g ∈ F, g.1.natAbs) + 1
  refine ⟨L, Nat.succ_pos _, fun g hg hne hz => ?_⟩
  have hsum : g.1.natAbs ≤ ∑ x ∈ F, x.1.natAbs :=
    Finset.single_le_sum (f := fun x : AngularLag => x.1.natAbs) (fun _ _ => Nat.zero_le _) hg
  have hres := angularTrapResonance_first_coord_ge L g hne hz
  have hab : (g.1.natAbs : ℤ) = |g.1| := Int.natCast_natAbs g.1
  rw [← hab] at hres
  dsimp only [L] at hres
  omega

private theorem integral_circle_character_trap (j : ℤ) :
    (∫ z : UnitAddCircle, fourier j z ∂AddCircle.haarAddCircle) = if j = 0 then 1 else 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have h := congrFun (fourierCoeff_fourier (T := 1) j) (0 : ℤ)
  simpa [fourierCoeff, fourier_zero, Pi.single_apply, eq_comm] using h

/-- In the marked coordinates the longitudinal average of a Fourier
polynomial contains only the constant term if the trap has no resonance. -/
theorem angularTrap_finiteFourier_longitudinal_average (F : Finset AngularLag)
    (L : ℕ) (hL : ∀ g ∈ F, g ≠ 0 → (angularTrapRelabel L g).2 ≠ 0)
    (A : AngularLag → ℂ) (xp : UnitAddCircle) :
    (∫ z : UnitAddCircle, ∑ g ∈ F, A g * fourier (angularTrapRelabel L g).1 xp *
      fourier (angularTrapRelabel L g).2 z ∂AddCircle.haarAddCircle) =
      ∑ g ∈ F, if g = 0 then A g else 0 := by
  classical
  have hterm (g : AngularLag) : Integrable
      (fun z : UnitAddCircle => A g * fourier (angularTrapRelabel L g).1 xp *
        fourier (angularTrapRelabel L g).2 z) AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun g _ => hterm g)]
  apply Finset.sum_congr rfl
  intro g hg
  rw [integral_const_mul,integral_circle_character_trap]
  by_cases h : g = 0
  · subst g
    simp [angularTrapRelabel]
  · simp [h,hL g hg h]

theorem angularTrap_finiteFourier_physical_average (F : Finset AngularLag)
    (L : ℕ) (hL : ∀ g ∈ F, g ≠ 0 → (angularTrapRelabel L g).2 ≠ 0)
    (A : AngularLag → ℂ) (xp : UnitAddCircle) :
    (∫ z : UnitAddCircle, ∑ g ∈ F, A g * (fourier g.1 z * fourier g.2 (-xp + (L : ℤ) • z))
      ∂AddCircle.haarAddCircle) = ∑ g ∈ F, if g = 0 then A g else 0 := by
  simpa only [angularTrapRelabel_character, ← mul_assoc] using
    angularTrap_finiteFourier_longitudinal_average F L hL A xp

/-- The absolute Fourier mass retained by longitudinal averaging away
from the mean is exponentially small in the chosen primitive direction. -/
theorem angularTrap_resonant_tail {E : Type*} [SeminormedAddCommGroup E]
    (a : AngularLag → E) (L : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (hs : Summable (fun g => Real.exp (w * (|(g.1 : ℝ)| + |(g.2 : ℝ)|)) * ‖a g‖)) :
    let tail := fun g : AngularLag => if g ≠ 0 ∧ (angularTrapRelabel L g).2 = 0 then ‖a g‖ else 0
    Summable tail ∧ (∑' g, tail g) ≤ Real.exp (-w * L) *
      ∑' g, Real.exp (w * (|(g.1 : ℝ)| + |(g.2 : ℝ)|)) * ‖a g‖ := by
  classical
  dsimp only
  let F := fun g : AngularLag => Real.exp (w * (|(g.1 : ℝ)| + |(g.2 : ℝ)|)) * ‖a g‖
  let K := Real.exp (-w * L)
  let tail := fun g : AngularLag => if g ≠ 0 ∧ (angularTrapRelabel L g).2 = 0 then ‖a g‖ else 0
  have hnonneg (g : AngularLag) : 0 ≤ tail g := by unfold tail; split <;> positivity
  have htail (g : AngularLag) : tail g ≤ K * F g := by
    by_cases h : g ≠ 0 ∧ (angularTrapRelabel L g).2 = 0
    · have hr := angularTrapResonance_first_coord_ge L g h.1 h.2
      have hr' : (L : ℝ) ≤ |(g.1 : ℝ)| := by exact_mod_cast hr
      have hz : 0 ≤ -w * L + w * (|(g.1 : ℝ)| + |(g.2 : ℝ)|) := by
        have h := mul_le_mul_of_nonneg_left
          (hr'.trans (le_add_of_nonneg_right (abs_nonneg (g.2 : ℝ)))) hw
        linarith only [h]
      change (if g ≠ 0 ∧ (angularTrapRelabel L g).2 = 0 then ‖a g‖ else 0) ≤ K * F g
      rw [ite_eq_left h]
      dsimp only [F,K]
      rw [← mul_assoc, ← Real.exp_add]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hz) (norm_nonneg (a g))
    · change (if g ≠ 0 ∧ (angularTrapRelabel L g).2 = 0 then ‖a g‖ else 0) ≤ K * F g
      rw [ite_eq_right h]
      dsimp [K,F]
      positivity
  have hsum : Summable tail := Summable.of_nonneg_of_le hnonneg htail (hs.mul_left K)
  refine ⟨hsum, ?_⟩
  exact (hsum.tsum_le_tsum htail (hs.mul_left K)).trans_eq tsum_mul_left

theorem nonzero_fast_time_lower_displacement (M Λ : ℝ) (hM : 0 ≤ M) (hΛ : 0 < Λ)
    (j : ℤ) (hj : j ≠ 0) : M/Λ ≤ |M * (j : ℝ) / Λ| := by
  have hJ : (1 : ℤ) ≤ |j| := by have := abs_pos.mpr hj; omega
  have hJ' : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hJ
  rw [abs_div, abs_mul, abs_of_nonneg hM, abs_of_pos hΛ]
  exact div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ' hM) hΛ.le

/-- A nonzero intermediate longitudinal tag stays at least L/2 from
zero when the ordinary labels and large-carrier labels obey the cutoff. -/
theorem separated_longitudinal_carrier_lower_displacement (N L K : ℝ)
    (hL : 2*K < L) (hN : 2*(L+1)*K < N) (j k l : ℤ) (hk : k ≠ 0)
    (hcut : |(j : ℝ)| + |(k : ℝ)| + |(l : ℝ)| ≤ K) :
    L/2 ≤ |N*(j : ℝ) + L*(k : ℝ) + (l : ℝ)| := by
  have hk₁ : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr hk; omega
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk₁
  have hK : 1 ≤ K := by linarith only [hcut,hk',abs_nonneg (j : ℝ),abs_nonneg (l : ℝ)]
  have hLp : 0 < L := by linarith only [hK,hL]
  have hNp : 0 < N := (show 0 < 2*(L+1)*K by positivity).trans hN
  have hl : |(l : ℝ)| ≤ K := by linarith only [hcut,abs_nonneg (j : ℝ),abs_nonneg (k : ℝ)]
  have hkK : |(k : ℝ)| ≤ K := by linarith only [hcut,abs_nonneg (j : ℝ),abs_nonneg (l : ℝ)]
  by_cases hj : j = 0
  · subst j
    simp only [Int.cast_zero,mul_zero,zero_add]
    have h₁ : L ≤ |L*(k : ℝ)| := by
      rw [abs_mul,abs_of_pos hLp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hk' hLp.le
    have h₂ : |L*(k : ℝ)| ≤ |L*(k : ℝ)+(l : ℝ)| + |(l : ℝ)| := by
      have h := abs_add_le (L*(k : ℝ)+(l : ℝ)) (-(l : ℝ))
      rwa [add_neg_cancel_right,abs_neg] at h
    linarith only [h₁,h₂,hl,hL]
  · have hj₁ : (1 : ℤ) ≤ |j| := by have := abs_pos.mpr hj; omega
    have hj' : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj₁
    have h₁ : N ≤ |N*(j : ℝ)| := by
      rw [abs_mul,abs_of_pos hNp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' hNp.le
    have h₂ : |L*(k : ℝ)+(l : ℝ)| ≤ (L+1)*K := by
      have h := abs_add_le (L*(k : ℝ)) (l : ℝ)
      rw [abs_mul,abs_of_pos hLp] at h
      linarith only [h,hl,mul_le_mul_of_nonneg_left hkK hLp.le]
    have h₃ : |N*(j : ℝ)| ≤ |N*(j : ℝ)+L*(k : ℝ)+(l : ℝ)| + |L*(k : ℝ)+(l : ℝ)| := by
      have h := abs_add_le (N*(j : ℝ)+(L*(k : ℝ)+(l : ℝ))) (-(L*(k : ℝ)+(l : ℝ)))
      rwa [add_neg_cancel_right,abs_neg,← add_assoc] at h
    have h₄ : L/2 ≤ (L+1)*K := by nlinarith only [mul_nonneg hLp.le (sub_nonneg.mpr hK),hK,hLp]
    linarith only [h₁,h₂,h₃,h₄,hN]

/-- The prefactor of the stationary divisor is taken common and real. -/
def stationaryAngularDivision (w gx gz : ℝ) (mx mz : ℂ) : ℂ :=
  (mz - (w : ℂ)*Complex.I*mx) / ((gz : ℂ) - (w : ℂ)*Complex.I*(gx : ℂ))

/-- Reality identifies the Fourier coefficient on the opposite shift by
conjugation. The divided coefficients are anti-Hermitian exactly when
the original mean is closed at this mode. -/
theorem stationaryAngularDivision_antiHermitian_iff
    (w gx gz : ℝ) (hw : w ≠ 0) (hg : gx ≠ 0 ∨ gz ≠ 0) (mx mz : ℂ) :
    stationaryAngularDivision w (-gx) (-gz) (conj mx) (conj mz) =
      -conj (stationaryAngularDivision w gx gz mx mz) ↔
        (gx : ℂ)*mz = (gz : ℂ)*mx := by
  let z : ℂ := (gz : ℂ) - (w : ℂ)*Complex.I*(gx : ℂ)
  have hz : z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [z,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] at hre him
    exact hg.elim (fun h => h (him.resolve_left hw)) (fun h => h hre)
  have hzc : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hconjz : conj z = (gz : ℂ) + (w : ℂ)*Complex.I*(gx : ℂ) := by
    simp [z,map_mul,sub_neg_eq_add]
  have hne : (2 : ℂ)*(w : ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hw)) Complex.I_ne_zero
  have hminus : (-(gz : ℂ)) - (w : ℂ)*Complex.I*(-(gx : ℂ)) = -z := by dsimp [z]; ring
  have hconjdiv : conj ((mz - (w : ℂ)*Complex.I*mx)/z) =
      (conj mz - (w : ℂ)*(-Complex.I)*conj mx)/conj z := by
    simp only [map_div₀,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp only [stationaryAngularDivision,Complex.ofReal_neg,hminus,div_neg]
  rw [neg_inj]
  change (conj mz - (w : ℂ)*Complex.I*conj mx)/z = conj ((mz - (w : ℂ)*Complex.I*mx)/z) ↔ _
  rw [hconjdiv, div_eq_div_iff hz hzc, hconjz]
  have hcross :
      (conj mz - (w : ℂ)*Complex.I*conj mx) * ((gz : ℂ) + (w : ℂ)*Complex.I*(gx : ℂ)) -
        (conj mz - (w : ℂ)*(-Complex.I)*conj mx) * z =
      (2 : ℂ)*(w : ℂ)*Complex.I*((gx : ℂ)*conj mz - (gz : ℂ)*conj mx) := by
    dsimp [z]
    ring
  rw [← sub_eq_zero,hcross,mul_eq_zero,or_iff_right hne,sub_eq_zero]
  constructor <;> intro h
  · simpa only [map_mul,Complex.conj_ofReal,Complex.conj_conj] using congrArg (starRingEnd ℂ) h
  · simpa only [map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) h

/-- An imaginary angular displacement is amplified at the raw carrier
scale. This is the exact loss on a single fast character. -/
theorem fastAngularCharacter_complex_shift_amplification (R x ρ : ℝ) :
    ‖Complex.exp ((R : ℂ) * ((x : ℂ) - (ρ : ℂ)*Complex.I) * Complex.I)‖ = Real.exp (R*ρ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]

end PeriodicAcoustic
