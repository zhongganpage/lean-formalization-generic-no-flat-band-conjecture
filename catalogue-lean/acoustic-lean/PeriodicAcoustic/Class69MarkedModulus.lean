import PeriodicAcoustic.AxialOpticalChart

/-! Strict variation of the rectangular marked modulus in the
Liouville family of Class 69. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic.Class69

def liouvilleMarkedModulus (u v : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ y in (0:ℝ)..1, Real.sqrt (s+v y)) /
    (∫ x in (0:ℝ)..1, Real.sqrt (s-u x))

private theorem intervalIntegral_lt_of_pointwise
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x < g x) :
    (∫ x in (0:ℝ)..1, f x) < (∫ x in (0:ℝ)..1, g x) := by
  have hh := intervalIntegral.intervalIntegral_pos_of_pos ((hg.sub hf).intervalIntegrable 0 1)
    (fun x => sub_pos.mpr (h x)) zero_lt_one
  change 0 < ∫ x in (0:ℝ)..1, g x-f x at hh
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1)] at hh
  exact sub_pos.mp hh

/-- The strict comparison follows from the two pointwise square-root
ratios, so it also applies to continuous transverse profiles. -/
theorem liouvilleMarkedModulus_strict_decrease
    (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hupos : ∀ x, 0 < u x) (hvpos : ∀ y, 0 < v y)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hFloor : ∀ x, u x < a) :
    liouvilleMarkedModulus u v b < liouvilleMarkedModulus u v a := by
  let q := b/a
  let K := Real.sqrt q
  have hq : 1 < q := (lt_div_iff₀ ha).mpr (by simpa using hab)
  have hq₀ : 0 ≤ q := zero_le_one.trans hq.le
  have hqa : q*a = b := div_mul_cancel₀ b ha.ne'
  have hK : 0 < K := Real.sqrt_pos.mpr (zero_lt_one.trans hq)
  have hb : 0 < b := ha.trans hab
  have hPlus (y : ℝ) : Real.sqrt (b+v y) < K*Real.sqrt (a+v y) := by
    change Real.sqrt (b+v y) < Real.sqrt q * _
    rw [← Real.sqrt_mul hq₀]
    apply Real.sqrt_lt_sqrt (add_nonneg hb.le (hvpos y).le)
    calc
      b+v y = q*a+v y := by rw [hqa]
      _ < q*a+q*v y := add_lt_add_right (by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hq (hvpos y)) _
      _ = q*(a+v y) := by rw [mul_add]
  have hMinus (x : ℝ) : K*Real.sqrt (a-u x) < Real.sqrt (b-u x) := by
    change Real.sqrt q * _ < Real.sqrt (b-u x)
    rw [← Real.sqrt_mul hq₀]
    apply Real.sqrt_lt_sqrt (mul_nonneg hq₀ (sub_nonneg.mpr (hFloor x).le))
    calc
      q*(a-u x) = b-q*u x := by rw [mul_sub,hqa]
      _ < b-u x := sub_lt_sub_left (by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hq (hupos x)) _
  let P (t : ℝ) := ∫ y in (0:ℝ)..1, Real.sqrt (t+v y)
  let N (t : ℝ) := ∫ x in (0:ℝ)..1, Real.sqrt (t-u x)
  have hPc (t : ℝ) : Continuous (fun y => Real.sqrt (t+v y)) := (continuous_const.add hv).sqrt
  have hNc (t : ℝ) : Continuous (fun x => Real.sqrt (t-u x)) := (continuous_const.sub hu).sqrt
  have hPLt := intervalIntegral_lt_of_pointwise (hPc b) (continuous_const.mul (hPc a)) hPlus
  have hNLt := intervalIntegral_lt_of_pointwise (continuous_const.mul (hNc a)) (hNc b) hMinus
  change P b < (∫ y in (0:ℝ)..1, K*Real.sqrt (a+v y)) at hPLt
  change (∫ x in (0:ℝ)..1, K*Real.sqrt (a-u x)) < N b at hNLt
  rw [intervalIntegral.integral_const_mul] at hPLt hNLt
  change P b < K*P a at hPLt
  change K*N a < N b at hNLt
  have hPa : 0 < P a := intervalIntegral.intervalIntegral_pos_of_pos ((hPc a).intervalIntegrable 0 1)
    (fun y => Real.sqrt_pos.mpr (add_pos ha (hvpos y))) zero_lt_one
  have hNa : 0 < N a := intervalIntegral.intervalIntegral_pos_of_pos ((hNc a).intervalIntegrable 0 1)
    (fun x => Real.sqrt_pos.mpr (sub_pos.mpr (hFloor x))) zero_lt_one
  have hNb : 0 < N b := (mul_pos hK hNa).trans hNLt
  change P b/N b < P a/N a
  apply (div_lt_div_iff₀ hNb hNa).mpr
  calc
    P b*N a < (K*P a)*N a := mul_lt_mul_of_pos_right hPLt hNa
    _ = P a*(K*N a) := by ring
    _ < P a*N b := mul_lt_mul_of_pos_left hNLt hPa

end PeriodicAcoustic.Class69
