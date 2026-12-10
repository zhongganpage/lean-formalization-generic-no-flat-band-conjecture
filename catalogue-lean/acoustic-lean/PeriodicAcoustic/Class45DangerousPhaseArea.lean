import PeriodicAcoustic.Class45DangerousChannelRange
import PeriodicAcoustic.Class45TiltedLowEnergyMeasure
import PeriodicAcoustic.Class45TiltedHighEnergyMeasure

/-! Unfolded momentum geometry and phase budgets at the compensated
two-fast-scale dangerous radius. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal BigOperators

namespace PeriodicAcoustic.Class45

/-- The closed dangerous interval about the crossing momentum of a hop. -/
def dangerousMomentumInterval (D d N E L w : ℝ) : Set ℝ :=
  {q | |q+w/2| ≤ dangerousRadius D d N E L}

theorem dangerousMomentumInterval_eq_Icc (D d N E L w : ℝ) :
    dangerousMomentumInterval D d N E L w =
      Icc (-w/2-dangerousRadius D d N E L) (-w/2+dangerousRadius D d N E L) := by
  ext q
  change |q+w/2| ≤ dangerousRadius D d N E L ↔ _ ∧ _
  rw [abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem measurableSet_dangerousMomentumInterval (D d N E L w : ℝ) :
    MeasurableSet (dangerousMomentumInterval D d N E L w) := by
  rw [dangerousMomentumInterval_eq_Icc]
  exact measurableSet_Icc

theorem volume_dangerousMomentumInterval (D d N E L w : ℝ) :
    volume (dangerousMomentumInterval D d N E L w) =
      ENNReal.ofReal (2*dangerousRadius D d N E L) := by
  rw [dangerousMomentumInterval_eq_Icc,Real.volume_Icc]
  congr 1
  ring

/-- In the low-energy region the momentum interval is one-sided and
has an explicit drift allowance linear in N and the slow scale d. -/
theorem dangerousMomentumInterval_low_geometry
    {D d N E L A ε w wmin W Bmax : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hN : 1 ≤ N)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : E ≤ A*N^2) (hdN : d ≤ ε*N) (hε : 0 ≤ ε)
    (hsmall : D*(Real.sqrt (A+L+1)+ε)*ε ≤ wmin/4) (hwmin : 0 < wmin)
    (hwlo : wmin*N ≤ |w|) (hwhi : |w| ≤ W*N) (hBmax : 0 ≤ Bmax) :
    let J := dangerousMomentumInterval D d N E L w
    let R := Bmax*D*(Real.sqrt (A+L+1)+ε)*(W+wmin/4)*N*d
    0 ≤ R ∧ (∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) ∧
      (∀ q ∈ J, wmin*N/4 ≤ |q|) ∧ (∀ q ∈ J, |q^2-(-w/2)^2| * Bmax ≤ R) := by
  dsimp only
  let U := D*(Real.sqrt (A+L+1)+ε)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hW : 0 ≤ W := nonneg_of_mul_nonneg_left ((abs_nonneg w).trans hwhi) hNpos
  have hwidth : dangerousRadius D d N E L ≤ U*d :=
    dangerousRadius_lowEnergy_le hD hd hN hA hL hE hdN
  have hwidth' : dangerousRadius D d N E L ≤ wmin*N/4 := by
    calc
      _ ≤ U*d := hwidth
      _ ≤ U*(ε*N) := mul_le_mul_of_nonneg_left hdN hU
      _ = (U*ε)*N := (mul_assoc _ _ _).symm
      _ ≤ (wmin/4)*N := mul_le_mul_of_nonneg_right hsmall hNpos.le
      _ = _ := by ring
  refine ⟨by positivity,?_,?_,?_⟩
  · intro q hq r hr
    have hq' := abs_le.mp (show |q+w/2| ≤ _ from hq)
    have hr' := abs_le.mp (show |r+w/2| ≤ _ from hr)
    by_cases hw : 0 ≤ w
    · rw [abs_of_nonneg hw] at hwlo
      have hpos : 0 ≤ wmin*N := by positivity
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hq'.2,hwidth',hwlo,hpos])
        (by linarith only [hr'.2,hwidth',hwlo,hpos])
    · rw [abs_of_neg (lt_of_not_ge hw)] at hwlo
      have hpos : 0 ≤ wmin*N := by positivity
      exact mul_nonneg (by linarith only [hq'.1,hwidth',hwlo,hpos])
        (by linarith only [hr'.1,hwidth',hwlo,hpos])
  · exact fun q hq => dangerousChannel_lowEnergy_abs_ge hD hd hN hA hL hE hdN hε hsmall hwlo hq
  · intro q hq
    change |q+w/2| ≤ dangerousRadius D d N E L at hq
    have hqsum : |q-w/2| ≤ (W+wmin/4)*N := by
      calc
        _ = |q+w/2-w| := by congr 1; ring
        _ ≤ |q+w/2|+|w| := abs_sub _ _
        _ ≤ wmin*N/4+W*N := add_le_add (hq.trans hwidth') hwhi
        _ = _ := by ring
    rw [show q^2-(-w/2)^2 = (q+w/2)*(q-w/2) by ring,abs_mul]
    calc
      _ ≤ (U*d)*((W+wmin/4)*N)*Bmax :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hq.trans hwidth) hqsum (abs_nonneg _) (mul_nonneg hU hd)) hBmax
      _ = _ := by dsimp only [U]; ring

/-- Division by the high-energy optical scale leaves only the ratio
of the two fast rates. -/
theorem dangerousRadius_div_sqrt_le
    {D d N E L : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hN : 0 < N)
    (hL : 0 ≤ L) (hEL : L+1 ≤ E) (hNE : N^2 ≤ E) (hdN : d ≤ N) :
    dangerousRadius D d N E L / Real.sqrt E ≤ 3*D*d/N := by
  have hE : 0 < E := by linarith only [hEL,hL]
  have hEs : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hRoot : Real.sqrt (E+L+1) ≤ 2*Real.sqrt E := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*Real.sqrt E by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,Real.sq_sqrt hE.le]
    linarith only [hEL,hE]
  have hNroot : N ≤ Real.sqrt E := by
    simpa only [Real.sqrt_sq hN.le] using Real.sqrt_le_sqrt hNE
  have hdroot : d ≤ Real.sqrt E := hdN.trans hNroot
  have hbound : d*Real.sqrt (E+L+1)+d^2 ≤ 3*d*Real.sqrt E := by
    rw [sq]
    linarith only [mul_le_mul_of_nonneg_left hRoot hd,mul_le_mul_of_nonneg_left hdroot hd]
  apply (div_le_iff₀ hEs).mpr
  calc
    _ ≤ D*(3*d*Real.sqrt E)/N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hD) hN.le
    _ = _ := by ring

/-- A low-energy drift linear in the product of both scales contributes
the square root of their ratio to the normalized phase area. -/
theorem lowPhaseBudget_le
    {K C d N wmin : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hN : 0 < N) (hwmin : 0 < wmin) :
    K*(N^(2/3:ℝ)+Real.sqrt (C*N*d))/(wmin*N/4) ≤
      (4*K*(1+Real.sqrt C)/wmin)*(N^(-1/3:ℝ)+Real.sqrt (d/N)) := by
  have hPower : N^(2/3:ℝ)/N = N^(-1/3:ℝ) := by
    rw [show (-1/3:ℝ) = 2/3-1 by norm_num,Real.rpow_sub hN,Real.rpow_one]
  have hRoot : Real.sqrt (C*N*d)/N = Real.sqrt C*Real.sqrt (d/N) := by
    rw [mul_assoc,Real.sqrt_mul hC,Real.sqrt_div hd,Real.sqrt_mul hN.le]
    field_simp [hN.ne',(Real.sqrt_pos.mpr hN).ne']
    rw [Real.sq_sqrt hN.le]
    ring
  calc
    _ = (4*K/wmin)*(N^(2/3:ℝ)/N+Real.sqrt (C*N*d)/N) := by
      field_simp [hN.ne',hwmin.ne']
    _ = (4*K/wmin)*(N^(-1/3:ℝ)+Real.sqrt C*Real.sqrt (d/N)) := by rw [hPower,hRoot]
    _ ≤ (4*K/wmin)*((1+Real.sqrt C)*(N^(-1/3:ℝ)+Real.sqrt (d/N))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₁ : 0 ≤ Real.sqrt C*N^(-1/3:ℝ) := by positivity
      have h₂ : 0 ≤ Real.sqrt (d/N) := Real.sqrt_nonneg _
      nlinarith only [h₁,h₂]
    _ = _ := by ring

end PeriodicAcoustic.Class45
