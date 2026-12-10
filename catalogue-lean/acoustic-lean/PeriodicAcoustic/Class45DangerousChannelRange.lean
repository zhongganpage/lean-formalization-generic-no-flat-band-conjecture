import PeriodicAcoustic.Class41DangerousChannelRange

/-! The dangerous interval for two independent fast scales remains away
from zero momentum at low energy and below the potential barrier term
at high energy. The factor d represents M+1. -/

namespace PeriodicAcoustic.Class45

open Set

/-- The two geometric restrictions admit one positive ratio of the
fast rates. This choice precedes the choice of the winding cutoff. -/
theorem exists_twoFastDangerousRatio {A L D B wmin : ℝ} (hD : 0 ≤ D) (hwmin : 0 < wmin) :
    ∃ ε > 0, D*(Real.sqrt (A+L+1)+ε)*ε ≤ wmin/4 ∧
      4*Real.sqrt B*(D*(2*ε+ε^2)) ≤ 1 := by
  let U := D*(Real.sqrt (A+L+1)+1)
  let V := 12*Real.sqrt B*D
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let ε := min 1 (min (wmin/(4*(U+1))) (1/(V+1)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεU : ε ≤ wmin/(4*(U+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hεV : ε ≤ 1/(V+1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,?_,?_⟩
  · have hC : D*(Real.sqrt (A+L+1)+ε) ≤ U :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hε1) hD
    calc
      _ ≤ U*ε := mul_le_mul_of_nonneg_right hC hε.le
      _ ≤ (U+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ ≤ (U+1)*(wmin/(4*(U+1))) :=
        mul_le_mul_of_nonneg_left hεU (by positivity)
      _ = wmin/4 := by field_simp
  · have hε2 : ε^2 ≤ ε := by
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hε1 hε.le
    calc
      _ ≤ 4*Real.sqrt B*(D*(3*ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hε2]) hD) (by positivity)
      _ = V*ε := by dsimp [V]; ring
      _ ≤ (V+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ ≤ (V+1)*(1/(V+1)) := mul_le_mul_of_nonneg_left hεV (by positivity)
      _ = 1 := by field_simp

/-- The half-width predicted by the compensated commutator. -/
noncomputable def dangerousRadius (D d N E L : ℝ) : ℝ :=
  D*(d*Real.sqrt (E+L+1)+d^2)/N

theorem dangerousRadius_lowEnergy_le
    {D d N E L A ε : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hN : 1 ≤ N)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : E ≤ A*N^2) (hdN : d ≤ ε*N) :
    dangerousRadius D d N E L ≤ D*(Real.sqrt (A+L+1)+ε)*d := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hRoot : Real.sqrt (E+L+1) ≤ Real.sqrt (A+L+1)*N := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (A+L+1)*N by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ A+L+1 by positivity)]
    have hN2 : 1 ≤ N^2 := by nlinarith only [hN,sq_nonneg (N-1)]
    have hh : L+1 ≤ (L+1)*N^2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hN2 (show 0 ≤ L+1 by positivity)
    nlinarith only [hE,hh]
  apply (div_le_iff₀ hNpos).mpr
  calc
    _ = D*d*(Real.sqrt (E+L+1)+d) := by ring
    _ ≤ D*d*(Real.sqrt (A+L+1)*N+ε*N) :=
      mul_le_mul_of_nonneg_left (add_le_add hRoot hdN) (mul_nonneg hD hd)
    _ = _ := by ring

/-- At low energy the dangerous first-channel momenta stay a fixed
fraction of N away from zero, once M+1 is small relative to N. -/
theorem dangerousChannel_lowEnergy_abs_ge
    {D d N E L A ε q w wmin : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hN : 1 ≤ N)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : E ≤ A*N^2) (hdN : d ≤ ε*N)
    (hε : 0 ≤ ε)
    (hsmall : D*(Real.sqrt (A+L+1)+ε)*ε ≤ wmin/4)
    (hw : wmin*N ≤ |w|) (hq : |q+w/2| ≤ dangerousRadius D d N E L) :
    wmin*N/4 ≤ |q| := by
  have hWidth :=
    (dangerousRadius_lowEnergy_le hD hd hN hA hL hE hdN).trans
      ((mul_le_mul_of_nonneg_left hdN (show 0 ≤ D*(Real.sqrt (A+L+1)+ε) by positivity)).trans
        (show D*(Real.sqrt (A+L+1)+ε)*(ε*N) ≤ (wmin/4)*N by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hN)))
  have htriangle : |w|/2 ≤ |q+w/2|+|q| := by
    simpa only [add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))] using
      abs_sub (q+w/2) q
  nlinarith only [hWidth,htriangle,hq,hw]

theorem dangerousRadius_highEnergy_le
    {D d N E L ε : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hN : 0 < N)
    (hL : 0 ≤ L) (hEL : L+1 ≤ E) (hNE : N^2 ≤ E)
    (hε : 0 ≤ ε) (hdN : d ≤ ε*N) :
    dangerousRadius D d N E L ≤ D*(2*ε+ε^2)*Real.sqrt E := by
  have hE : 0 ≤ E := by linarith only [hL,hEL]
  have hRoot : Real.sqrt (E+L+1) ≤ 2*Real.sqrt E := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*Real.sqrt E by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,Real.sq_sqrt hE]
    linarith only [hEL,hE]
  have hNroot : N ≤ Real.sqrt E := by
    simpa only [Real.sqrt_sq hN.le] using Real.sqrt_le_sqrt hNE
  have hmul : d*Real.sqrt (E+L+1) ≤ (ε*N)*(2*Real.sqrt E) :=
    mul_le_mul hdN hRoot (Real.sqrt_nonneg _) (by positivity)
  have hsq : d^2 ≤ (ε*N)^2 := (sq_le_sq₀ hd (by positivity)).mpr hdN
  have hsq' : (ε*N)^2 ≤ ε^2*N*Real.sqrt E := by
    rw [mul_pow,pow_two N,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hNroot (by positivity)
  unfold dangerousRadius
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ D*((ε*N)*(2*Real.sqrt E)+ε^2*N*Real.sqrt E) :=
      mul_le_mul_of_nonneg_left (add_le_add hmul (hsq.trans hsq')) hD
    _ = _ := by ring

/-- The high-energy dangerous channels are in a uniform above-barrier
region for the energy-dependent optical chart. -/
theorem dangerousChannel_highEnergy_quadratic_le_quarter
    {B D d W N E L ε q w : ℝ} (hB : 0 < B) (hD : 0 ≤ D) (hd : 0 ≤ d) (hW : 0 ≤ W)
    (hN : 0 < N) (hL : 0 ≤ L) (hEL : L+1 ≤ E) (hNE : N^2 ≤ E)
    (hε : 0 ≤ ε) (hdN : d ≤ ε*N)
    (hE : 4*B*W^2*N^2 ≤ E) (hWidth : 4*Real.sqrt B*(D*(2*ε+ε^2)) ≤ 1)
    (hw : |w| ≤ W*N) (hq : |q+w/2| ≤ dangerousRadius D d N E L) :
    q^2*B ≤ E/4 := by
  have hE0 : 0 ≤ E := by linarith
  have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hRootW : 2*Real.sqrt B*W*N ≤ Real.sqrt E := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hE0]
    simpa only [mul_pow,Real.sq_sqrt hB.le,show (2 : ℝ)^2 = 4 by norm_num] using hE
  have hw2 : |w|/2 ≤ Real.sqrt E/(4*Real.sqrt B) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*Real.sqrt B)).mpr
    calc
      _ = (2*Real.sqrt B)*|w| := by ring
      _ ≤ (2*Real.sqrt B)*(W*N) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ Real.sqrt E := by simpa only [mul_assoc] using hRootW
  have hRadius : dangerousRadius D d N E L ≤ Real.sqrt E/(4*Real.sqrt B) := by
    apply (dangerousRadius_highEnergy_le hD hd hN hL hEL hNE hε hdN).trans
    apply (le_div_iff₀ (by positivity : 0 < 4*Real.sqrt B)).mpr
    calc
      _ = (4*Real.sqrt B*(D*(2*ε+ε^2)))*Real.sqrt E := by ring
      _ ≤ 1*Real.sqrt E := mul_le_mul_of_nonneg_right hWidth (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have habs : |q| ≤ Real.sqrt E/(2*Real.sqrt B) := by
    calc
      _ = |q+w/2-w/2| := by rw [add_sub_cancel_right]
      _ ≤ |q+w/2|+|w/2| := abs_sub _ _
      _ ≤ Real.sqrt E/(4*Real.sqrt B)+Real.sqrt E/(4*Real.sqrt B) := by
        rw [abs_div,abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
        exact add_le_add (hq.trans hRadius) hw2
      _ = _ := by ring
  have hsquared :=
    (sq_le_sq₀ (abs_nonneg q) (show 0 ≤ Real.sqrt E/(2*Real.sqrt B) by positivity)).mpr habs
  rw [sq_abs] at hsquared
  calc
    _ ≤ (Real.sqrt E/(2*Real.sqrt B))^2*B := mul_le_mul_of_nonneg_right hsquared hB.le
    _ = E/4 := by
      rw [div_pow,mul_pow,Real.sq_sqrt hE0,Real.sq_sqrt hB.le]
      field_simp [hB.ne']
      all_goals ring

end PeriodicAcoustic.Class45

