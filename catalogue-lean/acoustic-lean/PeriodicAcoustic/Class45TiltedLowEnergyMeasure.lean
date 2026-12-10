import PeriodicAcoustic.Class45TiltedShellIncidence
import PeriodicAcoustic.Class45LowEnergyVariablePhase
import PeriodicAcoustic.Class41LowEnergyOptical

/-! The low-energy phase envelope for the mixed layered physical shell
allows an arbitrary first-momentum interval away from zero. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem shell_congr
    {A B : Field} (heq : A = B) {hA : BoundedField A} {hB : BoundedField B}
    {a : ℝ} {ha : 0 < a} {hAell : RealElliptic A a} {hBell : RealElliptic B a}
    {hAs : ∀ x i j, A x i j = A x j i} {hBs : ∀ x i j, B x i j = B x j i}
    {k l : Phase} (hk : k = l) (lo hi : ℝ) :
    realFibreSpectralShell A hA a ha hAell hAs k lo hi =
      realFibreSpectralShell B hB a ha hBell hBs l lo hi := by
  subst B
  subst l
  rfl

private theorem diagonalTilt (d : ℝ) (B F : UnitAddCircle → ℝ) :
    tiltedLayeredField (fun _ => d) B F 0 =
      stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0 := by
  have hB : (fun z => B z+(0:ℝ)^2*F z) = B := by funext z; simp
  have hJ : (fun z => (0:ℝ)*F z) = (0 : UnitAddCircle → ℝ) := by funext z; simp
  rw [tiltedLayeredField,hB,hJ]

set_option maxHeartbeats 1400000 in
/-- Low-energy geometric bound for the actual mixed physical shell.
For a channel interval away from zero by b, its center-window drift R
gives an exceptional area at most C(N^(2/3)+√R)/b. -/
theorem exists_tiltedPhysicalLowEnergy_measure_bound
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {L W Bmin Bmax : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hFpos : ∀ z, 0 < F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K ≥ 0, ∀ (N E q₀ R b c : ℝ), 1 ≤ N → |q₀| ≤ W*N → 0 ≤ R → 0 < b →
      ∀ J : Set ℝ, MeasurableSet J →
        (∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) → (∀ q ∈ J, b ≤ |q|) →
        (∀ q ∈ J, |q^2-q₀^2| * Bmax ≤ R) →
        ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
          volume S ≤ ENNReal.ofReal (K*(N^(2/3:ℝ)+Real.sqrt R)/b) ∧
          ∀ (z : ℝ × ℝ), z.1 ∈ Ioc 0 (2*Real.pi) → z.2 ∈ Ioc 0 (2*Real.pi) →
            ∀ m : ℤ, z.1+2*Real.pi*(m:ℝ) ∈ J →
            ∀ (d : ℝ), 0 ≤ d → E+L < d*(2*Real.pi)^2 →
            ∀ {a a₀ : ℝ} (ha : 0 < a) (_ha₀ : 0 < a₀)
              (hell : RealElliptic (tiltedLayeredField (fun _ => d) B F c) a)
              (_hell₀ : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀)
              (hA : BoundedField (tiltedLayeredField (fun _ => d) B F c))
              (hAs : ∀ x i j, tiltedLayeredField (fun _ => d) B F c x i j =
                tiltedLayeredField (fun _ => d) B F c x j i),
              ∀ x ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => d) B F c)
                hA a ha hell hAs (linkedPhase ![z.1,z.2] 0 0) (E-L) (E+L),
                firstChannelL2Projection m x ≠ 0 → z ∈ S := by
  let Fr (z : ℝ) := F (z : UnitAddCircle)
  let Br (z : ℝ) := B (z : UnitAddCircle)
  have hPer (P : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => P (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hFrpos (z : ℝ) : 0 < Fr z := hFpos z
  let μ := layeredLowOpticalScale Fr
  have hμ : 0 < μ := layeredLowOpticalScale_pos Fr hFs.continuous hFrpos
  let V := layeredLowCircleCorrection Fr hFs (hPer F) hFrpos
  let U := layeredLowCircleB Fr Br hFs (hPer F) hFrpos
  let hV := layeredLowCircleCorrection_continuous Fr hFs (hPer F) hFrpos
  let hU := layeredLowCircleB_continuous Fr Br hFs hBs (hPer F) (hPer B) hFrpos
  have hVs := layeredLowCircleCorrection_smooth_lift Fr hFs (hPer F) hFrpos
  have hUs := layeredLowCircleB_smooth_lift Fr Br hFs hBs (hPer F) (hPer B) hFrpos
  have hBounds := layeredLowCircleB_bounds Fr Br hFs (hPer F) (hPer B) hFrpos
    (fun z : ℝ => hBbounds z)
  obtain ⟨K₀,hK₀,hArea⟩ := exists_tilted_shiftedCircle_variablePhaseArea 1 zero_lt_one V U
    hV hU hVs hUs (mul_nonneg hμ.le hL) hW (mul_pos hμ hBmin)
    (fun z => (hBounds z).1) (fun z => (hBounds z).2)
  let C := max 1 (Real.sqrt μ)
  let K := 2*Real.pi*K₀*C*((μ*L+1)/(μ*Bmin))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro N E q₀ R b c hN hq₀ hR hb J hJ hSign hAway hDrift
  have hOptDrift (q : ℝ) (hq : q ∈ J) : |q^2-q₀^2| * (μ*Bmax) ≤ μ*R := by
    rw [show |q^2-q₀^2| * (μ*Bmax) = μ*(|q^2-q₀^2| * Bmax) by ring]
    exact mul_le_mul_of_nonneg_left (hDrift q hq) hμ.le
  obtain ⟨S,hS,hVol,hCover⟩ := hArea N (μ*E) q₀ (μ*R) b c hN hq₀
    (mul_nonneg hμ.le hR) hb J hJ hSign hAway hOptDrift
  have hVol' : volume S ≤ ENNReal.ofReal (K*(N^(2/3:ℝ)+Real.sqrt R)/b) := by
    refine hVol.trans (ENNReal.ofReal_le_ofReal ?_)
    have hSum : N^(2/3:ℝ)+Real.sqrt (μ*R) ≤ C*(N^(2/3:ℝ)+Real.sqrt R) := by
      rw [Real.sqrt_mul hμ.le,mul_add]
      exact add_le_add
        (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_left 1 (Real.sqrt μ))
              (Real.rpow_nonneg (zero_le_one.trans hN) (2/3)))
        (mul_le_mul_of_nonneg_right (le_max_right 1 (Real.sqrt μ)) (Real.sqrt_nonneg _))
    have hμb : 0 < μ*Bmin := mul_pos hμ hBmin
    calc
      _ ≤ 2*Real.pi*K₀*(C*(N^(2/3:ℝ)+Real.sqrt R))*((μ*L+1)/(μ*Bmin*b)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [K]
        field_simp [hμb.ne',hb.ne']
  refine ⟨S,hS,hVol',?_⟩
  intro z hz₁ hz₂ m hq d hd hPad a a₀ ha ha₀ hell hell₀ hA hAs x hx hm
  let q := z.1+2*Real.pi*(m:ℝ)
  let η := z.2+c*q
  let b' : TransversePhase := ![z.1,η]
  let G := layeredTransverseMatrix B 0 F
  let A₀ := stationaryField (fun _ => d) G 0
  let A' := tiltedLayeredField (fun _ => d) B F 0
  let k := linkedPhase ![z.1,z.2] 0 0
  have hEq : A' = A₀ := diagonalTilt d B F
  let hb₀ := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let hbS := stationaryField_symmetric (fun _ => d) G 0 hGsym
  have hA' : BoundedField A' := hEq.symm ▸ hb₀
  have hAs' : ∀ x i j, A' x i j = A' x j i := hEq.symm ▸ hbS
  have hell' : RealElliptic A' a₀ := hEq.symm ▸ hell₀
  have hMem := tiltedShell_firstChannel_mem_diagonalShell d B F c hA hA' ha ha₀
    hell hell' hAs hAs' k m (E-L) (E+L) hx
  have hPhase : tiltedChannelPhase k c m = linkedPhase (shiftedTransversePhase b' 0 0) 0 0 := by
    have h1 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 1 = f 0 := rfl
    have h2 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 2 = f 1 := rfl
    funext i
    fin_cases i <;>
      simp [k,q,η,b',tiltedChannelPhase,linkedPhase,shiftedTransversePhase,h1,h2,add_comm]
  have hShell := shell_congr hEq (hA := hA') (hB := hb₀) (ha := ha₀) (hAell := hell') (hBell := hell₀)
    (hAs := hAs') (hBs := hbS) hPhase (E-L) (E+L)
  have hx₀ : firstChannelL2Projection m x ∈ paddedTransverseRowShell G hG hGsym
      d ha₀ hell₀ b' 0 E L 0 := by
    rw [hShell] at hMem
    exact hMem
  have hm₀ : firstChannelL2Projection m (firstChannelL2Projection m x) ≠ 0 := by
    rwa [firstChannelL2Projection_idempotent]
  obtain ⟨e,he,hWeak⟩ := layeredLow_physicalShell_eigenline B F hB hF hBs hFs hFpos d
    hG hGsym hG₀ hd ha₀ hell₀ b' hPad m hx₀ hm₀
  obtain ⟨heLo,heHi⟩ := abs_le.mp he
  refine hCover z.1 hz₁ z.2 hz₂ m hq ⟨μ*e,⟨?_,?_⟩,hWeak⟩
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [heLo]) hμ.le
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [heHi]) hμ.le

end PeriodicAcoustic.Class45

