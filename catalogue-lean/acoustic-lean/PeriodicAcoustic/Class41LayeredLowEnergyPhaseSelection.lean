import PeriodicAcoustic.Class41LayeredPhaseSelection
import PeriodicAcoustic.Class41LowEnergyMomentumRange
import PeriodicAcoustic.Class41LowEnergyOptical
import PeriodicAcoustic.Class41ShiftedCircleChannelWidth

/-! A single normalized-circle window count controls low-energy
phase clearance for the physical layered shell. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A center count over a window of linearly growing width, together with
the physical-to-circle reduction, clears every selected low-energy
dangerous interval. The last phase is fixed throughout. -/
theorem eventually_layeredLowEnergyGoodPhase_of_center_count
    (B F V U : UnitAddCircle → ℝ) (hV : Continuous V) (hU : Continuous U)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    {A L D μ κ bmin bmax b₂ : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hμ : 0 < μ) (hκ : 0 < κ) (hbmin : 0 < bmin)
    (hUmin : ∀ z, bmin ≤ U z) (hUmax : ∀ z, U z ≤ bmax)
    (R : Finset (Fin 4 → ℤ)) (hR : ∀ n ∈ R, n 0 ≠ 0)
    (hPresent : ∀ E b₁ (m : ℤ) (d : ℝ) (_hd : 0 ≤ d) (a : ℝ) (ha : 0 < a)
      (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
      E+L < d*(2*Real.pi)^2 →
      ∀ x ∈ paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
        hG hGsym d ha hell ![b₁,b₂] 0 E L 0,
          firstChannelL2Projection m x ≠ 0 →
            ∃ e ∈ Icc (E-L) (E+L), ShiftedCirclePresent b₂ κ
              ((b₁+2*Real.pi*(m:ℝ))^2) V U hV hU (μ*e))
    (hCount : ∀ C W : ℝ, 0 ≤ C → 0 ≤ W → ∃ K ≥ 0,
      ∀ᶠ N : ℕ in atTop, ∀ E ≥ (0:ℝ), E ≤ A*(N:ℝ)^2 →
      ∀ q₀ : ℝ, |q₀| ≤ W*N →
        let Q₀ := shiftedCircleQuadratic (β := b₂) κ (q₀^2) V U hV hU
        let lo := strictTrialCount Q₀ shiftedCircleMass (μ*E-μ*L-C*N)
        let hi := closedTrialCount Q₀ shiftedCircleMass (μ*E+μ*L+C*N)
        ((hi-lo : ℕ):ℝ) ≤ K*(N:ℝ)^(2/3:ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ E ≥ (0:ℝ), E ≤ A*(N:ℝ)^2 →
      ∃ b : TransversePhase, LayeredDangerousChannelsClear B F hG hGsym
        (fun n : R => windingCharacterIndex N n 1) E L D N b := by
  classical
  obtain ⟨W,hW,Nseed,hwind⟩ := exists_physical_winding_bounds R hR
  have hbmax : 0 ≤ bmax := (hbmin.le.trans (hUmin 0)).trans (hUmax 0)
  obtain ⟨C,hC,N₀,hN₀,hGeom⟩ := exists_lowEnergyDangerousWindow_bounds
    hA hL hD Real.pi_pos hW.le hbmax
  obtain ⟨K,hK,hKC⟩ := hCount C W hC hW.le
  have hL' : 0 ≤ μ*L := mul_nonneg hμ.le hL
  let M := K*(4*(μ*L)/(bmin*Real.pi))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  filter_upwards [eventually_ge_atTop Nseed,eventually_ge_atTop N₀,hKC,
    eventually_finite_unfoldedChannelMeasure_sum_lt (ι := R) hM
      (by positivity : 0 < 2*Real.pi)] with N hNseed hN hCountN hSize
  intro E hE hEA
  have hNposNat : 0 < N := (Nat.zero_lt_one.trans_le hN₀).trans_le hN
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hNposNat
  let wind (n : R) := windingCharacterIndex N n 1
  let w (n : R) := 2*Real.pi*(wind n:ℝ)
  let J (n : R) : Set ℝ := {q | |q+w n/2| ≤ D*Real.sqrt (E+L+1)/N}
  let S (n : R) : Set ℝ := shiftedCircleWindowSet b₂ κ (μ*E) (μ*L) (J n) V U hV hU
  have hVol (n : R) : volume (S n) ≤ ENNReal.ofReal (M*(N:ℝ)^(2/3:ℝ)/N) := by
    obtain ⟨hwlo,hwhi⟩ := hwind N hNseed n n.property
    obtain ⟨hSign,hAway,hDrift⟩ := hGeom N hN E (w n) hEA hwlo hwhi
    let q₀ := -w n/2
    let Q₀ := shiftedCircleQuadratic (β := b₂) κ (q₀^2) V U hV hU
    let lo := strictTrialCount Q₀ shiftedCircleMass (μ*E-μ*L-C*N)
    let hi := closedTrialCount Q₀ shiftedCircleMass (μ*E+μ*L+C*N)
    have hq₀ : |q₀| ≤ W*N := by
      dsimp only [q₀]
      rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hw : 0 ≤ |w n| := abs_nonneg _
      change |w n| ≤ W*N at hwhi
      linarith only [hwhi, hw]
    have hCount' : ((hi-lo : ℕ):ℝ) ≤ K*(N:ℝ)^(2/3:ℝ) := hCountN E hE hEA q₀ hq₀
    have hd : 0 < Real.pi*(N:ℝ)/4 := by positivity
    have hWidth := volume_shiftedCircleWindowSet_le (β := b₂) (κ := κ)
      (E := μ*E) (L := μ*L) (d := Real.pi*(N:ℝ)/4) (q₀ := q₀) (R := C*N)
      (J n) V U hV hU hκ hL' hd hbmin hUmin hUmax hSign hAway hDrift
    refine hWidth.trans (ENNReal.ofReal_le_ofReal ?_)
    change ((hi-lo : ℕ):ℝ)*((μ*L)/(bmin*(Real.pi*(N:ℝ)/4))) ≤ _
    calc
      _ ≤ (K*(N:ℝ)^(2/3:ℝ))*((μ*L)/(bmin*(Real.pi*(N:ℝ)/4))) :=
        mul_le_mul_of_nonneg_right hCount' (by positivity)
      _ = _ := by
        dsimp only [M]
        field_simp [hbmin.ne',Real.pi_pos.ne',hNpos.ne']
  refine Exists.imp (fun _ hb => hb.2.2)
    (exists_layeredGoodPhase_of_unfolded_badMomentum_bound
      B F hG hGsym wind E L D N b₂ S ?_ (hSize S hVol))
  intro n b₁ m hnear d hd a ha hell hhi x hx hNZ
  obtain ⟨e,he,hp⟩ := hPresent E b₁ m d hd a ha hell hhi x hx hNZ
  refine ⟨hnear,μ*e,⟨?_,?_⟩,hp⟩
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left he.1 hμ.le
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left he.2 hμ.le

/-- The fixed optical chart supplies the normalized circle equation in
the low-energy selection argument. Only the count for smooth unit
kinetic circle problems is taken as a premise. -/
theorem eventually_layeredWindingGoodPhase_of_smoothCircleCount
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {a Bmax Fhi L D : ℝ}
    (ha : 0 < a) (hBa : ∀ z, a ≤ B z) (hFa : ∀ z, a ≤ F z)
    (hBmax : ∀ z, B z ≤ Bmax) (hFmax : ∀ z, F z ≤ Fhi)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    (R : Finset (Fin 4 → ℤ)) (hR : ∀ n ∈ R, n 0 ≠ 0)
    (hCount : ∀ (V U : UnitAddCircle → ℝ) (hV : Continuous V) (hU : Continuous U),
      ContDiff ℝ ∞ (fun z : ℝ => V (z : UnitAddCircle)) →
      ContDiff ℝ ∞ (fun z : ℝ => U (z : UnitAddCircle)) →
      ∀ L' C W : ℝ, 0 ≤ L' → 0 ≤ C → 0 ≤ W → ∃ K ≥ 0,
        ∀ᶠ N : ℕ in atTop, ∀ e q₀ : ℝ, |q₀| ≤ W*N →
          let Q₀ := shiftedCircleQuadratic (β := 0) 1 (q₀^2) V U hV hU
          let lo := strictTrialCount Q₀ shiftedCircleMass (e-L'-C*N)
          let hi := closedTrialCount Q₀ shiftedCircleMass (e+L'+C*N)
          ((hi-lo : ℕ):ℝ) ≤ K*(N:ℝ)^(2/3:ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ E ≥ (0:ℝ), ∃ (b : TransversePhase) (d : ℝ), 0 ≤ d ∧
      ∃ hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a,
        E+L < d*(2*Real.pi)^2 ∧
        ∀ n ∈ R, ∀ m : ℤ,
          |b 0+2*Real.pi*(m:ℝ)+(2*Real.pi*(windingCharacterIndex N n 1:ℝ))/2| ≤
            D*Real.sqrt (E+L+1)/N →
          (firstChannelL2Projection m).comp
            (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
              hG hGsym d ha hell b 0 E L 0).starProjection = 0 := by
  have hBmaxPos := ha.trans_le ((hBa 0).trans (hBmax 0))
  refine eventually_layeredWindingGoodPhase_of_lowEnergy B F hB hF hBs hFs
    ha hBa hFa hBmaxPos hBmax hFmax hL hD hG hGsym hG₀ R hR ?_
  intro A hA
  let Fr (z : ℝ) := F (z : UnitAddCircle)
  let Br (z : ℝ) := B (z : UnitAddCircle)
  have hPer (P : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => P (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hFpos (z : UnitAddCircle) : 0 < F z := ha.trans_le (hFa z)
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
    (fun z : ℝ => ⟨hBa z,hBmax z⟩)
  refine eventually_layeredLowEnergyGoodPhase_of_center_count B F V U hV hU hG hGsym
    (b₂ := 0) hA.le hL hD hμ zero_lt_one (mul_pos hμ ha)
    (fun z => (hBounds z).1) (fun z => (hBounds z).2) R hR ?_ ?_
  · intro E b₁ m d hd a₀ ha₀ hell hhi x hx hNZ
    obtain ⟨e,he,hState⟩ := layeredLow_physicalShell_eigenline B F hB hF hBs hFs hFpos d
      hG hGsym hG₀ hd ha₀ hell ![b₁,0] hhi m hx hNZ
    obtain ⟨heLo,heHi⟩ := abs_le.mp he
    refine ⟨e,⟨?_,?_⟩,hState⟩
    · linarith only [heLo]
    · linarith only [heHi]
  · intro C W hC hW
    obtain ⟨K,hK,hKc⟩ := hCount V U hV hU hVs hUs (μ*L) C W (mul_nonneg hμ.le hL) hC hW
    exact ⟨K,hK,hKc.mono (fun N hN E _ _ q₀ hq₀ => hN (μ*E) q₀ hq₀)⟩

end PeriodicAcoustic.Class41
