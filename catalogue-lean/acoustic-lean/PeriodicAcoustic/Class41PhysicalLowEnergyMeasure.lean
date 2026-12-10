import PeriodicAcoustic.Class41LowEnergyCirclePhaseArea
import PeriodicAcoustic.Class41LowEnergyOptical
import PeriodicAcoustic.Class41LayeredPhaseSelection

/-! The low-energy bad-phase area bound for the actual padded layered
physical shell, transported through the fixed optical chart. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- At low energy all physical bad phases of one dangerous winding
interval lie in a measurable envelope of area at most a constant times
`N^(2/3)/N`. The envelope works for any admissible axial padding. -/
theorem exists_layeredPhysicalLowEnergy_measure_bound
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {A L D wmin W Bmin Bmax : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D) (hwmin : 0 < wmin) (hW : 0 ≤ W)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hFpos : ∀ z, 0 < F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E w : ℝ,
      E ≤ A*(N:ℝ)^2 → wmin*N ≤ |w| → |w| ≤ W*N →
      ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (K*(N:ℝ)^(2/3:ℝ)/N) ∧
        ∀ b₁ ∈ Ioc 0 (2*Real.pi), ∀ b₂ ∈ Ioc 0 (2*Real.pi), ∀ m : ℤ,
          |b₁+2*Real.pi*(m:ℝ)+w/2| ≤ D*Real.sqrt (E+L+1)/N →
          ∀ (d : ℝ) (_hd : 0 ≤ d) (a₀ : ℝ) (ha₀ : 0 < a₀)
            (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀),
            E+L < d*(2*Real.pi)^2 →
            ∀ x ∈ paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
              hG hGsym d ha₀ hell ![b₁,b₂] 0 E L 0,
                firstChannelL2Projection m x ≠ 0 → (b₁,b₂) ∈ S := by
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
  have hBmax : 0 ≤ Bmax := (hBmin.le.trans (hBbounds 0).1).trans (hBbounds 0).2
  obtain ⟨K,hK,N₀,hN₀,hArea⟩ := exists_lowEnergy_shiftedCircle_phaseArea_bound 1 μ
    zero_lt_one hμ V U hV hU hVs hUs hA hL hD hwmin hW (mul_pos hμ hBmin)
    (mul_nonneg hμ.le hBmax) (fun z => (hBounds z).1) (fun z => (hBounds z).2)
    (by positivity : 0 < 2*Real.pi)
  refine ⟨K,hK,N₀,hN₀,?_⟩
  intro N hN E w hE hwlo hwhi
  obtain ⟨S,hS,hVol,hCover⟩ := hArea N hN E w hE hwlo hwhi
  refine ⟨S,hS,hVol,?_⟩
  intro b₁ hb₁ b₂ hb₂ m hNear d hd a₀ ha₀ hell hHi x hx hNZ
  obtain ⟨e,he,hWeak⟩ := layeredLow_physicalShell_eigenline B F hB hF hBs hFs hFpos d
    hG hGsym hG₀ hd ha₀ hell ![b₁,b₂] hHi m hx hNZ
  obtain ⟨heLo,heHi⟩ := abs_le.mp he
  refine hCover b₁ hb₁ b₂ hb₂ m hNear ⟨μ*e,⟨?_,?_⟩,hWeak⟩
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [heLo]) hμ.le
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [heHi]) hμ.le

/-- A finite family of fast winding labels has one small measurable
bad-phase envelope. Every phase in the period box outside this envelope
clears all its dangerous physical shell channels simultaneously. -/
theorem exists_layeredPhysicalLowEnergy_finite_measure_bound
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {A L D Bmin Bmax : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hFpos : ∀ z, 0 < F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    (R : Finset (Fin 4 → ℤ)) (hR : ∀ n ∈ R, n 0 ≠ 0) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E : ℝ,
      E ≤ A*(N:ℝ)^2 →
      ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (C*(N:ℝ)^(2/3:ℝ)/N) ∧
        ∀ b : TransversePhase, (∀ j, b j ∈ Ioc 0 (2*Real.pi)) → (b 0,b 1) ∉ S →
          LayeredDangerousChannelsClear B F hG hGsym
            (fun n : R => windingCharacterIndex N n 1) E L D N b := by
  classical
  obtain ⟨W,hW,Nseed,hWind⟩ := exists_physical_winding_bounds R hR
  obtain ⟨K,hK,Narea,hNarea,hArea⟩ := exists_layeredPhysicalLowEnergy_measure_bound
    B F hB hF hBs hFs hA hL hD Real.pi_pos hW.le hBmin hBbounds hFpos hG hGsym hG₀
  refine ⟨(Fintype.card R : ℝ)*K,by positivity,max Narea Nseed,
    hNarea.trans (le_max_left _ _),?_⟩
  intro N hN E hE
  have h1 : Narea ≤ N := (le_max_left _ _).trans hN
  have h2 : Nseed ≤ N := (le_max_right _ _).trans hN
  let wind (n : R) := windingCharacterIndex N n 1
  let w (n : R) := 2*Real.pi*(wind n:ℝ)
  have hEach (n : R) := hArea N h1 E (w n) hE (hWind N h2 n n.property).1 (hWind N h2 n n.property).2
  let S (n : R) := Classical.choose (hEach n)
  have hS (n : R) := Classical.choose_spec (hEach n)
  refine ⟨⋃ n, S n,MeasurableSet.iUnion (fun n => (hS n).1),?_,?_⟩
  · calc
      _ ≤ ∑' n, volume (S n) := measure_iUnion_le _
      _ = ∑ n, volume (S n) := tsum_fintype _
      _ ≤ ∑ _ : R, ENNReal.ofReal (K*(N:ℝ)^(2/3:ℝ)/N) := Finset.sum_le_sum fun n _ => (hS n).2.1
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp [mul_div_assoc, mul_assoc]
  · intro b hBox hAvoid n m hNear d hd a₀ ha₀ hell hHi
    ext1 x
    let H := paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
      hG hGsym d ha₀ hell b 0 E L 0
    change firstChannelL2Projection m (H.starProjection x) = 0
    by_contra hNZ
    have hb : (![b 0,b 1] : TransversePhase) = b := by
      funext j
      fin_cases j <;> rfl
    apply hAvoid
    exact mem_iUnion.mpr ⟨n,(hS n).2.2 (b 0) (hBox 0) (b 1) (hBox 1) m hNear
      d hd a₀ ha₀ hell hHi (H.starProjection x)
      (by simpa only [hb] using H.starProjection_apply_mem x) hNZ⟩

end PeriodicAcoustic.Class41
