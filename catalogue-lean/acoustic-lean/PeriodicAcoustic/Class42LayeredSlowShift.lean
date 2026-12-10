import PeriodicAcoustic.Class42LayeredSlowShellSandwich
import PeriodicAcoustic.Class42LayeredSlowPhaseAvoidance
import PeriodicAcoustic.Class44ChannelProjection
import PeriodicAcoustic.Class38LayeredPhysicalBridgeNorm

/-! The exact channel estimate controls the full shell shift when all
bounded source channels are empty. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class43 Class44

attribute [local instance] circleHaarMeasureSpace

private theorem abs_mul_slowShift_lower {q w R : ℝ}
    (hw : |w| ≤ R) (hq : R < |q|) : |w| * R ≤ |w*(2*q+w)| := by
  have htri := abs_sub_le (2*q+w) 0 w
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),sub_zero,zero_sub,abs_neg] at htri
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [hw,hq,htri]) (abs_nonneg _)

/-- If the bounded source channels are empty, the complete shell
compression of a conductivity-weighted hop satisfies the same exact
reciprocal bound as every surviving physical channel. -/
theorem layeredSlowShellShift_opNorm_le_of_channelEmpty
    (B F : UnitAddCircle → ℝ) (d a : ℝ) (ha : 0 < a)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a)
    (b : TransversePhase) (n : ℤ) (hn : n ≠ 0) (E : ℝ) {L R : ℝ} (hL : 0 ≤ L) :
    let w := 2*Real.pi*(n:ℝ)
    let G := layeredTransverseMatrix B 0 F
    let A := stationaryField (fun _ => d) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
    let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
    let k := linkedPhase b 0 0
    let P := realFibreSpectralShellProjection A hA a ha hell hs k (E-L) (E+L)
    let M := fieldEntryCLM A hA 1 1
    |w| ≤ R →
    (∀ m : ℤ, |b 0+2*Real.pi*(m:ℝ)| ≤ R →
      physicalChannelShell A hA a ha hell hs k (E-L) (E+L) m = ⊥) →
    ‖P.comp (M.comp ((characterL2Mul (firstChannelCharacter n)).comp P))‖ ≤
      2*L/(|w| * R) := by
  intro w G A hA hs k P M hR hEmpty
  have hw : 0 < |w| := abs_pos.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn))
  have hD : 0 < |w| * R := mul_pos hw (hw.trans_le hR)
  let S := realFibreSpectralShell A hA a ha hell hs k (E-L) (E+L)
  have hinv := stationary_layered_passiveInvariant_first B 0 F d
  have hP (m : ℤ) (u : CellL2) : firstChannelL2Projection m (P u) = P (firstChannelL2Projection m u) :=
    (firstChannelL2Projection_realFibreSpectralShell_commute A hA hinv a ha hell hs k (E-L) (E+L) m u).symm
  have hPn : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact S.norm_starProjection_apply_le u
  have hk : k 1 = b 0 := by
    change b 0-(0:ℝ)*0 = b 0
    ring
  apply opNorm_layeredFirstChannel_sandwich_le P P M n (by positivity) hP hP
    (firstChannelL2Projection_fieldEntryCLM_commute A hA 1 1 (hinv 1 1))
    (fun u v => S.starProjection_isSymmetric u v) hPn hPn
  intro m u v
  let U := P (firstChannelL2Projection m u)
  let V := P (firstChannelL2Projection (m+n) v)
  have hUs : U ∈ S := S.starProjection_apply_mem _
  have hVs : V ∈ S := S.starProjection_apply_mem _
  have hUc : physicalFirstChannel m U := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [U]
    rw [hP,firstChannelL2Projection_idempotent])
  have hVc : physicalFirstChannel (m+n) V := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [V]
    rw [hP,firstChannelL2Projection_idempotent])
  change ‖inner ℂ V (M (characterL2Mul (firstChannelCharacter n) U))‖ ≤
    (2*L/(|w| * R))*‖V‖*‖U‖
  by_cases hq : |b 0+2*Real.pi*(m:ℝ)| ≤ R
  · have hu : U ∈ physicalChannelShell A hA a ha hell hs k (E-L) (E+L) m :=
      (mem_physicalChannelShell_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hUs,hUc⟩
    have hU : U = 0 := by
      rwa [hEmpty m hq,Submodule.mem_bot] at hu
    simp [hU]
  · let q := b 0+2*Real.pi*(m:ℝ)
    have hΔ : (2*Real.pi*((m+n:ℤ):ℝ)+k 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2 = w*(2*q+w) := by
      rw [hk,Int.cast_add]
      dsimp only [q,w]
      ring
    have hsep := abs_mul_slowShift_lower hR (lt_of_not_ge hq)
    have hpair := layeredPhysical_shell_pairing_norm_le A hA a ha hell hs
      (stationary_layered_diagonal B F d) (k := k) (l := k) (fun _ _ => rfl)
      m n E hL hUs hVs hUc hVc
    dsimp only at hpair
    rw [hΔ] at hpair
    calc
      _ ≤ (2*L*‖V‖*‖U‖)/(|w| * R) := by
        apply (le_div_iff₀ hD).mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsep (norm_nonneg _)).trans hpair
      _ = _ := by ring

end PeriodicAcoustic.Class42
