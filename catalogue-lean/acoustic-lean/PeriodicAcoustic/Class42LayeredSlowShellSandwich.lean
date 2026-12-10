import PeriodicAcoustic.Class44RankWeightedShell
import PeriodicAcoustic.Class38LayeredPhysicalShell

/-! The conductivity multiplier between physical layered channels
uses the exact difference of their squared first momenta. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class43 Class44

attribute [local instance] circleHaarMeasureSpace

/-- The exact field-entry sandwich between individual physical channels.
Both shells are taken from the same real fibre. -/
theorem physicalChannelShell_conductivitySandwich_le
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (k : Phase) (m n : ℤ) (E : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hΔ : 0 < |(2*Real.pi*((m+n:ℤ):ℝ)+k 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2|) :
    let S := physicalChannelShell A hA a ha hell hs k (E-L) (E+L) m
    let T := physicalChannelShell A hA a ha hell hs k (E-L) (E+L) (m+n)
    let M := (fieldEntryCLM A hA 1 1).comp (characterL2Mul (firstChannelCharacter n))
    ‖T.starProjection.comp (M.comp S.starProjection)‖ ≤
      2*L/|(2*Real.pi*((m+n:ℤ):ℝ)+k 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2| := by
  intro S T M
  apply shellCompression_opNorm_le_of_pairing S T M (by positivity)
  intro u hu v hv
  obtain ⟨hus,huc⟩ := (mem_physicalChannelShell_iff _ _ _ _ _ _ _ _ _ _ _).mp hu
  obtain ⟨hvs,hvc⟩ := (mem_physicalChannelShell_iff _ _ _ _ _ _ _ _ _ _ _).mp hv
  have h := layeredPhysical_shell_pairing_norm_le A hA a ha hell hs hdiag
    (k := k) (l := k) (fun _ _ => rfl) m n E hL hus hvs huc hvc
  dsimp only at h
  calc
    _ ≤ (2*L*‖v‖*‖u‖)/|(2*Real.pi*((m+n:ℤ):ℝ)+k 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2| := by
      apply (le_div_iff₀ hΔ).mpr
      rw [mul_comm]
      exact h
    _ = _ := by ring

/-- In the diagonal layered case the field entry is exactly multiplication
by `B(z)`. The phase difference is `w(2*q+w)` with no loss in the numerator. -/
theorem layeredSlowShellSandwich_le
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (d a : ℝ) (ha : 0 < a)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a)
    (b : TransversePhase) (m n : ℤ) (E : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    let q := b 0+2*Real.pi*(m:ℝ)
    let w := 2*Real.pi*(n:ℝ)
    let G := layeredTransverseMatrix B 0 F
    let A := stationaryField (fun _ => d) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
    let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
    let P (j : ℤ) := (physicalChannelShell A hA a ha hell hs (linkedPhase b 0 0)
      (E-L) (E+L) j).starProjection
    let M := continuousScalarL2Mul ⟨fun x : Cell => (B (x 2) : ℂ),
      Complex.continuous_ofReal.comp (hB.comp (continuous_apply 2))⟩
    0 < |w*(2*q+w)| →
    ‖(P (m+n)).comp (M.comp ((characterL2Mul (firstChannelCharacter n)).comp (P m)))‖ ≤
      2*L/|w*(2*q+w)| := by
  intro q w G A hA hs P M hsep
  let k := linkedPhase b 0 0
  have hk : k 1 = b 0 := by
    change b 0-(0:ℝ)*0 = b 0
    ring
  have hΔ : (2*Real.pi*((m+n:ℤ):ℝ)+k 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2 = w*(2*q+w) := by
    rw [hk,Int.cast_add]
    dsimp only [q,w]
    ring
  have hEntry (x : Cell) : A x 1 1 = B (x 2) := by
    change paddedTransverseMatrix d (G (transversePoint x)) (0 : Fin 2).succ (0 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  have hM : fieldEntryCLM A hA 1 1 = M := by
    ext u : 1
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae A hA 1 1 u,
      continuousScalarL2Mul_ae ⟨fun x : Cell => (B (x 2) : ℂ),
        Complex.continuous_ofReal.comp (hB.comp (continuous_apply 2))⟩ u] with x hx hx'
    rw [hEntry] at hx
    exact hx.trans hx'.symm
  have hΔpos : 0 < |(2*Real.pi*((m+n:ℤ):ℝ)+k 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2| := by
    rwa [hΔ]
  have h := physicalChannelShell_conductivitySandwich_le A hA a ha hell hs
    (stationary_layered_diagonal B F d) k m n E hL hΔpos
  dsimp only at h
  rw [hM,hΔ] at h
  exact h

end PeriodicAcoustic.Class42
