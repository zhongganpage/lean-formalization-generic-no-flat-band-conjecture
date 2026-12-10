import PeriodicAcoustic.Class38LayeredPhysicalBridgeNorm
import PeriodicAcoustic.Class38LayeredPhysicalBridgeSum
import PeriodicAcoustic.Class38LayeredPhysicalShell

/-! The actual layered spectral shells satisfy the reciprocal shift bound.
The complete physical compression then has the same high-Fourier-tail
bound as the sequence model, also for infinite support. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A uniform squared-momentum separation on the first channels bounds
one character shift between the two actual layered spectral shells. -/
theorem layeredPhysicalShell_shift_opNorm_le
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (q : ℤ)
    (E : ℝ) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hsep : ∀ m : ℤ, δ ≤ |(2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2|) :
    let P := realFibreSpectralShellProjection A hA a ha hell hs l (E-L) (E+L)
    let Q := realFibreSpectralShellProjection A hA a ha hell hs k (E-L) (E+L)
    ‖P.comp ((fieldEntryCLM A hA 1 1).comp ((characterL2Mul (firstChannelCharacter q)).comp Q))‖ ≤ 2*L/δ := by
  let W := realFibreSpectralShell A hA a ha hell hs l (E-L) (E+L)
  let Z := realFibreSpectralShell A hA a ha hell hs k (E-L) (E+L)
  let P := realFibreSpectralShellProjection A hA a ha hell hs l (E-L) (E+L)
  let Q := realFibreSpectralShellProjection A hA a ha hell hs k (E-L) (E+L)
  let B := fieldEntryCLM A hA 1 1
  let C := characterL2Mul (firstChannelCharacter q)
  have hP (m : ℤ) (u : CellL2) : firstChannelL2Projection m (P u) = P (firstChannelL2Projection m u) :=
    (firstChannelL2Projection_realFibreSpectralShell_commute A hA hinv a ha hell hs l (E-L) (E+L) m u).symm
  have hQ (m : ℤ) (u : CellL2) : firstChannelL2Projection m (Q u) = Q (firstChannelL2Projection m u) :=
    (firstChannelL2Projection_realFibreSpectralShell_commute A hA hinv a ha hell hs k (E-L) (E+L) m u).symm
  have hPn : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact W.norm_starProjection_apply_le u
  have hQn : ‖Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact Z.norm_starProjection_apply_le u
  change ‖P.comp (B.comp (C.comp Q))‖ ≤ 2*L/δ
  apply opNorm_layeredFirstChannel_sandwich_le P Q B q (by positivity) hP hQ
    (firstChannelL2Projection_fieldEntryCLM_commute A hA 1 1 (hinv 1 1))
    (fun u v => W.starProjection_isSymmetric u v) hPn hQn
  intro m u v
  let U := Q (firstChannelL2Projection m u)
  let V := P (firstChannelL2Projection (m+q) v)
  have hUs : U ∈ Z := Z.starProjection_apply_mem _
  have hVs : V ∈ W := W.starProjection_apply_mem _
  have hUc : physicalFirstChannel m U := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [U]
    rw [hQ,firstChannelL2Projection_idempotent])
  have hVc : physicalFirstChannel (m+q) V := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [V]
    rw [hP,firstChannelL2Projection_idempotent])
  have h := layeredPhysical_shell_pairing_norm_le A hA a ha hell hs hdiag hli m q E hL hUs hVs hUc hVc
  dsimp only at h
  change ‖inner ℂ V (B (C U))‖ ≤ (2*L/δ)*‖V‖*‖U‖
  calc
    _ ≤ (2*L*‖V‖*‖U‖)/δ := (le_div_iff₀ hδ).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (hsep m) (norm_nonneg _)).trans h)
    _ = _ := by ring

/-- The full physical shell-to-shell norm for a layered Fourier envelope.
The positive separation constant is allowed to depend on the phase strip.
The estimate also covers a separate bounded perturbation. -/
theorem layeredPhysicalShellBridge_add_opNorm_le
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i)
    (E : ℝ) {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ)
    (γ : C(UnitAddCircle, ℂ)) (hγ : Summable (fourierCoeff γ))
    {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : 2*|d| ≤ N)
    (hhigh : ∀ q : ℤ, q.natAbs < N → fourierCoeff γ q = 0)
    (hsep : ∀ q : ℤ, N ≤ q.natAbs → ∀ m : ℤ,
      κ*|(q:ℝ)+d| ≤ |(2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2|)
    (U : CellL2 →L[ℂ] CellL2) {ε : ℝ} (hU : ‖U‖ ≤ ε) :
    let P := realFibreSpectralShellProjection A hA a ha hell hs l (E-L) (E+L)
    let Q := realFibreSpectralShellProjection A hA a ha hell hs k (E-L) (E+L)
    ‖layeredShellBridge P Q (fieldEntryCLM A hA 1 1) γ+U‖ ≤
      (2*L/κ)*‖firstChannelEnvelopeL2 γ‖*Real.sqrt (8*((N-1 : ℕ) : ℝ)⁻¹)+ε := by
  dsimp only
  apply layeredShellBridge_add_opNorm_le _ _ _ U γ hγ hN hd (by positivity) hU hhigh
  intro q hq
  have habs : 0 < |(q : ℝ)+d| := by
    have hcast : (N : ℝ) ≤ (q.natAbs : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_natAbs,Int.cast_abs] at hcast
    have htri := abs_add_le ((q : ℝ)+d) (-d)
    rw [add_neg_cancel_right,abs_neg] at htri
    have hc : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hcast,htri,hd,hc]
  calc
    _ ≤ 2*L/(κ*|(q : ℝ)+d|) := layeredPhysicalShell_shift_opNorm_le A hA a ha hell hs hdiag hinv hli q E hL
      (mul_pos hκ habs) (hsep q hq)
    _ = (2*L/κ)*|(q : ℝ)+d|⁻¹ := by rw [div_mul_eq_div_div,div_eq_mul_inv (2*L/κ)]

end PeriodicAcoustic.Class38
