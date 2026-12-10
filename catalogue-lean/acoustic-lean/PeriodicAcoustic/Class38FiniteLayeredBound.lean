import PeriodicAcoustic.Class38FiniteLayeredPanel
import PeriodicAcoustic.Class38LayeredBridgeBound
import PeriodicAcoustic.Class38PaddedTraceTails
import PeriodicAcoustic.Class37LayeredNoFlat

/-! The reciprocal tail bound for the exact layered envelope on any
ordered pair of padded physical transverse shells. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- A single padded shell-to-shell model at arbitrary source and
target labels, with the common first-phase clearance supplied. -/
theorem layeredFiniteHop_paddedShellBridge_opNorm_le
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (a : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => a) (layeredTransverseMatrix B 0 F) 0) a₀)
    (b : TransversePhase) (c₁ E : ℝ) {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ)
    (r t : ℤ) (γ : C(UnitAddCircle,ℂ)) (hγ : Summable (fourierCoeff γ))
    {N : ℕ} (hN : 2 ≤ N) (hd : 2*|((t-r : ℤ) : ℝ)*c₁| ≤ N)
    (hhigh : ∀ q : ℤ, q.natAbs < N → fourierCoeff γ q = 0)
    (hgap : ∀ m q : ℤ, κ*|((q : ℝ)+((t-r : ℤ) : ℝ)*c₁)| ≤
      |layeredFirstMomentum (b 0) c₁ t (m+q)^2-layeredFirstMomentum (b 0) c₁ r m^2|) :
    let G := layeredTransverseMatrix B 0 F
    let hG := layeredTransverseMatrix_continuous B 0 F hB continuous_const hF
    let hGsym := layeredTransverseMatrix_symmetric B 0 F
    let A := stationaryField (fun _ => a) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
    let Q (j : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b ![c₁,0] E L j).starProjection
    ‖layeredShellBridge (Q t) (Q r) (fieldEntryCLM A hA 1 1) γ‖ ≤
      (2*L/κ)*‖firstChannelEnvelopeL2 γ‖*Real.sqrt (8*((N-1 : ℕ) : ℝ)⁻¹) := by
  dsimp only
  let G := layeredTransverseMatrix B 0 F
  let hG := layeredTransverseMatrix_continuous B 0 F hB continuous_const hF
  let hGsym := layeredTransverseMatrix_symmetric B 0 F
  let A := stationaryField (fun _ => a) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
  let hs := stationaryField_symmetric (fun _ => a) G 0 hGsym
  let k := finiteLayeredHopPaddedPhase b c₁ r
  let l := finiteLayeredHopPaddedPhase b c₁ t
  have hsep (q : ℤ) (_ : N ≤ q.natAbs) (m : ℤ) :
      κ*|((q : ℝ)+((t-r : ℤ) : ℝ)*c₁)| ≤
        |(2*Real.pi*((m+q : ℤ) : ℝ)+l 1)^2-(2*Real.pi*(m : ℝ)+k 1)^2| := by
    rw [finiteLayeredHopPaddedPhase_firstMomentum,finiteLayeredHopPaddedPhase_firstMomentum]
    exact hgap m q
  have hmodel := layeredPhysicalShellBridge_add_opNorm_le A hA a₀ ha₀ hell hs
    (stationary_layered_diagonal B F a) (stationary_layered_passiveInvariant_first B 0 F a)
    (k := k) (l := l) (finiteLayeredHopPaddedPhase_eq_except_first b c₁ r t)
    E hL hκ γ hγ hN hd hhigh hsep (0 : CellL2 →L[ℂ] CellL2) (ε := 0) (by rw [norm_zero])
  simpa only [add_zero,realFibreSpectralShellProjection,paddedTransverseRowShell,
    finiteLayeredHopPaddedPhase,G,hG,hGsym,A,hA,hs,k,l] using hmodel

end PeriodicAcoustic.Class38

