import PeriodicAcoustic.Class44BlockShellNorm
import PeriodicAcoustic.Class44ChannelProjection
import PeriodicAcoustic.Class44PaddedShellFiniteChannels
import PeriodicAcoustic.Class44RowFourierShell

/-! A square sum of actual channel blocks controls a padded layered shell. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

/-- The operator norm squared of the padded physical shell compression
is bounded by the sum of squares over its actual channel blocks. -/
theorem exists_paddedLayeredShell_compression_sq_le
    (B F : UnitAddCircle → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀)
    (b c : TransversePhase) {E L : ℝ} (hpad : E+L < p*(2*Real.pi)^2)
    (M : CellL2 →L[ℂ] CellL2) :
    let G := layeredTransverseMatrix B 0 F
    let A := stationaryField (fun _ => p) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => p) G 0 continuous_const hG)
    let hs := stationaryField_symmetric (fun _ => p) G 0 hGsym
    let k (b : TransversePhase) := linkedPhase (shiftedTransversePhase b 0 0) 0 0
    let P (b : TransversePhase) := paddedTransverseRowShell G hG hGsym p ha₀ hell b 0 E L 0
    let P₁ (b : TransversePhase) (m : ℤ) := physicalChannelShell A hA a₀ ha₀ hell hs (k b) (E-L) (E+L) m
    ∃ I J : Finset ℤ,
      ‖(P c).starProjection.comp (M.comp (P b).starProjection)‖^2 ≤
        ∑ n ∈ I, ∑ m ∈ J, shellHilbertSchmidtSq (P₁ b m) (P₁ c n) M := by
  intro G A hA hs k P P₁
  obtain ⟨I,hI⟩ := exists_paddedLayeredShell_finite_firstChannels B F p hp hG hGsym hG₀ ha₀ hell c hpad
  obtain ⟨J,hJ⟩ := exists_paddedLayeredShell_finite_firstChannels B F p hp hG hGsym hG₀ ha₀ hell b hpad
  have hmem (d : TransversePhase) (m : ℤ) (v : CellL2) :
      firstChannelL2Projection m ((P d).starProjection v) ∈ P₁ d m := by
    have he := physicalChannelShell_starProjection_eq A hA
      (stationary_layered_passiveInvariant_first B 0 F p) a₀ ha₀ hell hs (k d) (E-L) (E+L) m
    change (P₁ d m).starProjection = (firstChannelL2Projection m).comp (P d).starProjection at he
    rw [← ContinuousLinearMap.comp_apply, ← he]
    exact (P₁ d m).starProjection_apply_mem v
  have hnorm := shellCompression_le_channelHilbertSchmidtSum (P b) (P c) I J (P₁ b) (P₁ c) M
    (hmem b) (hmem c)
    (fun m hm u => by
      change ((firstChannelL2Projection m).comp (P b).starProjection) u = 0
      rw [hJ m hm, zero_apply])
    (fun n hn v => by
      change ((firstChannelL2Projection n).comp (P c).starProjection) v = 0
      rw [hI n hn, zero_apply])
  have hnonneg : 0 ≤ ∑ n ∈ I, ∑ m ∈ J, shellHilbertSchmidtSq (P₁ b m) (P₁ c n) M :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact ⟨I,J,(pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hnonneg)⟩

/-- Reindex the nonnegative finite matrix sum by displacement and source
channel. This counts every ordered pair even when their shifts coincide. -/
theorem ofReal_finset_channelPairSum_le_hopSum
    (I J : Finset ℤ) (C : ℤ → ℤ → ℝ) (hC : ∀ n m, 0 ≤ C n m) :
    ENNReal.ofReal (∑ n ∈ I, ∑ m ∈ J, C n m) ≤
      ∑' h : ℤ, ∑' m : ℤ, ENNReal.ofReal (C (m+h) m) := by
  let f (r : ℤ × ℤ) := ENNReal.ofReal (C r.1 r.2)
  let e : (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun (h,m) => (m+h,m)
      invFun := fun (n,m) => (n-m,m)
      left_inv := fun (h,m) => by simp [add_comm m h]
      right_inv := fun (n,m) => by simp [add_comm m (n-m)] }
  have hsum : ENNReal.ofReal (∑ n ∈ I, ∑ m ∈ J, C n m) = ∑ r ∈ I ×ˢ J, f r := by
    rw [Finset.sum_product, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hC _ _))]
    exact Finset.sum_congr rfl (fun n _ => ENNReal.ofReal_sum_of_nonneg (fun m _ => hC n m))
  rw [hsum]
  refine (ENNReal.sum_le_tsum (I ×ˢ J)).trans_eq ?_
  rw [← e.tsum_eq f, ENNReal.tsum_prod']
  rfl

/-- Extract each exact Fourier multiplier in the physical row and sum over
source labels and shifts. The spectral projections here are those of the
actual padded layered fibre. -/
theorem paddedLayeredShell_rowCompression_sq_le_fourierSum
    (B F : UnitAddCircle → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀)
    (b c : TransversePhase) {E L : ℝ} (hpad : E+L < p*(2*Real.pi)^2)
    (e : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    let G := layeredTransverseMatrix B 0 F
    let A := stationaryField (fun _ => p) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => p) G 0 continuous_const hG)
    let hs := stationaryField_symmetric (fun _ => p) G 0 hGsym
    let k (b : TransversePhase) := linkedPhase (shiftedTransversePhase b 0 0) 0 0
    let P (b : TransversePhase) := paddedTransverseRowShell G hG hGsym p ha₀ hell b 0 E L 0
    let P₁ (b : TransversePhase) (m : ℤ) := physicalChannelShell A hA a₀ ha₀ hell hs (k b) (E-L) (E+L) m
    ENNReal.ofReal (‖(P c).starProjection.comp
      ((continuousScalarL2Mul (rowTransverseSymbol e)).comp (P b).starProjection)‖^2) ≤
      ∑' h : ℤ, ∑' m : ℤ, ENNReal.ofReal
        (shellHilbertSchmidtSq (P₁ b m) (P₁ c (m+h))
          ((continuousScalarL2Mul (rowLastSymbol (rowFourierCoefficient e h))).comp
            (characterL2Mul (![0,h,0] : Index)))) := by
  intro G A hA hs k P P₁
  let M := continuousScalarL2Mul (rowTransverseSymbol e)
  let C (n m : ℤ) := shellHilbertSchmidtSq (P₁ b m) (P₁ c n) M
  have hC (n m : ℤ) : 0 ≤ C n m := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨I,J,h⟩ := exists_paddedLayeredShell_compression_sq_le B F p hp hG hGsym hG₀
    ha₀ hell b c hpad M
  change ‖(P c).starProjection.comp (M.comp (P b).starProjection)‖^2 ≤
    ∑ n ∈ I, ∑ m ∈ J, C n m at h
  have hSupport (d : TransversePhase) (m : ℤ) (u : CellL2) (hu : u ∈ P₁ d m) :
      axialL2Projection 0 u = u ∧ firstChannelL2Projection m u = u := by
    obtain ⟨hW,hchan⟩ := (mem_physicalChannelShell_iff A hA a₀ ha₀ hell hs
      (k d) (E-L) (E+L) m u).mp hu
    exact ⟨paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ hp ha₀ hell d 0 hpad 0 hW,
      (firstChannelL2Projection_eq_self_iff _ _).mpr hchan⟩
  refine ((ENNReal.ofReal_le_ofReal h).trans (ofReal_finset_channelPairSum_le_hopSum I J C hC)).trans_eq ?_
  apply tsum_congr
  intro q
  apply tsum_congr
  intro m
  exact congrArg ENNReal.ofReal (shellHilbertSchmidtSq_rowTransverseSymbol_eq_fourierBlock
    (P₁ b m) (P₁ c (m+q)) e m q (hSupport b m) (hSupport c (m+q)))

end PeriodicAcoustic.Class44
