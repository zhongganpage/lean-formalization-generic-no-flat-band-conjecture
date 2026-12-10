import PeriodicAcoustic.Class44HighEnergyRankCircle
import PeriodicAcoustic.Class44HighEnergyRankAverage
import PeriodicAcoustic.Class44LowEnergyRankPaddedLift

/-! The actual fixed-first-channel physical shell satisfies the
above-barrier optical rank estimate and its phase average. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff BigOperators InnerProductSpace ENNReal

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem paddedCircleGraphLift_mass (k : Phase) (m : ℤ) (v u : ShiftedCircleGraph (k 2)) :
    inner ℂ (shiftedCircleValue (k 2) v) (shiftedCircleValue (k 2) u) =
      inner ℂ (formGraphValue k (paddedCirclePhysicalGraphLift k m v))
        (formGraphValue k (paddedCirclePhysicalGraphLift k m u)) := by
  have he := paddedChannelGraphEquiv_inner k m ((paddedChannelGraphEquiv k m).symm v)
    ((paddedChannelGraphEquiv k m).symm u)
  simpa only [LinearEquiv.apply_symm_apply,paddedCirclePhysicalGraphLift,LinearMap.comp_apply,
    Submodule.subtype_apply,LinearEquiv.coe_toLinearMap] using he

private theorem paddedCircleGraphLift_norm (k : Phase) (m : ℤ) (u : ShiftedCircleGraph (k 2)) :
    ‖formGraphValue k (paddedCirclePhysicalGraphLift k m u)‖ = ‖shiftedCircleValue (k 2) u‖ := by
  have he := congrArg (@RCLike.re ℂ _) (paddedCircleGraphLift_mass k m u u)
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ),← norm_sq_eq_re_inner (𝕜 := ℂ)] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

private theorem paddedCircleGraphLift_restriction (k : Phase) (m : ℤ) (u : ShiftedCircleGraph (k 2)) :
    layeredChannelRestriction 0 m 0 (formGraphValue k (paddedCirclePhysicalGraphLift k m u)) =
      shiftedCircleValue (k 2) u := by
  change shiftedCircleValue (k 2) (paddedChannelGraphEquiv k m
    ((paddedChannelGraphEquiv k m).symm u)) = _
  rw [LinearEquiv.apply_symm_apply]

private theorem paddedCircleRestriction_norm_le (m : ℤ) (u : CellL2) :
    ‖layeredChannelRestriction 0 m 0 u‖ ≤ ‖u‖ := by
  let R := layeredChannelRestriction 0 m 0
  have hAdj : R = (paddedCircleValueLift m).adjoint := (ContinuousLinearMap.adjoint_adjoint R).symm
  rw [show layeredChannelRestriction 0 m 0 = R from rfl,hAdj]
  have hl : ‖paddedCircleValueLift m‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [paddedCircleValueLift_norm,one_mul]
  calc
    _ ≤ ‖(paddedCircleValueLift m).adjoint‖*‖u‖ := (paddedCircleValueLift m).adjoint.le_opNorm u
    _ ≤ 1*‖u‖ := mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.adjoint.norm_map (paddedCircleValueLift m)).trans_le hl) (norm_nonneg _)
    _ = _ := one_mul _

set_option maxHeartbeats 1000000 in
/-- Uniform above-barrier comparison for the full physical padded
fixed-channel rank, including all spectral multiplicities. -/
theorem exists_layeredEnergy_physicalRank_le_freeBand
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 0 < E → ∀ (b : TransversePhase) (m : ℤ),
      let q := b 0+2*Real.pi*(m : ℝ)
      let e := E*opticalLength (fun z : ℝ => F (z : UnitAddCircle))
        (layeredEnergyWeight (fun z : ℝ => B (z : UnitAddCircle)) (q^2/E))^2
      q^2*Bmax ≤ E/2 → ∀ (d : ℝ), 0 ≤ d → ∀ (a : ℝ) (ha : 0 < a)
        (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
        E+L < d*(2*Real.pi)^2 →
        let A := stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0
        let hA := continuous_boundedField (stationaryField_continuous (fun _ => d)
          (layeredTransverseMatrix B 0 F) 0 continuous_const hG)
        let hs := stationaryField_symmetric (fun _ => d) (layeredTransverseMatrix B 0 F) 0 hGsym
        let k := linkedPhase b 0 0
        ∃ S : Finset ℤ, Module.finrank ℂ (physicalChannelShell A hA a ha hell hs k (E-L) (E+L) m) ≤ S.card ∧
          ∀ j ∈ S, |(b 1+2*Real.pi*(j : ℝ))^2-e| ≤ K := by
  obtain ⟨K,hK,hCircle⟩ := exists_layeredEnergy_circleRank_le_freeBand F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL
  refine ⟨K,hK,?_⟩
  intro E hE b m
  dsimp only
  intro hq d hd a ha hell hhi
  let G := layeredTransverseMatrix B 0 F
  let A := stationaryField (fun _ => d) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
  let k := linkedPhase b 0 0
  let S := physicalChannelShell A hA a ha hell hs k (E-L) (E+L) m
  let J := paddedCirclePhysicalGraphLift k m
  let A₀ := (formGraphValue k).toLinearMap.comp J
  have hA₀ : Function.Injective A₀ := by
    intro u v huv
    apply sub_eq_zero.mp
    apply (paddedCirclePhysicalGraphLift_injective k m)
    have hz : formGraphValue k (J (u-v)) = 0 := by
      change A₀ (u-v) = 0
      rw [map_sub,huv,sub_self]
    exact (formGraph_zero_of_value_zero k _ hz).trans (map_zero J).symm
  have hCover : S ≤ A₀.range :=
    paddedChannelShell_le_range_paddedCirclePhysicalGraphLift G hG hGsym hG₀ hd ha hell b hhi m
  let R := LinearEquiv.ofInjective A₀ hA₀
  let T := R.symm.toLinearMap.comp (Submodule.inclusion hCover)
  have hT : Function.Injective T := by
    intro u v h
    change R.symm (Submodule.inclusion hCover u) = R.symm (Submodule.inclusion hCover v) at h
    exact Subtype.ext (congrArg (fun y : A₀.range => (y : CellL2)) (R.symm.injective h))
  have hTx (x : S) : formGraphValue k (J (T x)) = x.val :=
    congrArg Subtype.val (R.apply_symm_apply (Submodule.inclusion hCover x))
  have hk₀ : k 0 = 0 := by simp [k]
  have hk₁ : k 1 = b 0 := by
    change b 0 - (0 : ℝ)*0 = b 0
    ring
  have hk₂ : k 2 = b 1 := by
    change b 1 - (0 : ℝ)*0 = b 1
    ring
  have hTweak (u : S) : ∃ r : LayeredCircleL2, ‖r‖ ≤ L*‖shiftedCircleValue (k 2) (T u)‖ ∧
      ∀ v : ShiftedCircleGraph (k 2),
        inner ℂ (shiftedCircleMomentum (k 2) v)
          (layeredCirclePotential F hF (shiftedCircleMomentum (k 2) (T u))) +
          inner ℂ (shiftedCircleValue (k 2) v) (layeredCirclePotential
            (fun z => (b 0+2*Real.pi*(m : ℝ))^2*B z) (continuous_const.mul hB)
            (shiftedCircleValue (k 2) (T u))) -
          (E : ℂ)*inner ℂ (shiftedCircleValue (k 2) v) (shiftedCircleValue (k 2) (T u)) =
        inner ℂ (shiftedCircleValue (k 2) v) r := by
    have hu := (mem_physicalChannelShell_iff A hA a ha hell hs k (E-L) (E+L) m u.val).mp u.property
    obtain ⟨y,hGraph,hCentered⟩ := realFibreSpectralShell_centeredResidual A hA a ha hell hs k E L hL hu.1
    obtain ⟨w,hw,hWeak⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hGraph
    have hChecked : w = formGraphEquiv k (J (T u)) := FormVector.val_injective _ (hw.trans (hTx u).symm)
    let f := y-(E : ℂ) • u.val
    let R₀ := layeredChannelRestriction 0 m 0
    refine ⟨R₀ f, ?_, ?_⟩
    · calc
        _ ≤ ‖f‖ := paddedCircleRestriction_norm_le m f
        _ ≤ L*‖u.val‖ := hCentered
        _ = _ := by rw [← hTx,paddedCircleGraphLift_norm]
    · intro v
      have hEq := hWeak (formGraphEquiv k (J v))
      rw [hChecked] at hEq
      have hForm := paddedChannelGraphEquiv_layered_weakForm B F hB hF d hk₀ m
        ((paddedChannelGraphEquiv k m).symm v) ((paddedChannelGraphEquiv k m).symm (T u))
      dsimp only at hForm
      simp only [LinearEquiv.apply_symm_apply] at hForm
      have hqEq : 2*Real.pi*(m : ℝ)+k 1 = b 0+2*Real.pi*(m : ℝ) := by rw [hk₁,add_comm]
      rw [hqEq] at hForm
      change weakForm A (formGraphEquiv k (J v)) (formGraphEquiv k (J (T u))) = _ at hForm
      have hR := paddedCircleValue_inner_restrict_right m (formGraphValue k (J v)) f
        ((paddedChannelGraphEquiv k m).symm v).property
      rw [paddedCircleGraphLift_restriction] at hR
      rw [← hForm,paddedCircleGraphLift_mass k m,hEq,hR]
      simp only [f,inner_sub_right,inner_smul_right]
      change inner ℂ (formGraphValue k (J v)) y -
        (E : ℂ)*inner ℂ (formGraphValue k (J v)) (formGraphValue k (J (T u))) = _
      rw [hTx]
  simpa only [hk₂] using hCircle (b 0+2*Real.pi*(m : ℝ)) E hE hq (k 2) T hT hTweak

/-- For an above-barrier first momentum, the phase integral of the
physical fixed-channel shell rank is `O_L(E⁻¹/²)`, with the same
comparison for the literal multiplicity count. -/
theorem exists_layeredEnergy_physicalRankAverage_le
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 0 < E → 4*Fhi*K ≤ E → ∀ (b₁ : ℝ) (m : ℤ),
      let q := b₁+2*Real.pi*(m : ℝ)
      q^2*Bmax ≤ E/2 → ∀ (d : ℝ), 0 ≤ d → ∀ (a : ℝ) (ha : 0 < a)
        (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
        E+L < d*(2*Real.pi)^2 →
        let A := stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0
        let hA := continuous_boundedField (stationaryField_continuous (fun _ => d)
          (layeredTransverseMatrix B 0 F) 0 continuous_const hG)
        let hs := stationaryField_symmetric (fun _ => d) (layeredTransverseMatrix B 0 F) 0 hGsym
        (∫⁻ b₂ in Ioc 0 (2*Real.pi), (Module.finrank ℂ
            (physicalChannelShell A hA a ha hell hs (linkedPhase ![b₁,b₂] 0 0) (E-L) (E+L) m) : ℝ≥0∞)) ≤
          ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi))) := by
  obtain ⟨K,hK,hBand⟩ := exists_layeredEnergy_physicalRank_le_freeBand F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  refine ⟨K,hK,?_⟩
  intro E hE hLarge b₁ m
  dsimp only
  intro hq d hd a ha hell hhi
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  apply lintegral_layeredEnergy_rank_le_of_freeBand F' B' hFs.continuous hBs.continuous
    hFlo (fun z => hFbounds _) (fun z => hB0 _) (fun z => hBmax _) (by positivity) hK.le hE hq hLarge
  intro b₂ _
  exact hBand E hE ![b₁,b₂] m hq d hd a ha hell hhi

end PeriodicAcoustic.Class44
