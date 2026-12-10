import PeriodicAcoustic.Class39ReferenceUniformTail
import PeriodicAcoustic.Class39ResidualAbsorption
import PeriodicAcoustic.Class39ShellCompression
import PeriodicAcoustic.Class39ShellMatrixMassBound
import PeriodicAcoustic.Class39UniformTruncation

/-! The eventual physical no-flat criterion in prepared optical
coordinates. The reference, lag cutoff, and shell width are uniform in
the family and the energy. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace Topology

namespace PeriodicAcoustic.Class39

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace
local instance criterionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 1600000 in
theorem eventually_exists_realOmission_of_preparedFamily
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : ι → Cell → ℝ) (hα : ∀ j, Continuous (α j))
    (hαs : ∀ j, SmoothPeriodicScalar (fun x => (α j x : ℂ)))
    {a A A₁ a₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀) (hA₁₀ : 0 ≤ A₁)
    (hFloor : ∀ j x, a ≤ α j x) (hCap : ∀ j x, |α j x| ≤ A)
    (hDerivative : ∀ j x, ‖scalarMomentum 0 (fun y => (α j y : ℂ)) x‖ ≤ A₁)
    (e : ℤ → ℝ) (he : ∀ k, 0 ≤ e k) (hMoment : Summable (fun k : ℤ => |(k:ℝ)|^2*e k))
    (hLag : ∀ j r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier (α j) (hα j) u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (N : ℕ) (hN : axialSameSignError N e ≤ a) (hRadius : a₀ ≤ a*((N:ℝ)+1)-A)
    (hA : ∀ j, BoundedField (stationaryField (α j) (fun _ => C) 0))
    (hA₀ : BoundedField (stationaryField (fun _ => a₀) (fun _ => C) 0))
    (hB₀ : BoundedField (stationaryField 0 (fun _ => C) 0))
    (W : ι → CellL2 →L[ℂ] CellL2) (V : CellL2 →L[ℂ] CellL2)
    (hW : ∀ j, IsSelfAdjoint (W j)) (hV : IsSelfAdjoint V)
    {Wmax : ℝ} (hWmax₀ : 0 ≤ Wmax) (hWmax : ∀ j, ‖W j‖ ≤ Wmax)
    {τ : ℝ} (hτ : 0 < τ)
    (d U : ι → Cell → ℝ) (hd : ∀ j, Continuous (d j)) (hU : ∀ j, Continuous (U j))
    {Dmax Umax : ℝ} (hDmax₀ : 0 ≤ Dmax) (hUmax₀ : 0 ≤ Umax)
    (hDmax : ∀ j x, |d j x| ≤ Dmax) (hUmax : ∀ j x, |U j x| ≤ Umax)
    (hd₀ : ∀ n : Index, Tendsto (fun j => mFourierCoeff (fun x => (d j x : ℂ)) n) l (𝓝 0))
    (hU₀ : ∀ n : Index, Tendsto (fun j => mFourierCoeff (fun x => (U j x : ℂ)) n) l (𝓝 0))
    (q : ℤ → ℝ) (hq : ∀ k, 0 ≤ q k) (hqs : Summable q)
    (Q₀ : ι → CellL2 →L[ℂ] CellL2) :
    let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
    let Ω (j : ι) := class39OmittedBlocks s (axialProfileMultiplier (d j) (hd j)) (axialProfileMultiplier (U j) (hU j))
    let ρ := (τ*(2*Real.pi*a₀))⁻¹
    (∀ j k r, r ∈ omittedAxialLagRows N k → ‖projectedAxialBlock (Ω j) r (r-k)‖ ≤ q k) →
    (∀ j, 4*ρ*‖Q₀ j‖ ≤ 1/4) →
    (∀ j E (b : TransversePhase) (v u : formGraph 0),
      let Tout := complexPencilWithPotential (stationaryField (α j) (fun _ => C) 0)
        (hA j) E (W j+V) (halfShiftPhase b τ)
      let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) (fun _ => C) 0)
        hA₀ E V (halfShiftPhase b τ)
      inner ℂ v (Tout u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
        inner ℂ (formGraphValue 0 v)
          (omittedAxialOperator N (Ω j) (formGraphValue 0 u)+Q₀ j (formGraphValue 0 u))) →
    ∀ᶠ j in l, ∀ E : ℝ, ∃ k : Phase,
      ¬ PresentWithPotential (stationaryField (α j) (fun _ => C) 0) (W j+V) k E := by
  dsimp only
  intro hΩ hQ₀ hCross
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  let Ω (j : ι) := class39OmittedBlocks s (axialProfileMultiplier (d j) (hd j)) (axialProfileMultiplier (U j) (hU j))
  let ρ := (τ*(2*Real.pi*a₀))⁻¹
  let η := (16*ρ)⁻¹
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨M,hM⟩ := exists_uniform_finiteOmittedAxialMatrix_tail_lt N q hq hqs hη
  let rows := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
  let J := N+M
  have hRows (r : ℤ) (hr : r ∈ rows) : |r| ≤ (J:ℤ) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hr
    apply abs_le.mpr
    simp only [J,Nat.cast_add]
    omega
  let K (j : ι) := finiteOmittedAxialMatrix N rows (Ω j)
  let Q (j : ι) := omittedAxialOperator N (Ω j)-K j+Q₀ j
  let P := finiteAxialTrace rows
  let B := ∑' k, q k
  have hB : 0 ≤ B := tsum_nonneg hq
  have hK (j : ι) : ‖K j‖ ≤ B ∧ P.comp ((K j).comp P) = K j :=
    finiteOmittedAxialMatrix_bound_supported N rows (Ω j) q hq hqs (hΩ j)
  have hQ (j : ι) : 4*ρ*‖Q j‖ ≤ 1/2 := by
    have ht : ‖omittedAxialOperator N (Ω j)-K j‖ < η := hM (Ω j) (hΩ j)
    have hηρ : (4*ρ)*η = 1/4 := by dsimp only [η]; field_simp [hρ.ne']; ring
    calc
      _ ≤ 4*ρ*(‖omittedAxialOperator N (Ω j)-K j‖+‖Q₀ j‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ 4*ρ*(η+‖Q₀ j‖) :=
        mul_le_mul_of_nonneg_left (add_le_add ht.le le_rfl) (by positivity)
      _ = 1/4+4*ρ*‖Q₀ j‖ := by rw [mul_add,hηρ]
      _ ≤ _ := by linarith only [hQ₀ j]
  let D := max A a₀*(2*Real.pi*J+‖s‖)^2+A₁*(2*Real.pi*J+‖s‖)+Wmax+‖V‖
  have hD : 0 ≤ D := by
    unfold D
    have hm : 0 ≤ max A a₀ := ha₀.le.trans (le_max_right _ _)
    positivity
  let H₀ := Real.sqrt (rows.card:ℝ)*(1+D*ρ)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  obtain ⟨L,hL,δ,hδ,hInject⟩ := exists_shell_threshold_for_halfShiftReference_injective hρ hB hH₀
  let H := ∑ r ∈ rows, ∑ m ∈ rows,
    (‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖*Dmax+Umax)^2
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMass (j : ι) : (∑ r ∈ rows, ∑ m ∈ rows,
      ‖(omittedShellMatrixEnvelope N s (d j) (U j) (hd j) (hU j) r m).toLp 2 volume ℂ‖^2) ≤ H := by
    rw [← (omittedShellMatrixCoefficientMass_hasSum N s (d j) (U j) (hd j) (hU j) rows).tsum_eq]
    apply tsum_omittedShellMatrixCoefficientMass_le N s (d j) (U j) (hd j) (hU j) rows hDmax₀ hUmax₀
    · intro k
      exact (ContinuousMap.norm_le _ hDmax₀).mpr
        (fun y => norm_axialSliceFourierCoeff_le_cap (d j) (hDmax j) y k)
    · intro k
      exact (ContinuousMap.norm_le _ hUmax₀).mpr
        (fun y => norm_axialSliceFourierCoeff_le_cap (U j) (hUmax j) y k)
  have havg := eventually_exists_phase_omittedShellCompression_norm_lt l C hCsym hc₀ hL hδ hH hC
    N rows s d U hd hU hd₀ hU₀ hMass
  filter_upwards [havg] with j hj
  intro E
  obtain ⟨b,_,hb⟩ := hj E
  let χ := constantFiniteHopShellProjection C E L b 0 rows
  have hχK : ‖χ.comp ((K j).comp χ)‖ ≤ δ := hb.le
  have hCpos := constantTransverse_pointwisePositive C hc₀ hC
  obtain ⟨Y,Y',hY,_,hR,hRAdj,hRow,hRow'⟩ :=
    exists_halfShiftReferenceInverse (α j) (hα j) ha ha₀ (hFloor j) (hCap j)
      e he hMoment (hLag j) (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym) hCpos
      b (hA j) hA₀ hB₀ E hτ (W j) V (hW j) hV hN hRadius
  let R := (formGraphValue 0).comp Y
  let R' := (formGraphValue 0).comp Y'
  have htails := constantHalfShiftReference_bothTails_opNorm_le (α j) (hα j) (hαs j) a₀ C hCsym b
    (hA j) hA₀ hB₀ E τ (W j) V N rows hRows hρ.le hL R R' hRAdj hRow hRow'
  have hCapJ : halfShiftReferenceRowCap J s (α j) (hα j) (hαs j) a₀ (W j) V ≤ D :=
    (halfShiftReferenceRowCap_le_of_derivative_budget J s (α j) (hα j) (hαs j) ha₀.le
      (hCap j) (hDerivative j) (W j) V).trans (by
        unfold D
        exact add_le_add (add_le_add le_rfl (hWmax j)) le_rfl)
  have hBound : Real.sqrt (rows.card:ℝ)*
      (1+halfShiftReferenceRowCap J s (α j) (hα j) (hαs j) a₀ (W j) V*ρ)/L ≤ H₀/L := by
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCapJ hρ.le))
      (Real.sqrt_nonneg _)
  let Tout := complexPencilWithPotential (stationaryField (α j) (fun _ => C) 0) (hA j)
    E (W j+V) (halfShiftPhase b τ)
  let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) (fun _ => C) 0) hA₀
    E V (halfShiftPhase b τ)
  have hIdentity (v u : formGraph 0) :
      inner ℂ v (Tout u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
        inner ℂ (formGraphValue 0 v) (K j (formGraphValue 0 u)+Q j (formGraphValue 0 u)) := by
    have h := hCross j E b v u
    have he : K j (formGraphValue 0 u)+Q j (formGraphValue 0 u) =
        omittedAxialOperator N (Ω j) (formGraphValue 0 u)+Q₀ j (formGraphValue 0 u) := by
      simp only [Q,add_apply,sub_apply]
      abel
    rw [he]
    exact h
  have hinjective : Function.Injective Tout := hInject hY (K j) P χ (Q j)
    hR (hK j).1 (finiteAxialTrace_norm_le rows)
    (constantFiniteHopShellProjection_norm_le C E L b 0 rows) (hK j).2 hχK
    (htails.2.trans hBound) (htails.1.trans hBound) (hQ j) hIdentity
  have hc := stationaryField_continuous (α j) (fun _ => C) 0 (hα j) (fun _ _ => continuous_const)
  obtain ⟨a',ha',hell⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive (α j) (fun _ => C) 0 (fun x => ha.trans_le (hFloor j x)) hCpos)
  have hUnit := isUnit_complexPencilWithPotential_of_injective _ (hA j) ha' hell
    (W j+V) E (halfShiftPhase b τ) hinjective
  exact exists_real_omission_of_complexPotential_injective _ (hA j) ha' hell
    (W j+V) E (halfShiftPhase b τ) (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit).1

end PeriodicAcoustic.Class39
