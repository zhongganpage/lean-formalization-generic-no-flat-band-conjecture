import PeriodicAcoustic.Class39ReferenceUniformTail
import PeriodicAcoustic.Class39ResidualAbsorption
import PeriodicAcoustic.Class42ZeroSlopeTraceBudget
import PeriodicAcoustic.Class39UniformTruncation

/-! Uniform zero-slope comparison for varying axial optical references. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace Topology

namespace PeriodicAcoustic.Class42

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2800000 in
/-- One high-energy cutoff works for varying positive axial centers and
zero-transverse-mean omitted blocks, given common physical bounds. -/
theorem eventually_exists_highEnergy_realOmission_of_varyingPreparedFamily
    {ι : Type*}
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : ι → Cell → ℝ) (hα : ∀ j, Continuous (α j))
    (hαs : ∀ j, SmoothPeriodicScalar (fun x => (α j x : ℂ)))
    {a A A₁ amin amax : ℝ} (ha : 0 < a) (hmin : 0 < amin) (hA₁₀ : 0 ≤ A₁)
    (hminmax : amin ≤ amax) (a₀ : ι → ℝ) (ha₀ : ∀ j, amin ≤ a₀ j ∧ a₀ j ≤ amax)
    (hFloor : ∀ j x, a ≤ α j x) (hCap : ∀ j x, |α j x| ≤ A)
    (hDerivative : ∀ j x, ‖scalarMomentum 0 (fun y => (α j y : ℂ)) x‖ ≤ A₁)
    (e : ℤ → ℝ) (he : ∀ k, 0 ≤ e k) (hMoment : Summable (fun k : ℤ => |(k:ℝ)|^2*e k))
    (hLag : ∀ j r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier (α j) (hα j) u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (N : ℕ) (hN : axialSameSignError N e ≤ a) (hRadius : amax ≤ a*((N:ℝ)+1)-A)
    (hA : ∀ j, BoundedField (stationaryField (α j) (fun _ => C) 0))
    (hA₀ : ∀ j, BoundedField (stationaryField (fun _ => a₀ j) (fun _ => C) 0))
    (hB₀ : BoundedField (stationaryField 0 (fun _ => C) 0))
    (W : ι → CellL2 →L[ℂ] CellL2) (V : CellL2 →L[ℂ] CellL2)
    (hW : ∀ j, IsSelfAdjoint (W j)) (hV : IsSelfAdjoint V)
    {Wmax : ℝ} (hWmax₀ : 0 ≤ Wmax) (hWmax : ∀ j, ‖W j‖ ≤ Wmax)
    {τ : ℝ} (hτ : 0 < τ)
    (d U : ι → Cell → ℝ) (hd : ∀ j, Continuous (d j)) (hU : ∀ j, Continuous (U j))
    (hd₀ : ∀ j (n : ℤ), axialProfileCoeff (d j) (Fin.cases n 0) = 0)
    (hU₀ : ∀ j (n : ℤ), axialProfileCoeff (U j) (Fin.cases n 0) = 0)
    {Dc Uc : ℝ} (hDc : 0 ≤ Dc) (hUc : 0 ≤ Uc)
    (hdCap : ∀ j x, |d j x| ≤ Dc) (hUCap : ∀ j x, |U j x| ≤ Uc)
    (q : ℤ → ℝ) (hq : ∀ k, 0 ≤ q k) (hqs : Summable q)
    (Q₀ : ι → CellL2 →L[ℂ] CellL2) :
    let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
    let Ω (j : ι) := class39OmittedBlocks s (axialProfileMultiplier (d j) (hd j)) (axialProfileMultiplier (U j) (hU j))
    let ρ := (τ*(2*Real.pi*amin))⁻¹
    (∀ j k r, r ∈ omittedAxialLagRows N k → ‖projectedAxialBlock (Ω j) r (r-k)‖ ≤ q k) →
    (∀ j, 4*ρ*‖Q₀ j‖ ≤ 1/4) →
    (∀ j E (b : TransversePhase) (v u : formGraph 0),
      let Tout := complexPencilWithPotential (stationaryField (α j) (fun _ => C) 0)
        (hA j) E (W j+V) (halfShiftPhase b τ)
      let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀ j) (fun _ => C) 0)
        (hA₀ j) E V (halfShiftPhase b τ)
      inner ℂ v (Tout u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
        inner ℂ (formGraphValue 0 v)
          (omittedAxialOperator N (Ω j) (formGraphValue 0 u)+Q₀ j (formGraphValue 0 u))) →
    ∀ᶠ E : ℝ in atTop, ∀ j : ι,
      (∃ b : TransversePhase, IsUnit (complexPencilWithPotential
        (stationaryField (α j) (fun _ => C) 0) (hA j) E (W j+V) (halfShiftPhase b τ))) ∧
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α j) (fun _ => C) 0) (W j+V) k E := by
  dsimp only
  intro hΩ hQ₀ hCross
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  let Ω (j : ι) := class39OmittedBlocks s (axialProfileMultiplier (d j) (hd j)) (axialProfileMultiplier (U j) (hU j))
  let ρ := (τ*(2*Real.pi*amin))⁻¹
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
  let D := max A amax*(2*Real.pi*J+‖s‖)^2+A₁*(2*Real.pi*J+‖s‖)+Wmax+‖V‖
  have hD : 0 ≤ D := by
    unfold D
    have hm : 0 ≤ max A amax := (hmin.le.trans hminmax).trans (le_max_right _ _)
    positivity
  let H₀ := Real.sqrt (rows.card:ℝ)*(1+D*ρ)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  obtain ⟨L,hL,δ,hδ,hInject⟩ := exists_shell_threshold_for_halfShiftReference_injective hρ hB hH₀
  have havg := eventually_uniform_omittedShellCompression_lt_of_profile_caps
    C hCsym hc₀ hL.le hδ hC N rows s d U hd hU hd₀ hU₀ hDc hUc hdCap hUCap
  filter_upwards [havg] with E hE
  intro j
  obtain ⟨b,_,_,hb⟩ := hE j ∅ (by simp)
  let χ := constantFiniteHopShellProjection C E L b 0 rows
  have hχK : ‖χ.comp ((K j).comp χ)‖ ≤ δ := hb.le
  have hCpos := constantTransverse_pointwisePositive C hc₀ hC
  obtain ⟨Y,Y',hY,_,hR,hRAdj,hRow,hRow'⟩ :=
    exists_halfShiftReferenceInverse (α j) (hα j) ha (hmin.trans_le (ha₀ j).1) (hFloor j) (hCap j)
      e he hMoment (hLag j) (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym) hCpos
      b (hA j) (hA₀ j) hB₀ E hτ (W j) V (hW j) hV hN ((ha₀ j).2.trans hRadius)
  let R := (formGraphValue 0).comp Y
  let R' := (formGraphValue 0).comp Y'
  let ρj := (τ*(2*Real.pi*a₀ j))⁻¹
  have haj : 0 < a₀ j := hmin.trans_le (ha₀ j).1
  have hρj : 0 < ρj := by dsimp only [ρj]; positivity
  have hρle : ρj ≤ ρ := inv_le_inv₀ (by positivity) (by positivity) |>.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha₀ j).1 (by positivity)) hτ.le)
  have htails := constantHalfShiftReference_bothTails_opNorm_le (α j) (hα j) (hαs j) (a₀ j) C hCsym b
    (hA j) (hA₀ j) hB₀ E τ (W j) V N rows hRows hρj.le hL R R' hRAdj hRow hRow'
  have hCapJ : halfShiftReferenceRowCap J s (α j) (hα j) (hαs j) (a₀ j) (W j) V ≤ D :=
    (halfShiftReferenceRowCap_le_of_derivative_budget J s (α j) (hα j) (hαs j) (hmin.le.trans (ha₀ j).1)
      (hCap j) (hDerivative j) (W j) V).trans (by
        unfold D
        exact add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (max_le_max le_rfl (ha₀ j).2) (sq_nonneg _)) le_rfl)
          (hWmax j)) le_rfl)
  have hBound : Real.sqrt (rows.card:ℝ)*
      (1+halfShiftReferenceRowCap J s (α j) (hα j) (hαs j) (a₀ j) (W j) V*ρj)/L ≤ H₀/L := by
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul hCapJ hρle hρj.le hD))
      (Real.sqrt_nonneg _)
  let Tout := complexPencilWithPotential (stationaryField (α j) (fun _ => C) 0) (hA j)
    E (W j+V) (halfShiftPhase b τ)
  let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀ j) (fun _ => C) 0) (hA₀ j)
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
    (hR.trans hρle) (hK j).1 (finiteAxialTrace_norm_le rows)
    (constantFiniteHopShellProjection_norm_le C E L b 0 rows) (hK j).2 hχK
    (htails.2.trans hBound) (htails.1.trans hBound) (hQ j) hIdentity
  have hc := stationaryField_continuous (α j) (fun _ => C) 0 (hα j) (fun _ _ => continuous_const)
  obtain ⟨a',ha',hell⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive (α j) (fun _ => C) 0 (fun x => ha.trans_le (hFloor j x)) hCpos)
  have hUnit := isUnit_complexPencilWithPotential_of_injective _ (hA j) ha' hell
    (W j+V) E (halfShiftPhase b τ) hinjective
  exact ⟨⟨b,hUnit⟩,exists_real_omission_of_complexPotential_injective _ (hA j) ha' hell
    (W j+V) E (halfShiftPhase b τ) (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit).1⟩

end PeriodicAcoustic.Class42
