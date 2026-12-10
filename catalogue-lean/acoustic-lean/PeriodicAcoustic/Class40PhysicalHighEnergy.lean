import PeriodicAcoustic.Class39ReferenceUniformTail
import PeriodicAcoustic.Class39ResidualAbsorption
import PeriodicAcoustic.Class40HighEnergyShellCompression
import PeriodicAcoustic.Class39UniformTruncation

/-! A fixed omitted crossing with zero transverse mean gives a high-energy
criterion uniform over the family of actual optical coefficients. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace Topology

namespace PeriodicAcoustic.Class40

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1600000 in
/-- One high-energy cutoff works for every actual profile in a family
whose fixed, zero-transverse-mean crossing and bounded error satisfy the
uniform reference assumptions. -/
theorem eventually_exists_highEnergy_realOmission_of_preparedFamily
    {ι : Type*}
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
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hd₀ : ∀ n : ℤ, axialProfileCoeff d (Fin.cases n 0) = 0)
    (hU₀ : ∀ n : ℤ, axialProfileCoeff U (Fin.cases n 0) = 0)
    (q : ℤ → ℝ) (hq : ∀ k, 0 ≤ q k) (hqs : Summable q)
    (Q₀ : ι → CellL2 →L[ℂ] CellL2) :
    let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
    let Ω := class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU)
    let ρ := (τ*(2*Real.pi*a₀))⁻¹
    (∀ k r, r ∈ omittedAxialLagRows N k → ‖projectedAxialBlock Ω r (r-k)‖ ≤ q k) →
    (∀ j, 4*ρ*‖Q₀ j‖ ≤ 1/4) →
    (∀ j E (b : TransversePhase) (v u : formGraph 0),
      let Tout := complexPencilWithPotential (stationaryField (α j) (fun _ => C) 0)
        (hA j) E (W j+V) (halfShiftPhase b τ)
      let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) (fun _ => C) 0)
        hA₀ E V (halfShiftPhase b τ)
      inner ℂ v (Tout u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
        inner ℂ (formGraphValue 0 v)
          (omittedAxialOperator N Ω (formGraphValue 0 u)+Q₀ j (formGraphValue 0 u))) →
    ∀ᶠ E : ℝ in atTop, ∀ j : ι,
      (∃ b : TransversePhase, IsUnit (complexPencilWithPotential
        (stationaryField (α j) (fun _ => C) 0) (hA j) E (W j+V) (halfShiftPhase b τ))) ∧
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α j) (fun _ => C) 0) (W j+V) k E := by
  dsimp only
  intro hΩ hQ₀ hCross
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  let Ω := class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU)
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
  let K := finiteOmittedAxialMatrix N rows Ω
  let Q (j : ι) := omittedAxialOperator N Ω-K+Q₀ j
  let P := finiteAxialTrace rows
  let B := ∑' k, q k
  have hB : 0 ≤ B := tsum_nonneg hq
  have hK : ‖K‖ ≤ B ∧ P.comp (K.comp P) = K :=
    finiteOmittedAxialMatrix_bound_supported N rows Ω q hq hqs hΩ
  have hQ (j : ι) : 4*ρ*‖Q j‖ ≤ 1/2 := by
    have ht : ‖omittedAxialOperator N Ω-K‖ < η := hM Ω hΩ
    have hηρ : (4*ρ)*η = 1/4 := by dsimp only [η]; field_simp [hρ.ne']; ring
    calc
      _ ≤ 4*ρ*(‖omittedAxialOperator N Ω-K‖+‖Q₀ j‖) :=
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
  have havg := eventually_exists_phase_omittedShellCompression_norm_lt_high_energy
    C hCsym hc₀ hL.le hδ hC N rows s d U hd hU hd₀ hU₀
  filter_upwards [havg] with E hE
  intro j
  obtain ⟨b,_,hb⟩ := hE
  let χ := constantFiniteHopShellProjection C E L b 0 rows
  have hχK : ‖χ.comp (K.comp χ)‖ ≤ δ := hb.le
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
        inner ℂ (formGraphValue 0 v) (K (formGraphValue 0 u)+Q j (formGraphValue 0 u)) := by
    have h := hCross j E b v u
    have he : K (formGraphValue 0 u)+Q j (formGraphValue 0 u) =
        omittedAxialOperator N Ω (formGraphValue 0 u)+Q₀ j (formGraphValue 0 u) := by
      simp only [Q,add_apply,sub_apply]
      abel
    rw [he]
    exact h
  have hinjective : Function.Injective Tout := hInject hY K P χ (Q j)
    hR hK.1 (finiteAxialTrace_norm_le rows)
    (constantFiniteHopShellProjection_norm_le C E L b 0 rows) hK.2 hχK
    (htails.2.trans hBound) (htails.1.trans hBound) (hQ j) hIdentity
  have hc := stationaryField_continuous (α j) (fun _ => C) 0 (hα j) (fun _ _ => continuous_const)
  obtain ⟨a',ha',hell⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive (α j) (fun _ => C) 0 (fun x => ha.trans_le (hFloor j x)) hCpos)
  have hUnit := isUnit_complexPencilWithPotential_of_injective _ (hA j) ha' hell
    (W j+V) E (halfShiftPhase b τ) hinjective
  exact ⟨⟨b,hUnit⟩,exists_real_omission_of_complexPotential_injective _ (hA j) ha' hell
    (W j+V) E (halfShiftPhase b τ) (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit).1⟩

end PeriodicAcoustic.Class40
