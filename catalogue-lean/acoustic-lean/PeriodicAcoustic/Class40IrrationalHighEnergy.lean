import PeriodicAcoustic.Class40IrrationalReference
import PeriodicAcoustic.Class40IrrationalWeakCrossing
import PeriodicAcoustic.Class40IrrationalBridgeTruncation
import PeriodicAcoustic.Class40IrrationalBridgePerturbation
import PeriodicAcoustic.Class40IrrationalBridgeApproximation
import PeriodicAcoustic.Class40LinkedReferenceTraceTails
import PeriodicAcoustic.Class40ClosedSlopeConsequences
import PeriodicAcoustic.Class39ConstantTransverseSmallError
import PeriodicAcoustic.Class39ReferenceUniformTail
import PeriodicAcoustic.Class39RepetitionProfile

/-! A uniform high-energy cutoff at an arbitrary irrational closed slope.
The bounded bridge of the fixed base profile determines the phase selection.
The true reference blocks and the row bounds use the perturbed profile. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Matrix Topology

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2800000 in
theorem exists_highEnergy_smallError_of_irrational_slope_transversePotential
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded 4 B α)
    (Vy : TransverseCell → ℝ) (hVy : Continuous Vy) :
    ∃ ε > 0, ∃ τ > 0, ∀ᶠ E : ℝ in atTop, ∀ (p : Cell → ℝ),
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      (∃ (hA : BoundedField (stationaryField (α+p) (fun _ => C) c)) (b : TransversePhase),
        IsUnit (imaginaryLinkedPencil (α+p) (fun _ => C) b c hA (fullTransversePotential Vy hVy) E τ)) ∧
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α+p) (fun _ => C) c)
        (fullTransversePotential Vy hVy) k E := by
  let A := B+1
  let af := a/2
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have haf : 0 < af := half_pos ha
  let e := axialDerivativeEnvelope A A
  have he := axialDerivativeEnvelope_nonneg hA0 hA0
  have hMoment := summable_axialDerivativeEnvelope_moment hA0 hA0 (p := 2) le_rfl
  obtain ⟨N,hN⟩ := ((tendsto_axialSameSignError e).eventually (gt_mem_nhds haf)).exists
  let ν : ℝ := (2*Real.pi)^2/2
  have hν : 0 < ν := by dsimp only [ν]; positivity
  obtain ⟨g,hg,τ,hτ,hτA,hBad⟩ :=
    exists_zeroRow_height_and_badPhase_bound C hCsym hc₀ hC Vy hVy hA0 hν
  let s := (τ : ℂ)*Complex.I
  let ρ := max (τ*(2*Real.pi*af))⁻¹ (g/2)⁻¹
  have hρ : 0 < ρ := (by positivity : 0 < (τ*(2*Real.pi*af))⁻¹).trans_le (le_max_left _ _)
  let η := (16*ρ)⁻¹
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨M,hM⟩ := exists_uniform_distinctAxialBridge_tail_lt N s hA0 hA0 hη
  let rows := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
  let J := N+M
  have hRows (r : ℤ) (hr : r ∈ rows) : |r| ≤ (J:ℤ) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hr
    apply abs_le.mpr
    simp only [J,Nat.cast_add]
    omega
  let D := distinctOmittedTraceEdges N rows
  have hD : ∀ w ∈ D, w.1 ≠ w.2 := fun _ h => distinctOmittedTraceEdges_nonDiagonal h
  let hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  let K := finiteAxialBridge α hαc s D
  let P := finiteAxialTrace rows
  have hCapα : AxialDerivativesBounded 4 A α :=
    fun n hn x => (hBudget n hn x).trans (by dsimp only [A]; linarith)
  obtain ⟨hf,hsum,hΩ,_⟩ := distinctAxialHopBlocks_lag_data N s α hαc hα hA0 hA0
    (hCapα 0 (by decide)) (hCapα.scalarMomentum_bound hα (n := 4) le_rfl)
  let B₁ := ∑' k, class39OmittedLagBudget N s e (fun _ => 0) k
  have hB₁ : 0 ≤ B₁ := tsum_nonneg hf
  have hK : ‖K‖ ≤ B₁ ∧ P.comp (K.comp P) = K :=
    finiteDistinctAxialBridge_bound_supported N rows s α hαc _ hf hsum hΩ
  let V := fullTransversePotential Vy hVy
  let d := 2*Real.pi*J+‖s‖
  let dCap := A*d^2+A*d+‖V‖
  let H₀ := Real.sqrt (rows.card:ℝ)*(1+dCap*ρ)
  have hdCap : 0 ≤ dCap := by dsimp only [dCap,d]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  obtain ⟨L,hL,δ,hδ,hInject⟩ := exists_shell_threshold_for_halfShiftReference_injective hρ hB₁ hH₀
  let S := ∑ w ∈ D, ‖axialHopMomentum s w.2 w.1‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let ε := min af (min 1 (η/(S+1)))
  have hε : 0 < ε := lt_min haf (lt_min zero_lt_one (div_pos hη (by positivity)))
  refine ⟨ε,hε,τ,hτ,?_⟩
  have hShell := eventually_exists_phase_irrational_finiteAxialBridge_compression_norm_lt
    C hCsym hc₀ hC hL.le hδ c hc α hαc s rows D hD
  filter_upwards [hShell] with E hE
  intro p hp hb
  let β := α+p
  have hβs : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (β (torusProjection x) : ℂ))
    simpa only [β,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using hα.add hp
  let hβ : Continuous β := Complex.continuous_re.comp hβs.continuous
  have hεaf : ε ≤ af := min_le_left _ _
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεS : ε ≤ η/(S+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hβB : AxialDerivativesBounded 4 A β := fun n hn x =>
    ((hBudget.add hb hα hp) n hn x).trans (add_le_add le_rfl hε1)
  have hβfloor (x : Cell) : af ≤ β x := by
    have hpx : |p x| ≤ af := (hb 0 (by decide) x).trans hεaf
    have hlo := (abs_le.mp hpx).1
    have hax := hFloor x
    change af ≤ α x+p x
    dsimp only [af] at *
    linarith
  have h0 := hβB 0 (by decide)
  have h1 := hβB.scalarMomentum_bound hβs (n := 1) (by decide)
  have h4 := hβB.scalarMomentum_bound hβs (n := 4) le_rfl
  have hLag (r m : ℤ) {u v : CellL2} (hu : AxialL2SupportedOn {r} u)
      (hv : AxialL2SupportedOn {m} v) :
      ‖inner ℂ u (axialProfileMultiplier β hβ v)‖ ≤ e (r-m)*‖u‖*‖v‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope β hβ hβs h0 h4 r m hu hv
  let Ω := distinctAxialHopBlocks s (axialProfileMultiplier β hβ)
  let Q := omittedAxialOperator N Ω-K
  have hTail : ‖omittedAxialOperator N Ω-finiteAxialBridge β hβ s D‖ < η :=
    hM β hβ hβs h0 h4
  have hDiff : ‖finiteAxialBridge β hβ s D-K‖ ≤ η := by
    have herr (x : Cell) : |β x-α x| ≤ ε := by
      simpa only [β,Pi.add_apply,add_sub_cancel_left,Function.iterate_zero,id_eq] using hb 0 (by decide) x
    exact (finiteAxialBridge_sub_opNorm_le_uniform_error β α hβ hαc s D hε.le herr).trans
      (calc
        S*ε ≤ S*(η/(S+1)) := mul_le_mul_of_nonneg_left hεS hS
        _ ≤ η := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (by positivity : 0 < S+1)).mpr
          nlinarith only [hη])
  have hQ : 4*ρ*‖Q‖ ≤ 1/2 := by
    have hQ0 : ‖Q‖ ≤ 2*η := by
      let w := finiteAxialBridge β hβ s D
      have heq : Q = (omittedAxialOperator N Ω-w)+(w-K) := by dsimp only [Q]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith only [hTail.le,hDiff])
    have heq : 4*ρ*(2*η) = 1/2 := by
      dsimp only [η]
      field_simp [hρ.ne']
      all_goals ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hQ0 (by positivity)
  have heVol := (hBad E).le
  obtain ⟨b,hbBox,hbGood,hχK⟩ := hE (schrodingerBadPhases C Vy hVy E g) heVol
  let χ := constantFiniteHopShellProjection C E L b c rows
  have hOmit := zeroRow_omit_of_notMem_badPhase C Vy hVy E g hbBox hbGood
  have hCpos := constantTransverse_pointwisePositive C hc₀ hC
  have hAc := stationaryField_continuous β (fun _ => C) c hβ (fun _ _ => continuous_const)
  let hβA := continuous_boundedField hAc
  let hB0 := continuous_boundedField (stationaryField_continuous 0 (fun _ => C) c
    continuous_const (fun _ _ => continuous_const))
  obtain ⟨a',ha',hell⟩ := (positiveField_iff_uniform hAc).mp
    (stationaryField_positive β (fun _ => C) c (fun x => haf.trans_le (hβfloor x)) hCpos)
  have hτsmall : τ^2*‖axialProfileMultiplier β hβ‖ ≤ g/2 :=
    (mul_le_mul_of_nonneg_left (axialProfileMultiplier_opNorm_le_cap β hβ hA0 h0) (sq_nonneg τ)).trans hτA
  obtain ⟨Y,Y',hY,_,hR,hRAdj,hRow,hRow'⟩ := exists_irrationalReferenceInverse β hβ haf hβfloor
    e he hMoment hLag C hCsym Vy hVy b c hβA hB0 ha' hell E hτ hg hτsmall hOmit hN.le
  let R := (formGraphValue 0).comp Y
  let R' := (formGraphValue 0).comp Y'
  let T := imaginaryLinkedPencil β (fun _ => C) b c hβA V E τ
  have hs : conj s = ((-τ : ℝ) : ℂ)*Complex.I := by
    simp only [s,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  have hTailR := linkedReference_bothTails_opNorm_le β hβ hβs C hCsym b c hβA hB0 E s
    V N rows hRows hρ.le hL R R' hRAdj hRow (by rw [hs]; exact hRow')
  have hCap : smoothAxialRowCap J s β hβ hβs V ≤ dCap := by
    have he' := halfShiftReferenceRowCap_le_of_derivative_budget J s β hβ hβs
      (a₀ := 0) le_rfl h0 (by simpa only [Function.iterate_one] using h1) 0 V
    have hleft : smoothAxialRowCap J s β hβ hβs V ≤ halfShiftReferenceRowCap J s β hβ hβs 0 0 V := by
      rw [halfShiftReferenceRowCap,zero_add]
      exact le_max_left _ _
    exact hleft.trans (by simpa only [dCap,d,max_eq_left hA0,norm_zero,add_zero,zero_add] using he')
  have hDR : Real.sqrt (rows.card:ℝ)*(1+smoothAxialRowCap J s β hβ hβs V*ρ)/L ≤ H₀/L := by
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCap hρ.le))
      (Real.sqrt_nonneg _)
  have hΩsum := (distinctAxialHopBlocks_lag_data N s β hβ hβs hA0 hA0 h0 h4).2.2.2
  have hT := imaginaryLinkedPencil_eq_reference_add_distinct_crossing N β hβ (fun _ => C)
    (fun _ => hCsym) b c hβA hB0 V
    (fun r f => (fullTransversePotential_commutes_axial Vy hVy r f).symm) E τ hΩsum
  have hIdentity (v u : formGraph 0) :
      inner ℂ v (T u) = inner ℂ v (halfShiftReferencePencil N T T u) +
        inner ℂ (formGraphValue 0 v) (K (formGraphValue 0 u)+Q (formGraphValue 0 u)) := by
    have hsumOp (f : CellL2) : omittedAxialOperator N Ω f = K f+Q f := by
      simp only [Q,sub_apply]
      abel
    rw [← hsumOp]
    conv_lhs => rw [show T = _ from hT]
    simp only [add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right,T,Ω,s]
  have hinjective : Function.Injective T :=
    hInject hY K P χ Q hR hK.1 (finiteAxialTrace_norm_le rows)
      (constantFiniteHopShellProjection_norm_le C E L b c rows) hK.2 hχK.le
      (hTailR.2.trans hDR) (hTailR.1.trans hDR) hQ hIdentity
  have hUnit : IsUnit T := isUnit_complexPencilWithPotential_of_injective _ hβA ha' hell V E _ hinjective
  exact ⟨⟨hβA,b,hUnit⟩,exists_real_omission_of_complexPotential_injective _ hβA ha' hell V E _ hinjective⟩

/-- In the full marked cell the transverse potential is determined by
its restriction to the slice with first coordinate zero. -/
theorem exists_highEnergy_smallError_of_irrational_slope
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded 4 B α)
    (V : Cell → ℝ) (hVc : Continuous V) (hV : BoundedPotential V) (htrans : TransverseFunction V) :
    ∃ ε > 0, ∀ᶠ E : ℝ in atTop, ∀ (p : Cell → ℝ),
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α+p) (fun _ => C) c)
        (potentialOperator V hV) k E := by
  let Vy : TransverseCell → ℝ := fun y => V (axialCirclePoint 0 y)
  have hVy : Continuous Vy := hVc.comp (continuous_axialCirclePoint_right 0)
  have he : Vy ∘ transversePoint = V := by
    funext x
    apply htrans
    intro i hi
    refine Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl) i hi
  have hcongr {U W : Cell → ℝ} (hU : BoundedPotential U) (hW : BoundedPotential W) (h : U = W) :
      potentialOperator U hU = potentialOperator W hW := by
    subst W
    rfl
  have hOp : fullTransversePotential Vy hVy = potentialOperator V hV := hcongr _ hV he
  rw [← hOp]
  obtain ⟨ε,hε,τ,_,hTail⟩ := exists_highEnergy_smallError_of_irrational_slope_transversePotential
    C hCsym hc₀ hC c hc α hα ha hB hFloor hBudget Vy hVy
  exact ⟨ε,hε,hTail.mono fun _ hE p hp hb => (hE p hp hb).2⟩

theorem stationarySlopeHighEnergyStability_of_irrational
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i)) :
    StationarySlopeHighEnergyStability C c := by
  intro V hV hVc hVt α hα ha
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hαc.continuousOn
  obtain ⟨B,hB,hBudget⟩ := exists_axialDerivativesBounded_of_smooth hα 4
  obtain ⟨ε,hε,hTail⟩ := exists_highEnergy_smallError_of_irrational_slope C hCsym hc₀ hC c hc
    α hα (ha x₀) hB (fun x => hmin (mem_univ x)) hBudget V hVc hV hVt
  obtain ⟨M,hM⟩ := eventually_atTop.mp hTail
  exact ⟨ε,hε,M,fun p hp hb E hE => hM E hE p hp hb⟩

end PeriodicAcoustic.Class40
