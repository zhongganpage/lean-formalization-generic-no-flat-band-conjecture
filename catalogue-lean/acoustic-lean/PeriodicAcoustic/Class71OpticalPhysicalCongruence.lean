import PeriodicAcoustic.Class71MatchedGraphPairing
import PeriodicAcoustic.Class66ComplexGauge
import PeriodicAcoustic.ComplexPencilInvertibility

/-! The physical density `(ρ₀-γ b)⁻¹` produces the exact weighted matched
pencil and a real scalar correction independent of energy. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class47 Class66

attribute [local instance] circleHaarMeasureSpace

private theorem opticalScalarFlux_divergence_real (B : Field) (f : Cell → ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (x : Cell) :
    ((∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x).re : ℂ) =
      ∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x := by
  let p := scalarPhysicalFlux B f
  have hp (i : Fin 3) := smooth_scalarPhysicalFlux B f hB hf i
  have hre (i : Fin 3) (x : Cell) : (p i x).re = 0 := by
    simp only [p,scalarPhysicalFlux,Complex.re_sum,scalarMomentum,coordinateDeriv_ofReal f hf,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,neg_zero,zero_mul,mul_zero,sub_self,Finset.sum_const_zero]
  have hD (i : Fin 3) : (coordinateDeriv i (p i) x).re = 0 := by
    have h := (hp i).hasDerivAt_translate x i 0
    rw [coordinateShift_zero,add_zero] at h
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
    have hc : (fun t : ℝ => (p i (x+coordinateShift i t)).re) = fun _ => (0 : ℝ) :=
      funext fun t => hre i _
    change HasDerivAt (fun t : ℝ => (p i (x+coordinateShift i t)).re) _ 0 at hr
    rw [hc] at hr
    exact hr.unique (hasDerivAt_const 0 0)
  have him (i : Fin 3) : (scalarMomentum i (p i) x).im = 0 := by
    simp [scalarMomentum,Complex.mul_im,hD i]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im,Complex.im_sum]
    change 0 = ∑ i, (scalarMomentum i (p i) x).im
    simp only [him,Finset.sum_const_zero]

def opticalGaugeCorrection (B : Field) (f : Cell → ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfPos : ∀ x, 0 < f x) : C(Cell,ℝ) :=
  ⟨fun x => -(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x).re / f x, by
    have hp (i : Fin 3) := smooth_scalarPhysicalFlux B f hB hf i
    have hS : Continuous (fun x => ∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x) :=
      continuous_finsetSum _ (fun i _ => (smooth_scalarMomentum (hp i) i).continuous)
    exact (Complex.continuous_re.comp hS).neg.div (Complex.continuous_re.comp hf.continuous)
      (fun x => (hfPos x).ne')⟩

private theorem opticalGaugeCorrection_toComplex (B : Field) (f : Cell → ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfPos : ∀ x, 0 < f x) (x : Cell) :
    (opticalGaugeCorrection B f hB hf hfPos x : ℂ) =
      -(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ) := by
  change ((-(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x).re / f x : ℝ) : ℂ) = _
  rw [Complex.ofReal_div,Complex.ofReal_neg,opticalScalarFlux_divergence_real B f hB hf]

private theorem opticalGauge_split (W : CellL2 →L[ℂ] CellL2)
    (B : Field) (f : Cell → ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfPos : ∀ x, 0 < f x)
    (b ρ₀ : C(Cell,ℝ)) (γ E : ℝ) (hρ : ∀ x, 1 / f x ^ 2 = ρ₀ x - γ * b x)
    (hSymbol : ∀ u, ∀ᵐ x ∂(volume : Measure Cell), W u x =
      (-(E : ℂ)/(f x : ℂ)^2 - (∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))*u x) :
    W = realProfileMul (opticalGaugeCorrection B f hB hf hfPos) -
        (E : ℂ) • realProfileMul ρ₀ + ((γ*E : ℝ) : ℂ) • axialProfileMultiplier b b.continuous := by
  let Q := realProfileMul (opticalGaugeCorrection B f hB hf hfPos)
  let M := realProfileMul ρ₀
  let N := axialProfileMultiplier b b.continuous
  apply ContinuousLinearMap.ext
  intro u
  simp only [add_apply,sub_apply,smul_apply]
  apply Lp.ext
  filter_upwards [hSymbol u,realProfileMul_ae (opticalGaugeCorrection B f hB hf hfPos) u,
    realProfileMul_ae ρ₀ u,fieldEntryCLM_ae (fun x _ _ => b x)
      (continuous_boundedField (fun _ _ => b.continuous)) 0 0 u,
    Lp.coeFn_add (Q u - (E : ℂ) • M u) (((γ*E : ℝ) : ℂ) • N u),
    Lp.coeFn_sub (Q u) ((E : ℂ) • M u),
    Lp.coeFn_smul (E : ℂ) (M u), Lp.coeFn_smul ((γ*E : ℝ) : ℂ) (N u)]
      with x hL hQ hM hN hAdd hSub hE hγE
  have hρC : ((f x : ℂ)^2)⁻¹ = (ρ₀ x : ℂ)-(γ : ℂ)*(b x : ℂ) := by
    exact_mod_cast (by simpa only [one_div] using hρ x : (f x^2)⁻¹ = ρ₀ x - γ*b x)
  change W u x = ((Q u - (E : ℂ) • M u) + ((γ*E : ℝ) : ℂ) • N u) x
  rw [hL,hAdd,Pi.add_apply,hSub,Pi.sub_apply,hE,hγE,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change _ = ((Q u) x - (E : ℂ) * (M u) x) + ((γ*E : ℝ) : ℂ) * (N u) x
  change N u x = (b x : ℂ) * u x at hN
  dsimp only [Q,M]
  rw [hQ,hM,hN,opticalGaugeCorrection_toComplex B f hB hf hfPos x,div_eq_mul_inv (-(E:ℂ)),hρC,
    Complex.ofReal_mul]
  ring

private theorem opticalGauge_fixedGraphPotential_split (U V : CellL2 →L[ℂ] CellL2)
    (b : C(Cell,ℝ)) (γ E : ℝ) :
    fixedGraphPotential (U - (E : ℂ) • V + ((γ*E : ℝ) : ℂ) • axialProfileMultiplier b b.continuous) =
      fixedGraphPotential (U - (E : ℂ) • V) + ((γ*E : ℝ) : ℂ) • axialProfileQuadratic b b.continuous := by
  ext u : 1
  simp only [fixedGraphPotential,axialProfileQuadratic,ContinuousLinearMap.comp_apply,
    add_apply,smul_apply,map_add,map_smul]

private theorem opticalGauge_replacePotential
    (J P Q P' : formGraph 0 →L[ℂ] formGraph 0) (L : CellL2 →L[ℂ] CellL2)
    (hEq : P + fixedGraphPotential L = Q)
    (hCong : J.adjoint.comp ((P + fixedGraphPotential L).comp J) = P' + fixedGraphPotential 0) :
    J.adjoint.comp (Q.comp J) = P' := by
  rw [← hEq,hCong]
  simp only [fixedGraphPotential,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,add_zero]

private theorem opticalGauge_potential_reorder
    (P S T : formGraph 0 →L[ℂ] formGraph 0) : P + (S+T) = P+T+S := by
  rw [add_comm S T,add_assoc]

set_option maxHeartbeats 750000 in
private theorem exists_optical_zeroEnergy_gauge
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (hS : ∀ x i j, B x i j = B x j i)
    (hBs : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (b ρ₀ : C(Cell,ℝ)) (γ E τ : ℝ) (hHeight : τ^2 = γ*E)
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfPos : ∀ x, 0 < f x)
    (hScale : ∀ x i j, A x i j = B x i j * f x^2)
    (hρ : ∀ x, 1 / f x ^ 2 = ρ₀ x - γ * b x) (k : Fin 3 → ℂ) :
    ∃ J : formGraph 0 →L[ℂ] formGraph 0, Function.Bijective J ∧
      J.adjoint.comp ((complexFormPencil B hB 0 k +
        ((τ^2 : ℝ) : ℂ) • axialProfileQuadratic b b.continuous +
        fixedGraphPotential (realProfileMul (opticalGaugeCorrection B f hBs hf hfPos) -
          (E : ℂ) • realProfileMul ρ₀)).comp J) = complexFormPencil A hA E k := by
  have hfC : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hm⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfC.continuousOn
  have hflo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x :=
    Eventually.of_forall (fun x => hm (mem_univ x))
  obtain ⟨L,J,_,hJ,hJcong,hL⟩ := variableScalar_complexGraph_congruence_with_symbol A B hA hB hS
    f hf (hfPos x₀) hflo hScale (scalarPhysicalFlux B f)
    (smooth_scalarPhysicalFlux B f hBs hf) (fun _ => Eventually.of_forall (fun _ => rfl)) 0 E
  have h0 (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), (0 : CellL2 →L[ℂ] CellL2) u x = 0*u x := by
    rw [zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx
    simpa only [Pi.zero_apply,zero_mul] using hx
  have hL' (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), L u x =
      (-(E : ℂ)/(f x : ℂ)^2-(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))*u x := by
    simpa only [zero_sub] using hL (fun _ => 0) h0 u
  let W := realProfileMul (opticalGaugeCorrection B f hBs hf hfPos)
  let M := (E : ℂ) • realProfileMul ρ₀
  let N := axialProfileQuadratic b b.continuous
  let P := complexFormPencil B hB 0 k
  have hSplit : L = W - M + ((γ*E : ℝ) : ℂ) • axialProfileMultiplier b b.continuous :=
    opticalGauge_split L B f hBs hf hfPos b ρ₀ γ E hρ hL'
  have hGraph : fixedGraphPotential L = fixedGraphPotential (W-M) + ((τ^2 : ℝ) : ℂ) • N := by
    rw [hSplit,opticalGauge_fixedGraphPotential_split,← hHeight]
  have hEq : P + fixedGraphPotential L =
      P + ((τ^2 : ℝ) : ℂ) • N + fixedGraphPotential (W-M) := by
    rw [hGraph]
    exact opticalGauge_potential_reorder _ _ _
  refine ⟨J,hJ,?_⟩
  exact opticalGauge_replacePotential J P _ (complexFormPencil A hA E k) L hEq (hJcong k)

set_option maxHeartbeats 750000 in
/-- Exact same-phase gauge for the physical density, at the source
matching height `sqrt (γ E)`. -/
theorem exists_optical_physical_congruence
    (A : Field) (hA : BoundedField A) (b ρ₀ : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGs : ∀ y i j, G y i j = G y j i)
    (c : TransversePhase) (d γ : ℝ) (hγ : 0 ≤ γ)
    (hB : BoundedField (stationaryField b (scaleTransverseTensor G (d^2)) c))
    (hBs : ∀ i j, SmoothPeriodicScalar
      (fun x => (stationaryField b (scaleTransverseTensor G (d^2)) c x i j : ℂ)))
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hfPos : ∀ x, 0 < f x)
    (hScale : ∀ x i j, A x i j = stationaryField b (scaleTransverseTensor G (d^2)) c x i j * f x^2)
    (hρ : ∀ x, 1 / f x ^ 2 = ρ₀ x - γ * b x)
    (E : ℝ) (hE : 0 ≤ E) (β : TransversePhase) :
    ∃ J : formGraph 0 →L[ℂ] formGraph 0, Function.Bijective J ∧
      J.adjoint.comp ((opticalMatchedGraphPencil b ρ₀
        (opticalGaugeCorrection (stationaryField b (scaleTransverseTensor G (d^2)) c) f hBs hf hfPos)
        G c β d (Real.sqrt (γ*E)) E hB).comp J) =
      complexFormPencil A hA E (complexLinkedPhase β c
        ((Real.pi : ℂ)+Complex.I*(Real.sqrt (γ*E) : ℂ))) := by
  let B := stationaryField b (scaleTransverseTensor G (d^2)) c
  let τ := Real.sqrt (γ*E)
  have hS : ∀ x i j, B x i j = B x j i := stationaryField_symmetric b _ c
    (fun y i j => by simp only [scaleTransverseTensor,hGs])
  let k := complexLinkedPhase β c ((Real.pi : ℂ)+Complex.I*(τ : ℂ))
  have hHeight : τ^2 = γ*E := Real.sq_sqrt (mul_nonneg hγ hE)
  exact exists_optical_zeroEnergy_gauge A B hA hB hS hBs b ρ₀ γ E τ hHeight f hf hfPos hScale hρ k

end PeriodicAcoustic.Class71

