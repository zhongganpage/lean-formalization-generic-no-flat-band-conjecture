import PeriodicAcoustic.Class66ComplexGauge
import PeriodicAcoustic.Class66MatchedPencil

/-! Exact physical scalar congruence followed by the energy-height
matching cancellation. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProduct InnerProductSpace

namespace PeriodicAcoustic.Class66

open Class43 Class47
attribute [local instance] circleHaarMeasureSpace

private theorem matchedGauge_mass_split
    (α f : Cell → ℝ) (γ E : ℝ) (hγ : 0 ≤ γ) (hα : ∀ x, 0 < α x)
    (hDensity : ∀ x, f x ^ 2 = 1+γ*α x)
    (hb : Continuous fun x => matchedAxialCoefficient (α x) γ)
    (w : Cell → ℂ) (W W₀ : CellL2 →L[ℂ] CellL2)
    (hW : ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x = (w x-(E : ℂ)/(f x : ℂ)^2)*v x)
    (hW₀ : ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W₀ v x = w x*v x) :
    W = W₀-(E : ℂ) • (1 : CellL2 →L[ℂ] CellL2)+
      ((γ*E : ℝ) : ℂ) • axialProfileMultiplier (fun x => matchedAxialCoefficient (α x) γ) hb := by
  let b := fun x => matchedAxialCoefficient (α x) γ
  let M := axialProfileMultiplier b hb
  have hM (v : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), M v x = (b x : ℂ)*v x :=
    fieldEntryCLM_ae (fun x _ _ => b x) (continuous_boundedField (fun _ _ => hb)) 0 0 v
  ext v : 1
  apply Lp.ext
  change ∀ᵐ x ∂(volume : Measure Cell), W v x =
    (W₀ v-(E : ℂ) • v+((γ*E : ℝ) : ℂ) • M v) x
  filter_upwards [hW v,hW₀ v,hM v,
    Lp.coeFn_add (W₀ v-(E : ℂ) • v) (((γ*E : ℝ) : ℂ) • M v),
    Lp.coeFn_sub (W₀ v) ((E : ℂ) • v),Lp.coeFn_smul (E : ℂ) v,
    Lp.coeFn_smul ((γ*E : ℝ) : ℂ) (M v)] with x hL hR hMx hAdd hSub hE hγE
  have hQ : (f x : ℂ)^2 = ((1+γ*α x : ℝ) : ℂ) := by exact_mod_cast hDensity x
  have hInv : (((1+γ*α x : ℝ) : ℂ))⁻¹ = 1-(γ : ℂ)*(b x : ℂ) := by
    exact_mod_cast reciprocal_matchedScale (α x) γ (matchedScale_pos (hα x) hγ).ne'
  rw [hL,hAdd,Pi.add_apply,hSub,Pi.sub_apply,hE,hγE,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,hR,hMx,hQ,div_eq_mul_inv,hInv,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 1400000 in
/-- The matched complex original pencil is congruent to the physical
stationary graph expression with a frozen quadratic axial term and
the exact scalar divergence potential. -/
theorem exists_original_matchedPencil_congruence
    (A : Field) (hA : BoundedField A) (α f : Cell → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hα : ∀ x, 0 < α x) (hDensity : ∀ x, f x^2 = 1+γ*α x) (hfPos : ∀ x, 1 ≤ f x)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hb : Continuous fun x => matchedAxialCoefficient (α x) γ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGs : ∀ y i j, G y i j = G y j i)
    (β c : Fin 2 → ℝ)
    (hB : BoundedField (stationaryField (fun x => matchedAxialCoefficient (α x) γ) G c))
    (hScale : ∀ x i j,
      A x i j = stationaryField (fun x => matchedAxialCoefficient (α x) γ) G c x i j * f x^2)
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hFlux : ∀ i,
      scalarPhysicalFlux (stationaryField (fun x => matchedAxialCoefficient (α x) γ) G c) f i
        =ᵐ[volume] p i)
    (r τ₀ E : ℝ) (hE : 0 ≤ E) :
    let τ := matchedHeight τ₀ γ E
    let b := fun x => matchedAxialCoefficient (α x) γ
    let B := stationaryField b G c
    let D := axialProfileDerivative b hb
    let Q := axialProfileQuadratic b hb
    ∃ (W₀ : CellL2 →L[ℂ] CellL2) (J : formGraph 0 →L[ℂ] formGraph 0),
      Function.Bijective J ∧
      J.adjoint.comp ((formPencil B hB E (linkedPhase β c r)+
        (Complex.I*(τ : ℂ)) • (D+((2*r : ℝ) : ℂ) • Q)-((τ₀^2 : ℝ) : ℂ) • Q+
        fixedGraphPotential W₀).comp J) =
        complexFormPencil A hA E (complexLinkedPhase β c ((r : ℂ)+Complex.I*(τ : ℂ))) ∧
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W₀ v x =
        (-(∑ i, scalarMomentum i (p i) x)/(f x : ℂ))*v x := by
  let b := fun x => matchedAxialCoefficient (α x) γ
  let B := stationaryField b G c
  have hfLower : ∀ᵐ x ∂(volume : Measure Cell), (1:ℝ) ≤ f x := Filter.Eventually.of_forall hfPos
  let hsB := stationaryField_symmetric b G c hGs
  have hZero (v : CellL2) : ∀ᵐ x ∂(volume : Measure Cell),
      (0 : CellL2 →L[ℂ] CellL2) v x = (0:ℂ)*v x := by
    rw [zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx
    simpa only [Pi.zero_apply,zero_mul] using hx
  obtain ⟨W₀,_,_,_,_,hW₀⟩ := variableScalar_complexGraph_congruence_with_symbol
    A B hA hB hsB f hf zero_lt_one hfLower hScale p hp hFlux 0 0
  obtain ⟨W,J,_,hJ,hCong,hW⟩ := variableScalar_complexGraph_congruence_with_symbol
    A B hA hB hsB f hf zero_lt_one hfLower hScale p hp hFlux 0 E
  let w := fun x => -(∑ i, scalarMomentum i (p i) x)/(f x : ℂ)
  have hW₀eq : ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W₀ v x = w x*v x := by
    intro v
    filter_upwards [hW₀ (fun _ => 0) hZero v] with x h
    simpa only [w,Complex.ofReal_zero,sub_self,zero_div,zero_sub,neg_div] using h
  have hWeq : ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
      (w x-(E : ℂ)/(f x : ℂ)^2)*v x := by
    intro v
    filter_upwards [hW (fun _ => 0) hZero v] with x h
    rw [h]
    simp only [w,zero_sub,neg_div]
    ring
  have hSplit := matchedGauge_mass_split α f γ E hγ hα hDensity hb w W W₀ hWeq hW₀eq
  let M := (formGraphValue 0)†.comp (formGraphValue 0)
  let Q := axialProfileQuadratic b hb
  have hPotential : fixedGraphPotential W =
      fixedGraphPotential W₀-(E:ℂ) • M+((γ*E : ℝ) : ℂ) • Q := by
    rw [hSplit]
    ext u : 1
    simp [fixedGraphPotential,axialProfileQuadratic,M,Q,b]
    change (formGraphValue 0).adjoint (((E : ℂ) • (1 : CellL2 →L[ℂ] CellL2)) (formGraphValue 0 u)) =
      (E : ℂ) • (formGraphValue 0).adjoint (formGraphValue 0 u)
    rw [smul_apply, one_apply_eq_self, map_smul]
  let τ := matchedHeight τ₀ γ E
  let k := complexLinkedPhase β c ((r : ℂ)+Complex.I*(τ : ℂ))
  have hPencil :
      complexFormPencil B hB 0 k+fixedGraphPotential W =
        formPencil B hB E (linkedPhase β c r)+
          (Complex.I*(τ : ℂ)) • (axialProfileDerivative b hb+((2*r : ℝ) : ℂ) • Q)-
          ((τ₀^2 : ℝ) : ℂ) • Q+fixedGraphPotential W₀ := by
    rw [hPotential,← matchedStationaryPencil_operator_identity b G β c hb hGc hB W₀ r τ₀ γ E hγ hE]
    dsimp only [M,Q,k,τ,B]
    abel
  have h := hCong k
  rw [hPencil] at h
  refine ⟨W₀,J,hJ,?_,hW₀eq⟩
  simpa only [fixedGraphPotential,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,
    add_zero,k,τ] using h

end PeriodicAcoustic.Class66
