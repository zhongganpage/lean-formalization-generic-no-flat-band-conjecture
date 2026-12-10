import PeriodicAcoustic.VariableScalarConductivity
import PeriodicAcoustic.PotentialAffineResolventCompactness
import PeriodicAcoustic.ComplexAnalyticSchur
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The exact scalar gauge congruence extends from real phases to the
entire complex Bloch pencil on the same fixed Sobolev graph. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProduct InnerProductSpace Topology

namespace PeriodicAcoustic.Class66

attribute [local instance] circleHaarMeasureSpace

private theorem entire_eq_of_real_phases
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {F G : (Fin 3 → ℂ) → Y} (hF : ∀ z, AnalyticAt ℂ F z) (hG : ∀ z, AnalyticAt ℂ G z)
    (hReal : ∀ k : Phase, F (fun j => (k j : ℂ)) = G (fun j => (k j : ℂ))) :
    F = G := by
  funext z
  let a : Phase := fun j => (z j).re
  let b : Phase := fun j => (z j).im
  let line (t : ℂ) : Fin 3 → ℂ := (fun j => (a j : ℂ))+t • (fun j => (b j : ℂ))
  have hLine (t : ℂ) : AnalyticAt ℂ line t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hCurrent : line Complex.I = z := by
    funext j
    change ((z j).re : ℂ)+Complex.I*((z j).im : ℂ) = z j
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  have hF₁ : AnalyticOnNhd ℂ (F ∘ line) Set.univ := fun t _ => (hF (line t)).comp (hLine t)
  have hG₁ : AnalyticOnNhd ℂ (G ∘ line) Set.univ := fun t _ => (hG (line t)).comp (hLine t)
  have hReal₁ (t : ℝ) : (F ∘ line) (t : ℂ) = (G ∘ line) (t : ℂ) := by
    change F (line (t : ℂ)) = G (line (t : ℂ))
    have hline_eq : line (t : ℂ) = fun j => ((a+t • b) j : ℂ) := by
      funext j
      simp [line,smul_eq_mul]
    rw [hline_eq]
    exact hReal (a+t • b)
  have hT : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro t ht
    simpa using ht
  have hFreq : ∃ᶠ t : ℂ in 𝓝[≠] 0, (F ∘ line) t = (G ∘ line) t :=
    hT.frequently (Eventually.of_forall hReal₁).frequently
  have h := congrFun (hF₁.eq_of_frequently_eq hG₁ hFreq) Complex.I
  change F (line Complex.I) = G (line Complex.I) at h
  rwa [hCurrent] at h

set_option maxHeartbeats 1200000 in
/-- The exact two-sided graph gauge and its scalar potential carry over
to every complex phase with one phase-independent, bijective graph
multiplier. -/
theorem variableScalar_complexGraph_congruence_with_symbol
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ x i j, B x i j = B x j i) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (hs : ∀ x i j, A x i j = B x i j * f x ^ 2)
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hflux : ∀ i, scalarPhysicalFlux B f i =ᵐ[volume] p i)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    let z := fun x => (f x : ℂ)
    let M := smoothL2Mul z hf
    ∃ (W : CellL2 →L[ℂ] CellL2) (G : formGraph 0 →L[ℂ] formGraph 0),
      GraphMultiplier 0 M (fun i => smoothL2Mul (scalarMomentum i z) (smooth_scalarMomentum hf i)) G ∧
      Function.Bijective G ∧
      (∀ k : Fin 3 → ℂ,
        G.adjoint.comp ((complexFormPencil B hB 0 k+fixedGraphPotential W).comp G) =
          complexFormPencil A hA E k+fixedGraphPotential Q) ∧
      ∀ θ : Cell → ℂ, (∀ v, ∀ᵐ x ∂(volume : Measure Cell), Q v x = θ x * v x) →
        ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
          ((θ x - E)/(f x : ℂ)^2 - (∑ i, scalarMomentum i (p i) x)/(f x : ℂ)) * v x := by
  obtain ⟨W,_,hAll,hSymbol⟩ :=
    variableScalar_graph_congruence_with_symbol A B hA hB hsym f hf hm hfloor hs p hp hflux Q E
  obtain ⟨G,hG,hBij,_⟩ := hAll 0
  let F (k : Fin 3 → ℂ) := G.adjoint.comp ((complexFormPencil B hB 0 k+fixedGraphPotential W).comp G)
  let J (k : Fin 3 → ℂ) := complexFormPencil A hA E k+fixedGraphPotential Q
  have hF₁ (k : Fin 3 → ℂ) : AnalyticAt ℂ F k := Schur.analyticAt_comp_complex analyticAt_const
    (Schur.analyticAt_comp_complex ((analyticAt_complexFormPencil B hB 0 k).add analyticAt_const)
      analyticAt_const)
  have hJ₁ (k : Fin 3 → ℂ) : AnalyticAt ℂ J k :=
    (analyticAt_complexFormPencil A hA E k).add analyticAt_const
  have hReal (k : Phase) :
      G.adjoint.comp ((formPencil B hB 0 k+fixedGraphPotential W).comp G) =
        formPencil A hA E k+fixedGraphPotential Q := by
    obtain ⟨Gk,hGk,_,hPair⟩ := hAll k
    let S := formGraphShift 0 k
    have hSame (u : formGraph 0) : Gk (S u) = S (G u) := by
      apply sub_eq_zero.mp
      apply formGraph_zero_of_value_zero k
      rw [map_sub,hGk.value]
      simp only [S,formGraphValue_shift,hG.value,sub_self]
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,add_apply,
      inner_add_right,inner_formPencil_physical,inner_fixedGraphPotential,Complex.ofReal_zero,
      zero_mul,sub_zero]
    have h := hPair (S v) (S u)
    rw [hSame v,hSame u,add_sub_right_comm] at h
    simpa only [S,formGraphValue_shift] using h
  have hEqual : F = J := entire_eq_of_real_phases hF₁ hJ₁ (fun k => by
    simpa only [F,J,← formPencil_eq_complexFormPencil] using hReal k)
  exact ⟨W,G,hG,hBij,fun k => congrFun hEqual k,hSymbol⟩

end PeriodicAcoustic.Class66
