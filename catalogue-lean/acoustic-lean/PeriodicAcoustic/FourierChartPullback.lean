import PeriodicAcoustic.CoordinateTransport

/-! Construct the Sobolev pullback by checking the shifted chain rule on
individual Fourier characters. -/

noncomputable section

open UnitAddTorus MeasureTheory Filter
open scoped Topology BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def phaseGraphMode (k : Phase) (n : Index) : formGraph k := (formGraphEquiv k).symm (modeVector k n)

@[simp] theorem phaseGraphMode_value (k : Phase) (n : Index) :
    formGraphValue k (phaseGraphMode k n) = mFourierBasis (d := Fin 3) n := rfl

@[simp] theorem phaseGraphMode_grad (k : Phase) (n : Index) (j : Fin 3) :
    formGraphGrad k j (phaseGraphMode k n) = (momentum k n j : ℂ) • mFourierBasis (d := Fin 3) n := rfl

/-- Fourier partial sums converge to the vector in the full graph norm. -/
theorem hasSum_phaseGraphMode (k : Phase) (u : formGraph k) :
    HasSum (fun n => mFourierCoeff (formGraphValue k u) n • phaseGraphMode k n) u := by
  let c := mFourierCoeff (formGraphValue k u)
  let T (S : Finset Index) : formGraph k := ∑ n ∈ S, c n • phaseGraphMode k n
  change Tendsto T atTop (𝓝 u)
  apply tendsto_subtype_rng.mpr
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)
  have h : Tendsto (fun S => e (T S : FormAmbient)) atTop (𝓝 (e u.1)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    cases j with
    | none =>
      change Tendsto (fun S => formGraphValue k (T S)) atTop (𝓝 (formGraphValue k u))
      simp only [T, map_sum, map_smul, phaseGraphMode_value, c]
      change HasSum (fun n => mFourierCoeff (formGraphValue k u) n • mFourierBasis n) _
      simpa only [mFourierBasis_repr] using mFourierBasis.hasSum_repr (formGraphValue k u)
    | some j =>
      change Tendsto (fun S => formGraphGrad k j (T S)) atTop (𝓝 (formGraphGrad k j u))
      have hcoeff (n : Index) : c n * (momentum k n j : ℂ) =
          mFourierBasis.repr (formGraphGrad k j u) n := by
        rw [mFourierBasis_repr, mul_comm]
        exact ((mem_formGraph k _).mp u.property j n).symm
      simp only [T, map_sum, map_smul, phaseGraphMode_grad, smul_smul, hcoeff]
      exact mFourierBasis.hasSum_repr (formGraphGrad k j u)
  simpa only [Function.comp_def, e.symm_apply_apply] using (e.symm.continuous.tendsto _).comp h

/-- The candidate value and derivatives after a bounded change of variables. -/
private def pullbackAmbient (k : Phase) (T : CellL2 →L[ℂ] CellL2)
    (D : Fin 3 → Fin 3 → CellL2 →L[ℂ] CellL2) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      t.elim (T.comp (formGraphValue k)) (fun p => ∑ i, (D p i).comp (formGraphGrad k i))))

private theorem pullbackAmbient_val (q : Phase) (T : CellL2 →L[ℂ] CellL2) (D) (u : formGraph q) :
    pullbackAmbient q T D u none = T (formGraphValue q u) := rfl

private theorem pullbackAmbient_grad (q : Phase) (T : CellL2 →L[ℂ] CellL2) (D) (u : formGraph q) (p : Fin 3) :
    pullbackAmbient q T D u (some p) = ∑ i, D p i (formGraphGrad q i u) := by
  change (∑ i, (D p i).comp (formGraphGrad q i)) u = _
  rw [sum_apply]
  rfl

/-- On a character, the derivative of the untransformed mode is just its
shifted momentum times that mode. This is the only graph-membership test. -/
def ChainOnCharacters (q k : Phase) (T : CellL2 →L[ℂ] CellL2)
    (D : Fin 3 → Fin 3 → CellL2 →L[ℂ] CellL2) : Prop :=
  ∀ n : Index, ∃ w : formGraph k, formGraphValue k w = T (mFourierBasis n) ∧
    ∀ p, formGraphGrad k p w = ∑ i, (momentum q n i : ℂ) • D p i (mFourierBasis n)

theorem ChainOnCharacters.exists_graphMap {q k : Phase} {T : CellL2 →L[ℂ] CellL2}
    {D : Fin 3 → Fin 3 → CellL2 →L[ℂ] CellL2} (h : ChainOnCharacters q k T D) :
    ∃ G : formGraph q →L[ℂ] formGraph k, (∀ u, formGraphValue k (G u) = T (formGraphValue q u)) ∧
      ∀ u p, formGraphGrad k p (G u) = ∑ i, D p i (formGraphGrad q i u) := by
  let C := pullbackAmbient q T D
  have hmode (n : Index) : C (phaseGraphMode q n) ∈ formGraph k := by
    obtain ⟨w, hw, hg⟩ := h n
    convert w.property using 1
    ext1 j
    cases j with
    | none =>
      change pullbackAmbient q T D (phaseGraphMode q n) none = formGraphValue k w
      rw [pullbackAmbient_val, phaseGraphMode_value, hw]
    | some p =>
      change pullbackAmbient q T D (phaseGraphMode q n) (some p) = formGraphGrad k p w
      rw [pullbackAmbient_grad, hg]
      simp only [phaseGraphMode_grad, map_smul]
  have hmem (u : formGraph q) : C u ∈ formGraph k := by
    have hs := C.hasSum (hasSum_phaseGraphMode q u)
    apply (isClosed_formGraph k).mem_of_tendsto hs
    exact Eventually.of_forall fun S => (formGraph k).sum_mem fun n _ => by
      rw [map_smul]
      exact (formGraph k).smul_mem _ (hmode n)
  refine ⟨C.codRestrict (formGraph k) hmem, fun u => pullbackAmbient_val q T D u, ?_⟩
  exact fun u p => pullbackAmbient_grad q T D u p

/-- A physical inverse and the reverse character tests make the graph
pullback a continuous linear equivalence. -/
theorem exists_graphEquiv_of_character_chains (q k : Phase) (T : CellL2 ≃L[ℂ] CellL2)
    (D R : Fin 3 → Fin 3 → CellL2 →L[ℂ] CellL2)
    (h : ChainOnCharacters q k T.toContinuousLinearMap D)
    (hr : ChainOnCharacters k q T.symm.toContinuousLinearMap R) :
    ∃ G : formGraph q ≃L[ℂ] formGraph k, (∀ u, formGraphValue k (G u) = T (formGraphValue q u)) ∧
      ∀ u p, formGraphGrad k p (G u) = ∑ i, D p i (formGraphGrad q i u) := by
  obtain ⟨G, hv, hg⟩ := h.exists_graphMap
  obtain ⟨H, hvr, _⟩ := hr.exists_graphMap
  have hinj (s : Phase) : Function.Injective (formGraphValue s) := by
    intro u v he
    apply sub_eq_zero.mp
    apply formGraph_zero_of_value_zero s
    rw [map_sub, he, sub_self]
  have hleft (u : formGraph q) : H (G u) = u := by
    apply hinj q
    rw [hvr,hv]
    exact T.symm_apply_apply _
  have hright (u : formGraph k) : G (H u) = u := by
    apply hinj k
    rw [hv,hvr]
    exact T.apply_symm_apply _
  have hbij : Function.Bijective G := ⟨Function.LeftInverse.injective hleft, fun u => ⟨H u, hright u⟩⟩
  exact ⟨ContinuousLinearEquiv.ofBijective G (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), hv, hg⟩

/-- Pull back a derivative and multiply by the corresponding Jacobian entry. -/
def chartJacobianFactor (D : Field) (hD : BoundedField D) (T : CellL2 →L[ℂ] CellL2)
    (p i : Fin 3) : CellL2 →L[ℂ] CellL2 := (fieldEntryCLM D hD i p).comp T

/-- Construct the physical chart data used in the volume-change theorem from
bounded L² pullback and two families of character checks. -/
theorem exists_fibreCoordinatePullback_of_characters (q k : Phase) (F : Cell → Cell)
    (D : Field) (hD : BoundedField D) (T : CellL2 ≃L[ℂ] CellL2) (phase : Cell → ℂ)
    (hu : ∀ᵐ x ∂(volume : Measure Cell), star (phase x) * phase x = 1)
    (hT : ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T g x = phase x * g (F x))
    (h : ChainOnCharacters q k T.toContinuousLinearMap (chartJacobianFactor D hD T.toContinuousLinearMap))
    (R : Fin 3 → Fin 3 → CellL2 →L[ℂ] CellL2)
    (hr : ChainOnCharacters k q T.symm.toContinuousLinearMap R) :
    Nonempty (FibreCoordinatePullback F D k q) := by
  let J := chartJacobianFactor D hD T.toContinuousLinearMap
  obtain ⟨G, hv, hg⟩ := exists_graphEquiv_of_character_chains q k T J R h hr
  refine ⟨⟨G, phase, hu, fun u => ?_, fun u p => ?_⟩⟩
  · rw [hv]
    exact hT _
  · let g (i : Fin 3) := formGraphGrad q i u
    have he (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell), J p i (g i) x =
        (D x i p : ℂ) * (phase x * g i (F x)) := by
      filter_upwards [fieldEntryCLM_ae D hD i p (T (g i)), hT (g i)] with x h₁ h₂
      exact h₁.trans (by rw [h₂])
    rw [hg]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => J p i (g i)),
      ae_all_iff.mpr he] with x hx hterm
    change (∑ i, J p i (g i)) x = phase x * ∑ i, (D x i p : ℂ)*g i (F x)
    rw [hx]
    simp only [Finset.sum_apply, hterm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end PeriodicAcoustic
