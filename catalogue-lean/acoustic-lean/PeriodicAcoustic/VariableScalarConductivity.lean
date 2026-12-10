import PeriodicAcoustic.SmoothScalarConductivity
import PeriodicAcoustic.ObliqueMetric

/-! Scalar Liouville conjugation of variable symmetric coefficients. The
integration by parts differentiates the total flux B Df in each row. -/

noncomputable section
open MeasureTheory Filter UnitAddTorus Set
open scoped ComplexConjugate InnerProductSpace Topology ContDiff
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

private abbrev Op := CellL2 →L[ℂ] CellL2
private abbrev Symbol (L : Op) (f : Cell → ℂ) : Prop :=
  ∀ v, ∀ᵐ x ∂(volume : Measure Cell), L v x = f x * v x

private theorem symbol_eq {L M : Op} {f g : Cell → ℂ} (hL : Symbol L f) (hM : Symbol M g)
    (he : f =ᵐ[volume] g) (v : CellL2) : L v = M v := by
  apply Lp.ext
  filter_upwards [hL v,hM v,he] with x hl hm hx
  rw [hl,hm,hx]

private theorem symbol_comp {L M : Op} {f g : Cell → ℂ} (hL : Symbol L f) (hM : Symbol M g) :
    Symbol (L.comp M) (fun x => f x * g x) := by
  intro v
  filter_upwards [hL (M v),hM v] with x hl hm
  change L (M v) x = _
  rw [hl,hm,mul_assoc]

private theorem symbol_sum {L : Fin 3 → Op} {f : Fin 3 → Cell → ℂ} (h : ∀ j, Symbol (L j) (f j)) :
    Symbol (∑ j, L j) (fun x => ∑ j, f j x) := by
  intro v
  simp only [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => L j v),ae_all_iff.mpr (fun j => h j v)] with x hs ht
  rw [hs,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => ht j

private theorem symbol_sub {L M : Op} {f g : Cell → ℂ} (hL : Symbol L f) (hM : Symbol M g) :
    Symbol (L - M) (fun x => f x - g x) := by
  intro v
  filter_upwards [hL v,hM v,Lp.coeFn_sub (L v) (M v)] with x hl hm hx
  change (L v - M v : CellL2) x = _
  rw [hx,Pi.sub_apply,hl,hm,sub_mul]

private theorem symbol_inner {L M : Op} {f g : Cell → ℂ} (hL : Symbol L f) (hM : Symbol M g)
    (he : ∀ x, conj (f x) = g x) (u v : CellL2) : inner ℂ (L u) v = inner ℂ u (M v) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hL u,hM v] with x hu hv
  simp only [hu,hv,RCLike.inner_apply,map_mul,he]
  ring

def smoothL2Mul (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) : CellL2 →L[ℂ] CellL2 :=
  continuousScalarL2Mul ⟨f,hf.continuous⟩

private theorem smooth_symbol (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) :
    Symbol (smoothL2Mul f hf) f := continuousScalarL2Mul_ae ⟨f,hf.continuous⟩

theorem exists_smoothGraphMultiplier (k : Phase) (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) :
    ∃ G : formGraph k →L[ℂ] formGraph k, GraphMultiplier k (smoothL2Mul f hf)
      (fun j => smoothL2Mul (scalarMomentum j f) (smooth_scalarMomentum hf j)) G := by
  have ht (z : Cell → ℂ) (hz : SmoothPeriodicScalar z) (v : CellL2) :
      Tendsto (fun S => fourierScalarL2Mul S (mFourierCoeff z) v) atTop (𝓝 (smoothL2Mul z hz v)) :=
    tendsto_fourierScalarL2Mul_apply ⟨z,hz.continuous⟩
      (hz.summable_fourierCoeff_of_lattice 4 (fourierIndex_summable_real_norm_inv_pow 4 (by decide))).of_norm v
  have hd (j : Fin 3) (v : CellL2) : Tendsto (fun S => fourierScalarL2Mul S
      (scalarDCoeff (mFourierCoeff f) j) v) atTop (𝓝 (smoothL2Mul (scalarMomentum j f) (smooth_scalarMomentum hf j) v)) := by
    rw [← fourier_scalarMomentum hf j]
    exact ht _ _ v
  obtain ⟨G,hG,_⟩ := exists_graphMultiplier_of_fourier_approx (l := atTop) k (fun S : Finset Index => S) (fun _ => mFourierCoeff f)
    (smoothL2Mul f hf) (fun j => smoothL2Mul (scalarMomentum j f) (smooth_scalarMomentum hf j))
    (ht f hf) hd
  exact ⟨G,hG⟩

private theorem variable_form_split (A B : Field) (hbA : BoundedField A) (hbB : BoundedField B)
    (k : Phase) (M : Op) (D P R : Fin 3 → Op) (G : formGraph k →L[ℂ] formGraph k)
    (hG : GraphMultiplier k M D G)
    (hP : ∀ i, ∃ GD : Fin 3 → Op, ∃ T : formGraph k →L[ℂ] formGraph k, GraphMultiplier k (P i) GD T ∧ GD i = R i)
    (hM : ∀ v u, inner ℂ (M v) u = inner ℂ v (M u))
    (hD : ∀ i v u, inner ℂ (D i v) u = -inner ℂ v (D i u))
    (hscaled : ∀ i j u, M (fieldEntryCLM B hbB i j (M u)) = fieldEntryCLM A hbA i j u)
    (hflux : ∀ i j u, M (fieldEntryCLM B hbB i j (D j u)) = fieldEntryCLM B hbB i j (D j (M u)))
    (hsym : ∀ i j u, D i (fieldEntryCLM B hbB i j u) = fieldEntryCLM B hbB j i (D i u))
    (hrow : ∀ i u, (∑ j, fieldEntryCLM B hbB i j (D j u)) = P i u)
    (v u : formGraph k) :
    weakForm B (formGraphEquiv k (G v)) (formGraphEquiv k (G u)) =
      weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
      inner ℂ (formGraphValue k v) ((∑ i, R i) (M (formGraphValue k u))) := by
  let g := formGraphGrad k
  let V := formGraphValue k
  let b := fieldEntryCLM B hbB
  let a := fieldEntryCLM A hbA
  have pair (i j : Fin 3) :
      inner ℂ (g i (G v)) (b i j (g j (G u))) =
      inner ℂ (g i v) (a i j (g j u)) +
      inner ℂ (g i v) (b i j (D j (M (V u)))) -
      inner ℂ (V v) (b j i (D i (g j (G u)))) := by
    rw [show g i (G v) = _ from hG.grad v i,inner_add_left,hD,hsym,hM]
    conv_lhs =>
      lhs
      rw [show g j (G u) = _ from hG.grad u j,map_add,map_add,inner_add_right,hscaled,hflux]
    ring
  have parts i : inner ℂ (g i v) (P i (M (V u))) - inner ℂ (V v) (P i (g i (G u))) =
      inner ℂ (V v) (R i (M (V u))) := by
    obtain ⟨GD,T,hT,hr⟩ := hP i
    have hp := formGraphGrad_pairing k i v (T (G u))
    rw [hT.value,hT.grad,hG.value,hr,inner_add_right] at hp
    exact sub_eq_of_eq_add (hp.trans (add_comm _ _))
  rw [weakForm_eq_fieldEntryCLM _ hbB,weakForm_eq_fieldEntryCLM _ hbA]
  change (∑ i, ∑ j, inner ℂ (g i (G v)) (b i j (g j (G u)))) =
    (∑ i, ∑ j, inner ℂ (g i v) (a i j (g j u))) + _
  simp only [pair,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => inner ℂ (V v) (b j i (D i (g j (G u)))))]
  simp only [← inner_sum,show ∀ i w, ∑ j, b i j (D j w) = P i w from hrow]
  simp only [sum_apply,inner_sum]
  rw [add_sub_assoc,← Finset.sum_sub_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => parts i)

def scalarPhysicalFlux (B : Field) (f : Cell → ℝ) (i : Fin 3) (x : Cell) : ℂ :=
  ∑ j, (B x i j : ℂ) * scalarMomentum j (fun y => (f y : ℂ)) x

/-- Variable-coefficient Liouville congruence on the entire form graph,
including the common multiplier and the scalar symbol of the correction. -/
theorem variableScalar_graph_congruence_with_symbol (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ x i j, B x i j = B x j i) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (hs : ∀ x i j, A x i j = B x i j * f x ^ 2)
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hflux : ∀ i, scalarPhysicalFlux B f i =ᵐ[volume] p i)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    let z := fun x => (f x : ℂ)
    let M := smoothL2Mul z hf
    ∃ W : CellL2 →L[ℂ] CellL2, Function.Injective M ∧
      (∀ k, ∃ G : formGraph k →L[ℂ] formGraph k,
        GraphMultiplier k M (fun i => smoothL2Mul (scalarMomentum i z) (smooth_scalarMomentum hf i)) G ∧
        Function.Bijective G ∧ ∀ v u : formGraph k,
          weakForm B (formGraphEquiv k (G v)) (formGraphEquiv k (G u)) +
            inner ℂ (formGraphValue k (G v)) (W (formGraphValue k (G u))) =
          weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
            inner ℂ (formGraphValue k v) (Q (formGraphValue k u)) -
            (E : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k u)) ∧
      ∀ θ : Cell → ℂ, (∀ v, ∀ᵐ x ∂(volume : Measure Cell), Q v x = θ x * v x) →
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
        ((θ x - E)/(f x : ℂ)^2 - (∑ i, scalarMomentum i (p i) x)/(f x : ℂ)) * v x := by
  let z := fun x => (f x : ℂ)
  let M := smoothL2Mul z hf
  let d i := scalarMomentum i z
  let D i := smoothL2Mul (d i) (smooth_scalarMomentum hf i)
  let P i := smoothL2Mul (p i) (hp i)
  let R i := smoothL2Mul (scalarMomentum i (p i)) (smooth_scalarMomentum (hp i) i)
  let b := fieldEntryCLM B hB
  have hM : Symbol M z := smooth_symbol _ _
  have hD i : Symbol (D i) (d i) := smooth_symbol _ _
  have hbi i j : Symbol (b i j) (fun x => (B x i j : ℂ)) := fieldEntryCLM_ae B hB i j
  have hd (i : Fin 3) (x : Cell) : conj (d i x) = -d i x := by
    change conj (-Complex.I * coordinateDeriv i (fun y => (f y : ℂ)) x) = -(-Complex.I * _)
    rw [coordinateDeriv_ofReal f hf i]
    simp
  have hskew (i : Fin 3) (g h : CellL2) : inner ℂ (D i g) h = -inner ℂ g (D i h) := by
    have hneg : Symbol (-(D i)) (fun x => -d i x) := by
      intro w
      filter_upwards [hD i w,Lp.coeFn_neg (D i w)] with x hw hn
      change (-(D i w) : CellL2) x = _
      rw [hn,Pi.neg_apply,hw,neg_mul]
    simpa only [neg_apply,inner_neg_right] using symbol_inner (hD i) hneg (hd i) g h
  have hc := physical_scalar_coercive f M hM m hfloor
  let J := (hc.equiv hm).symm.toContinuousLinearMap
  have hJ (g : CellL2) : J (M g) = g := (hc.equiv hm).symm_apply_apply g
  let L := (∑ i, R i).comp M
  let W := J.adjoint.comp ((Q - L - (E : ℂ) • (1 : Op)).comp J)
  refine ⟨W,(hc.equiv hm).injective,⟨fun k => ?_,?_⟩⟩
  swap
  · intro θ hθ
    have hIJ : Symbol J (fun x => (f x : ℂ)⁻¹) := by
      intro v
      have hmj : M (J v) = v := (hc.equiv hm).apply_symm_apply v
      have hv := hM (J v)
      rw [hmj] at hv
      filter_upwards [hv,hfloor] with x hx hfx
      have hn : (f x : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hfx).ne'
      change v x = (f x : ℂ) * J v x at hx
      rw [hx,inv_mul_cancel_left₀ hn]
    have hJadj : J.adjoint = J := by
      apply ContinuousLinearMap.ext
      intro u
      apply ext_inner_left ℂ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact symbol_inner hIJ hIJ (fun x => by simp) v u
    have hE : Symbol ((E : ℂ) • (1 : Op)) (fun _ => (E : ℂ)) := by
      intro v
      filter_upwards [Lp.coeFn_smul (E : ℂ) v] with x hx
      exact hx
    have hR := symbol_sum (fun i => smooth_symbol (scalarMomentum i (p i)) (smooth_scalarMomentum (hp i) i))
    have ht := symbol_comp hIJ (symbol_comp (symbol_sub (symbol_sub hθ (symbol_comp hR hM)) hE) hIJ)
    intro v
    have hv := ht v
    change ∀ᵐ x ∂(volume : Measure Cell), J.adjoint ((Q-L-(E:ℂ) • (1:Op)) (J v)) x = _
    rw [hJadj]
    filter_upwards [hv,hfloor] with x hx hfx
    change J ((Q-L-(E:ℂ) • (1:Op)) (J v)) x =
      (f x:ℂ)⁻¹ * ((θ x - (∑ i, scalarMomentum i (p i) x) * (f x : ℂ) - E) * (f x:ℂ)⁻¹) * v x at hx
    rw [hx]
    have hn : (f x : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hfx).ne'
    field_simp
    ring
  obtain ⟨G,hG⟩ := exists_smoothGraphMultiplier k z hf
  refine ⟨G,hG,graphMultiplier_bijective hG hm hc,?_⟩
  intro v u
  have hpgraph i : ∃ GD : Fin 3 → Op, ∃ T : formGraph k →L[ℂ] formGraph k,
      GraphMultiplier k (P i) GD T ∧ GD i = R i := by
    obtain ⟨T,hT⟩ := exists_smoothGraphMultiplier k (p i) (hp i)
    exact ⟨_,T,hT,rfl⟩
  have hsplit := variable_form_split A B hA hB k M D P R G hG hpgraph
    (symbol_inner hM hM (fun x => Complex.conj_ofReal _)) hskew
    (fun i j w => symbol_eq (symbol_comp hM (symbol_comp (hbi i j) hM)) (fieldEntryCLM_ae A hA i j)
      (Eventually.of_forall fun x => by simp only [hs,Complex.ofReal_mul,Complex.ofReal_pow,z]; ring) w)
    (fun i j w => symbol_eq (symbol_comp hM (symbol_comp (hbi i j) (hD j)))
      (symbol_comp (hbi i j) (symbol_comp (hD j) hM)) (Eventually.of_forall fun x => by ring) w)
    (fun i j w => symbol_eq (symbol_comp (hD i) (hbi i j)) (symbol_comp (hbi j i) (hD i))
      (Eventually.of_forall fun x => by dsimp only; rw [hsym x i j,mul_comm]) w)
    (fun i w => by
      have he := symbol_eq (symbol_sum (fun j => symbol_comp (hbi i j) (hD j)))
        (smooth_symbol (p i) (hp i)) (hflux i) w
      simpa only [sum_apply,ContinuousLinearMap.comp_apply] using he) v u
  have hvalue (w : formGraph k) : formGraphValue k (G w) = M (formGraphValue k w) := hG.value w
  rw [hsplit,hvalue,hvalue]
  simp only [W,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  simp only [hJ,sub_apply,smul_apply,one_apply_eq_self,inner_sub_right,inner_smul_right]
  change _ + (inner ℂ _ (Q _) - inner ℂ _ ((∑ i, R i) (M _)) - _) = _
  ring

/-- Variable-coefficient Liouville congruence with a smooth representative
for each component of the physical flux. The tensor entries themselves
may be merely bounded measurable. A single correction works at all phases. -/
theorem variableScalar_congruence_with_symbol (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ x i j, B x i j = B x j i) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (hs : ∀ x i j, A x i j = B x i j * f x ^ 2)
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hflux : ∀ i, scalarPhysicalFlux B f i =ᵐ[volume] p i)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    ∃ W : CellL2 →L[ℂ] CellL2, (∀ k, PresentWithPotential A Q k E ↔ PresentWithPotential B W k 0) ∧
      ∀ θ : Cell → ℂ, (∀ v, ∀ᵐ x ∂(volume : Measure Cell), Q v x = θ x * v x) →
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
        ((θ x - E)/(f x : ℂ)^2 - (∑ i, scalarMomentum i (p i) x)/(f x : ℂ)) * v x := by
  obtain ⟨W,_,hG,hSymbol⟩ := variableScalar_graph_congruence_with_symbol A B hA hB hsym f hf
    hm hfloor hs p hp hflux Q E
  refine ⟨W,fun k => ?_,hSymbol⟩
  obtain ⟨G,_,hBij,hPair⟩ := hG k
  exact potential_present_congr A B k k E Q W G hBij hPair

theorem variableScalar_exists_potential_of_flux (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ x i j, B x i j = B x j i) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (hs : ∀ x i j, A x i j = B x i j * f x ^ 2)
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hflux : ∀ i, scalarPhysicalFlux B f i =ᵐ[volume] p i)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    ∃ W : CellL2 →L[ℂ] CellL2, ∀ k, PresentWithPotential A Q k E ↔ PresentWithPotential B W k 0 := by
  obtain ⟨W,hW,_⟩ := variableScalar_congruence_with_symbol A B hA hB hsym f hf hm hfloor hs p hp hflux Q E
  exact ⟨W,hW⟩

/-- Smooth variable symmetric coefficients give smooth total flux for
every smooth positive modulation. -/
theorem smooth_scalarPhysicalFlux (B : Field) (f : Cell → ℝ)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i : Fin 3) :
    SmoothPeriodicScalar (scalarPhysicalFlux B f i) := by
  change ContDiff ℝ ∞ (fun y => ∑ j, (B (torusProjection y) i j : ℂ) * scalarMomentum j _ (torusProjection y))
  exact ContDiff.sum fun j _ => (hB i j).mul (smooth_scalarMomentum hf j)

/-- Positive scalar modulations of an axial product tensor have no flat
bands if the underlying flux B Df has smooth components. The original
tensor may vary in all three coordinates. -/
theorem axialProduct_scalarFlux_omitted_in_open (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ x i j, B x i j = B x j i) (b a : ℝ) (hb : 0 < b) (hprod : AxialProduct B b)
    (ha : 0 < a) (hell : RealElliptic B a) (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    (hs : ∀ x i j, A x i j = B x i j * f x ^ 2)
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hflux : ∀ i, scalarPhysicalFlux B f i =ᵐ[volume] p i)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential A Q k E := by
  obtain ⟨W,hW⟩ := variableScalar_exists_potential_of_flux A B hA hB hsym f hf hm hfloor hs p hp hflux Q E
  obtain ⟨k,hk,homit⟩ := axialProduct_omitted_in_open B hB hsym b a hb hprod ha hell W 0 U ho hne
  exact ⟨k,hk,fun h => homit ((hW k).mp h)⟩

/-- Smooth positive modulation of a smooth symmetric axial product tensor
with any phase-independent bounded lower-order perturbation. -/
theorem axialProduct_scalarSmooth_omitted_in_open (B : Field)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hsym : ∀ x i j, B x i j = B x j i) (b a : ℝ) (hb : 0 < b) (hprod : AxialProduct B b)
    (ha : 0 < a) (hell : RealElliptic B a) (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (hpos : ∀ x, 0 < f x) (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential (fun x i j => B x i j * f x^2) Q k E := by
  have hz : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hbc (i j : Fin 3) : Continuous (fun x => B x i j) := Complex.continuous_re.comp (hB i j).continuous
  have hfc : Continuous f := Complex.continuous_re.comp hz.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hfc.continuousOn
  exact axialProduct_scalarFlux_omitted_in_open _ B (continuous_boundedField (fun i j => (hbc i j).mul (hfc.pow 2)))
    (continuous_boundedField hbc) hsym b a hb hprod ha hell f hz (hpos x₀)
    (Eventually.of_forall fun x => hmin (mem_univ x)) (fun _ _ _ => rfl) _ (smooth_scalarPhysicalFlux B f hB hz)
    (fun _ => Filter.EventuallyEq.rfl) Q E U ho hne

/-- Scalar modulation of an axially invariant metric with B d parallel
to the marked axis. The modulated tensor may depend on every coordinate. -/
theorem obliqueMetric_scalarSmooth_omitted_in_open (B : Field)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j : ℂ)))
    (hsym : ∀ x i j, B x i j = B x j i) (d : Phase) (hn : d 0 = 1) (hinv : AxiallyInvariant B)
    (hcol : ∀ x i, i ≠ 0 → ∑ j, d j * B x i j = 0) (a : ℝ) (ha : 0 < a) (hell : RealElliptic B a)
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (Q : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential (fun x i j => B x i j * f x^2) Q k E := by
  have hz : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hbc (i j : Fin 3) : Continuous (fun x => B x i j) := Complex.continuous_re.comp (hB i j).continuous
  have hfc : Continuous f := Complex.continuous_re.comp hz.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hfc.continuousOn
  obtain ⟨W, hW⟩ := variableScalar_exists_potential_of_flux _ B (continuous_boundedField (fun i j => (hbc i j).mul (hfc.pow 2)))
    (continuous_boundedField hbc) hsym f hz (hpos x₀) (Eventually.of_forall fun x => hmin (mem_univ x))
    (fun _ _ _ => rfl) _ (smooth_scalarPhysicalFlux B f hB hz) (fun _ => Filter.EventuallyEq.rfl) Q E
  obtain ⟨k,hk,homit⟩ := obliqueMetric_omitted_in_open B (continuous_boundedField hbc) hsym d hn hinv hcol
    a ha hell W 0 U ho hne
  exact ⟨k,hk,fun h => homit ((hW k).mp h)⟩

end PeriodicAcoustic
