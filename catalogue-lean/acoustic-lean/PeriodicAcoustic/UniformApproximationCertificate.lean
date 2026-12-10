import PeriodicAcoustic.RationalSchurPoint
import PeriodicAcoustic.WeightedComplexSchurInterval

/-! Uniform perturbation estimates for the physical Bloch form and finite
Schur trials. Coefficient errors are measured in the essential supremum of
the individual real entries. -/

noncomputable section

open ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Entrywise essential supremum error between two bounded tensor fields. -/
def EntrywiseUniformError (A B : Field) (δ : ℝ) : Prop :=
  ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j - B x i j| ≤ δ

theorem fieldEntryCLM_sub_norm_le_of_uniform_error (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hAB : EntrywiseUniformError A B δ) (i j : Fin 3) :
    ‖fieldEntryCLM A hA i j - fieldEntryCLM B hB i j‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (fieldEntryCLM A hA i j f) (fieldEntryCLM B hB i j f),
    fieldEntryCLM_ae A hA i j f, fieldEntryCLM_ae B hB i j f, hAB i j] with x hsub ha hb hx
  change ‖((fieldEntryCLM A hA i j f) - (fieldEntryCLM B hB i j f)) x‖ ≤ δ * ‖f x‖
  rw [hsub, Pi.sub_apply, ha, hb, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem value_norm_le_one : ‖formGraphValue 0‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖u.1 none‖ ≤ 1 * ‖u.1‖
  simpa only [one_mul] using PiLp.norm_apply_le u.1 none

private theorem grad_norm_le_one (j : Fin 3) : ‖formGraphGrad 0 j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖u.1 (some j)‖ ≤ 1 * ‖u.1‖
  simpa only [one_mul] using PiLp.norm_apply_le u.1 (some j)

private def complexGradient (z : Fin 3 → ℂ) (j : Fin 3) : formGraph 0 →L[ℂ] CellL2 :=
  formGraphGrad 0 j + z j • formGraphValue 0

private theorem complexGradient_norm_le (z : Fin 3 → ℂ) (j : Fin 3) :
    ‖complexGradient z j‖ ≤ 1 + ‖z j‖ := by
  let G := formGraphGrad (0 : Phase) j
  let V := formGraphValue (0 : Phase)
  change ‖G + z j • V‖ ≤ _
  refine (ContinuousLinearMap.opNorm_add_le G (z j • V)).trans
    (add_le_add (grad_norm_le_one j) ?_)
  exact (ContinuousLinearMap.opNorm_smul_le (z j) V).trans
    (mul_le_of_le_one_right (norm_nonneg _) value_norm_le_one)

private theorem pencil_sub_eq (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (E : ℝ) (z : Fin 3 → ℂ) :
    complexFormPencil A hA E z - complexFormPencil B hB E z =
      ∑ i, ∑ j, (complexGradient (fun a => conj (z a)) i).adjoint.comp
        ((fieldEntryCLM A hA i j - fieldEntryCLM B hB i j).comp (complexGradient z j)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  simp only [sub_apply, inner_sub_right, inner_complexFormPencil, sum_apply, inner_sum, comp_apply,
    adjoint_inner_right, complexGradient, add_apply, smul_apply]
  simp only [Finset.sum_sub_distrib]
  abel

private theorem norm_sandwich_le {U F Y V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : F →L[ℂ] V) (T : Y →L[ℂ] F) (R : U →L[ℂ] Y) :
    ‖L.comp (T.comp R)‖ ≤ ‖L‖ * ‖R‖ * ‖T‖ := by
  calc
    _ ≤ ‖L‖ * ‖T.comp R‖ := L.opNorm_comp_le _
    _ ≤ ‖L‖ * (‖T‖ * ‖R‖) := mul_le_mul_of_nonneg_left (T.opNorm_comp_le R) (norm_nonneg _)
    _ = _ := by ring

private theorem fin3_norm_double_sum_le {V : Type*} [SeminormedAddCommGroup V]
    (T : Fin 3 → Fin 3 → V) {B : ℝ} (h : ∀ i j, ‖T i j‖ ≤ B) : ‖∑ i, ∑ j, T i j‖ ≤ 9*B := by
  calc
    _ ≤ (∑ i, ‖∑ j, T i j‖) := norm_sum_le _ _
    _ ≤ (∑ _i : Fin 3, ∑ _j : Fin 3, B) := Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by simp; ring

set_option maxHeartbeats 1600000 in
/-- The graph-pencil difference is bounded independently of the energy.
The coefficient 9 comes from the nine entries of the three-dimensional
tensor. The phase bound controls both conjugate and forward gradients. -/
theorem complexFormPencil_sub_norm_le_of_uniform_error (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (z : Fin 3 → ℂ)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hAB : EntrywiseUniformError A B δ)
    (hR : 0 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖complexFormPencil A hA E z - complexFormPencil B hB E z‖ ≤ 9 * (1 + R)^2 * δ := by
  rw [pencil_sub_eq]
  let T (i j : Fin 3) : formGraph 0 →L[ℂ] formGraph 0 := (complexGradient (fun a => conj (z a)) i).adjoint.comp
    ((fieldEntryCLM A hA i j - fieldEntryCLM B hB i j).comp (complexGradient z j))
  change ‖∑ i, ∑ j, T i j‖ ≤ _
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  have hn (i j : Fin 3) : ‖T i j‖ ≤ (1 + R)^2 * δ := by
    let G := complexGradient z j
    let H := complexGradient (fun a => conj (z a)) i
    let M := fieldEntryCLM A hA i j - fieldEntryCLM B hB i j
    let Hadj : CellL2 →L[ℂ] formGraph 0 := adjoint (𝕜 := ℂ) (E := formGraph 0) (F := CellL2) H
    have hHad : ‖Hadj‖ = ‖H‖ := LinearIsometryEquiv.norm_map _ _
    have hi : ‖conj (z i)‖ ≤ R := by simpa only [Complex.norm_conj] using hz i
    have hH : ‖Hadj‖ ≤ 1 + R := hHad.le.trans ((complexGradient_norm_le _ i).trans (add_le_add le_rfl hi))
    have hG : ‖G‖ ≤ 1 + R := (complexGradient_norm_le z j).trans (add_le_add le_rfl (hz j))
    have hM : ‖M‖ ≤ δ := fieldEntryCLM_sub_norm_le_of_uniform_error A B hA hB hδ hAB i j
    have hHG : ‖Hadj‖ * ‖G‖ ≤ (1 + R)^2 := by
      rw [pow_two]
      exact mul_le_mul hH hG (@ContinuousLinearMap.opNorm_nonneg ℂ ℂ (formGraph 0) CellL2
        _ _ _ _ ng _ (RingHom.id ℂ) G) (by positivity)
    have hM₀ : 0 ≤ ‖M‖ := ContinuousLinearMap.opNorm_nonneg M
    change ‖Hadj.comp (M.comp G)‖ ≤ _
    exact (@norm_sandwich_le (formGraph 0) CellL2 CellL2 (formGraph 0) _ ng _ _ _ _ _ ng Hadj M G).trans
      (mul_le_mul hHG hM hM₀ (sq_nonneg _))
  have htotal := @fin3_norm_double_sum_le (formGraph 0 →L[ℂ] formGraph 0)
    (@ContinuousLinearMap.toSeminormedAddCommGroup ℂ ℂ (formGraph 0) (formGraph 0)
      _ _ _ _ ng ng (RingHom.id ℂ) _) T _ hn
  exact htotal.trans_eq (by ring)

end PeriodicAcoustic

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

private theorem norm_sandwich_difference_le {U F Y V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : F →L[ℂ] V) (T P : Y →L[ℂ] F) (R : U →L[ℂ] Y) :
    ‖L.comp (T.comp R) - L.comp (P.comp R)‖ ≤ ‖L‖ * ‖R‖ * ‖T - P‖ := by
  rw [← comp_sub, ← sub_comp]
  exact norm_sandwich_le L (T - P) R

private theorem clm_norm_nonneg {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : U →L[ℂ] V) : 0 ≤ ‖T‖ := T.opNorm_nonneg

private theorem norm_le_bound_add_error {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T P : U →L[ℂ] V) {b ε : ℝ}
    (hP : ‖P‖ ≤ b) (hT : ‖T-P‖ ≤ ε) : ‖T‖ ≤ b + ε := by
  have ht := norm_add_le P (T-P)
  have heq : P + (T-P) = T := by abel
  rw [heq] at ht
  exact ht.trans (add_le_add hP hT)

private theorem continuousOperator_norm_le {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : U →L[ℂ] V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u, ‖T u‖ ≤ b * ‖u‖) : ‖T‖ ≤ b := T.opNorm_le_bound hb h

set_option maxHeartbeats 1600000 in
/-- The lower comparison constant of the chart supplies a bound on its
physical graph synthesis norm. -/
theorem weightedExteriorPhysicalMap_norm_le (W : ComparableFourierWeight) (S : Finset Index) :
    ‖weightedExteriorPhysicalMap W S‖ ≤ Real.sqrt W.lower⁻¹ := by
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  apply @continuousOperator_norm_le (exteriorGraph 0 S) (formGraph 0) _ ne _ ng
    (weightedExteriorPhysicalMap W S) _ (Real.sqrt_nonneg _)
  intro u
  let v := W.exteriorChart S u
  change ‖v‖ ≤ Real.sqrt W.lower⁻¹ * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr W.lower_pos.le)]
  let c (n : Index) := mFourierCoeff (formGraphValue 0 v.1) n
  have hmass := (hasSum_sq_mFourierCoeff (formGraphValue 0 v.1)).summable
  let t := formGraphEquiv 0 v.1
  have hkin := (gradient_parseval 0 t.val t.grad t.grad_coeff).summable
  change Summable (fun n => modeWeight 0 n * ‖c n‖ ^ 2) at hkin
  have hfull : Summable (fun n => referenceFourierWeight n * ‖c n‖ ^ 2) := by
    simpa only [referenceFourierWeight, add_mul, one_mul, c] using hmass.add hkin
  let F := {n : Index // n ∉ S}
  let f (n : F) := referenceFourierWeight n.1 * ‖c n.1‖ ^ 2
  let g (n : F) := W.weight n.1 * ‖c n.1‖ ^ 2
  have hf : Summable f := hfull.subtype _
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (W.weight_pos n.1).le (sq_nonneg _))
    (fun n => by
      dsimp only [g, f]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (W.le_upper n.1) (sq_nonneg _))
    (hf.mul_left W.upper)
  have hu : ‖u‖ ^ 2 = ∑' n, g n := W.exteriorChart_norm_sq S u
  have hv : ‖v‖ ^ 2 = ∑' n, f n := exteriorGraph_norm_sq_eq_fourier_weight S v
  apply le_of_eq_of_le hv
  refine (hf.tsum_le_tsum (fun n => ?_) (hg.mul_left W.lower⁻¹)).trans_eq
    ((tsum_mul_left : (∑' n, W.lower⁻¹ * g n) = W.lower⁻¹ * ∑' n, g n).trans
      (congrArg (fun x : ℝ => W.lower⁻¹ * x) hu.symm))
  dsimp only [f, g]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ W.lower_pos).mpr (W.lower_le n.1)) (sq_nonneg _)

variable (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
  (E E₀ : ℝ) (z : Fin 3 → ℂ) (S : Finset Index) (W : ComparableFourierWeight)
  (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)

set_option maxHeartbeats 1800000 in
theorem massWeightedRightResidual_sub_norm_le_pencil :
    ‖massWeightedRightResidualOfRaw A hA E z S W R -
      massWeightedRightResidualOfRaw B hB E₀ z S W R‖ ≤
        ‖weightedExteriorPhysicalMap W S‖ * ‖rawTrialDifference S R‖ *
          ‖complexFormPencil A hA E z - complexFormPencil B hB E₀ z‖ := by
  let J : exteriorGraph 0 S →L[ℂ] formGraph 0 := weightedExteriorPhysicalMap W S
  let T : EuclideanSpace ℂ S →L[ℂ] formGraph 0 := rawTrialDifference S R
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let Jstar : formGraph 0 →L[ℂ] exteriorGraph 0 S :=
    adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := formGraph 0) J
  have hf (C : Field) (hC : BoundedField C) (e : ℝ) : massWeightedRightResidualOfRaw C hC e z S W R =
      Jstar.comp ((complexFormPencil C hC e z).comp T) := by
    simp only [Jstar, J, T, massWeightedRightResidualOfRaw_eq, weightedExteriorPhysicalMap_adjoint, comp_assoc]
  rw [hf A hA E, hf B hB E₀]
  have hn : ‖Jstar‖ = ‖J‖ := LinearIsometryEquiv.norm_map _ _
  exact (@norm_sandwich_difference_le (EuclideanSpace ℂ S) (formGraph 0) (formGraph 0)
    (exteriorGraph 0 S) _ _ _ ng _ ng _ ne Jstar (complexFormPencil A hA E z)
    (complexFormPencil B hB E₀ z) T).trans_eq (congrArg
      (fun s : ℝ => s * ‖T‖ * ‖complexFormPencil A hA E z - complexFormPencil B hB E₀ z‖) hn)

set_option maxHeartbeats 1900000 in
theorem massWeightedLeftResidual_sub_norm_le_pencil :
    ‖massWeightedLeftResidualOfRaw A hA E z S W L -
      massWeightedLeftResidualOfRaw B hB E₀ z S W L‖ ≤
        ‖weightedExteriorPhysicalMap W S‖ * ‖rawTrialDifference S L‖ *
          ‖complexFormPencil A hA E z - complexFormPencil B hB E₀ z‖ := by
  let J : exteriorGraph 0 S →L[ℂ] formGraph 0 := weightedExteriorPhysicalMap W S
  let T : EuclideanSpace ℂ S →L[ℂ] formGraph 0 := rawTrialDifference S L
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let Jstar : formGraph 0 →L[ℂ] exteriorGraph 0 S :=
    adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := formGraph 0) J
  let adj := adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S)
  let Pstar := adjoint (𝕜 := ℂ) (E := formGraph 0) (F := formGraph 0)
  let M (C : Field) (hC : BoundedField C) (e : ℝ) := massWeightedLeftResidualOfRaw C hC e z S W L
  change ‖M A hA E - M B hB E₀‖ ≤ _
  have hn : ‖adj (M A hA E - M B hB E₀)‖ = ‖M A hA E - M B hB E₀‖ := LinearIsometryEquiv.norm_map _ _
  have hf (C : Field) (hC : BoundedField C) (e : ℝ) : adj (M C hC e) =
      Jstar.comp ((Pstar (complexFormPencil C hC e z)).comp T) := by
    simp only [M, adj, Jstar, Pstar, J, T, massWeightedLeftResidualOfRaw_adjoint_eq,
      weightedExteriorPhysicalMap_adjoint, comp_assoc]
  have hJ : ‖Jstar‖ = ‖J‖ := LinearIsometryEquiv.norm_map _ _
  have hP : ‖Pstar (complexFormPencil A hA E z - complexFormPencil B hB E₀ z)‖ =
      ‖complexFormPencil A hA E z - complexFormPencil B hB E₀ z‖ := LinearIsometryEquiv.norm_map _ _
  have hS := (congrArg (fun Q : formGraph 0 →L[ℂ] formGraph 0 => ‖Q‖)
    (Pstar.toLinearEquiv.map_sub (complexFormPencil A hA E z) (complexFormPencil B hB E₀ z)).symm).trans hP
  rw [← hn, map_sub adj, hf A hA E, hf B hB E₀]
  exact (@norm_sandwich_difference_le (EuclideanSpace ℂ S) (formGraph 0) (formGraph 0)
    (exteriorGraph 0 S) _ _ _ ng _ ng _ ne Jstar
    (Pstar (complexFormPencil A hA E z)) (Pstar (complexFormPencil B hB E₀ z)) T).trans_eq
    (congrArg₂ (fun s t : ℝ => s * ‖T‖ * t) hJ hS)

set_option maxHeartbeats 800000 in
theorem massWeightedTrialEffective_sub_norm_le_pencil :
    ‖massWeightedTrialEffectiveOfRaw A hA E z S W R L -
      massWeightedTrialEffectiveOfRaw B hB E₀ z S W R L‖ ≤
        ‖rawTrialDifference S L‖ * ‖rawTrialDifference S R‖ *
          ‖complexFormPencil A hA E z - complexFormPencil B hB E₀ z‖ := by
  simp only [massWeightedTrialEffectiveOfRaw_eq]
  exact (norm_sandwich_difference_le (rawTrialDifference S L).adjoint
    (complexFormPencil A hA E z) (complexFormPencil B hB E₀ z) (rawTrialDifference S R)).trans_eq (by
      rw [ContinuousLinearMap.adjoint.norm_map])

set_option maxHeartbeats 2500000 in
/-- Transfer fixed trial bounds from an approximating field `B` to `A`.
Only `A` must have the unit weighted exterior inverse. In particular `B`
does not need an exterior coercivity argument for this transfer. -/
theorem not_complexPresent_of_massWeightedResidual_pencil_error
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = weightedExteriorCompression W A hA E z S)
    (hInv : ‖D.symm.toContinuousLinearMap‖ ≤ 1)
    {ρ q r l eL eR m : ℝ}
    (hP : ‖complexFormPencil A hA E z - complexFormPencil B hB E₀ z‖ ≤ ρ)
    (hQ : ‖weightedExteriorPhysicalMap W S‖ ≤ q)
    (hR : ‖rawTrialDifference S R‖ ≤ r) (hL : ‖rawTrialDifference S L‖ ≤ l)
    (hℓ : ‖massWeightedLeftResidualOfRaw B hB E₀ z S W L‖ ≤ eL)
    (hᵣ : ‖massWeightedRightResidualOfRaw B hB E₀ z S W R‖ ≤ eR)
    (hm : ∀ v, m * ‖v‖ ≤ ‖massWeightedTrialEffectiveOfRaw B hB E₀ z S W R L v‖)
    (hgap : (eL + q*l*ρ)*(eR + q*r*ρ) < m-l*r*ρ) : ¬ ComplexPresent A hA E z := by
  let pL := massWeightedLeftResidualOfRaw A hA E z S W L
  let pR := massWeightedRightResidualOfRaw A hA E z S W R
  let pM := massWeightedTrialEffectiveOfRaw A hA E z S W R L
  let aL := massWeightedLeftResidualOfRaw B hB E₀ z S W L
  let aR := massWeightedRightResidualOfRaw B hB E₀ z S W R
  let aM := massWeightedTrialEffectiveOfRaw B hB E₀ z S W R L
  let ng := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hq₀ := (@clm_norm_nonneg (exteriorGraph 0 S) (formGraph 0) _ ne _ ng
    (weightedExteriorPhysicalMap W S)).trans hQ
  have hr₀ := @clm_norm_nonneg (EuclideanSpace ℂ S) (formGraph 0) _ _ _ ng (rawTrialDifference S R)
  have hl₀ := @clm_norm_nonneg (EuclideanSpace ℂ S) (formGraph 0) _ _ _ ng (rawTrialDifference S L)
  have hp₀ := @clm_norm_nonneg (formGraph 0) (formGraph 0) _ ng _ ng
    (complexFormPencil A hA E z - complexFormPencil B hB E₀ z)
  have hbL : ‖pL - aL‖ ≤ q*l*ρ := (massWeightedLeftResidual_sub_norm_le_pencil A B hA hB E E₀ z S W L).trans
    (mul_le_mul (mul_le_mul hQ hL hl₀ hq₀) hP hp₀ (mul_nonneg hq₀ (hl₀.trans hL)))
  have hbR : ‖pR - aR‖ ≤ q*r*ρ := (massWeightedRightResidual_sub_norm_le_pencil A B hA hB E E₀ z S W R).trans
    (mul_le_mul (mul_le_mul hQ hR hr₀ hq₀) hP hp₀ (mul_nonneg hq₀ (hr₀.trans hR)))
  have hbM : ‖pM - aM‖ ≤ l*r*ρ :=
    (massWeightedTrialEffective_sub_norm_le_pencil A B hA hB E E₀ z S W R L).trans
      (mul_le_mul (mul_le_mul hL hR hr₀ (hl₀.trans hL)) hP hp₀ (mul_nonneg (hl₀.trans hL) (hr₀.trans hR)))
  have aL_bound := @norm_le_bound_add_error (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ ne _ _ pL aL _ _ hℓ hbL
  have aR_bound := @norm_le_bound_add_error (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pR aR _ _ hᵣ hbR
  have hL₀ := @clm_norm_nonneg (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ ne _ _ pL
  have hR₀ := @clm_norm_nonneg (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pR
  have hlower : ∀ v, (m-l*r*ρ) * ‖v‖ ≤ ‖pM v‖ :=
    @lower_bound_of_operator_error (EuclideanSpace ℂ S) (EuclideanSpace ℂ S) _ _ _ _ aM pM m (l*r*ρ) hm hbM
  have hproduct : ‖pL‖ * ‖pR‖ < m-l*r*ρ :=
    (mul_le_mul aL_bound aR_bound hR₀ (hL₀.trans aL_bound)).trans_lt hgap
  have hpass : MassWeightedPasses A hA E z S W (weightedRightTrialOfRaw W S R)
      (weightedLeftTrialOfRaw W S L) (m-l*r*ρ) := ⟨hlower, hproduct⟩
  exact not_complexPresent_of_massWeightedResidual A hA E z S W D hD hInv _ _ hpass

set_option maxHeartbeats 800000 in
theorem massWeightedRightResidual_sub_norm_le :
    ‖massWeightedRightResidualOfRaw A hA E z S W R -
      massWeightedRightResidualOfRaw B hB E z S W R‖ ≤
        ‖weightedExteriorPhysicalMap W S‖ * ‖rawTrialDifference S R‖ *
          ‖complexFormPencil A hA E z - complexFormPencil B hB E z‖ :=
  massWeightedRightResidual_sub_norm_le_pencil A B hA hB E E z S W R

set_option maxHeartbeats 800000 in
theorem massWeightedLeftResidual_sub_norm_le :
    ‖massWeightedLeftResidualOfRaw A hA E z S W L -
      massWeightedLeftResidualOfRaw B hB E z S W L‖ ≤
        ‖weightedExteriorPhysicalMap W S‖ * ‖rawTrialDifference S L‖ *
          ‖complexFormPencil A hA E z - complexFormPencil B hB E z‖ :=
  massWeightedLeftResidual_sub_norm_le_pencil A B hA hB E E z S W L

set_option maxHeartbeats 800000 in
theorem massWeightedTrialEffective_sub_norm_le :
    ‖massWeightedTrialEffectiveOfRaw A hA E z S W R L -
      massWeightedTrialEffectiveOfRaw B hB E z S W R L‖ ≤
        ‖rawTrialDifference S L‖ * ‖rawTrialDifference S R‖ *
          ‖complexFormPencil A hA E z - complexFormPencil B hB E z‖ :=
  massWeightedTrialEffective_sub_norm_le_pencil A B hA hB E E z S W R L

set_option maxHeartbeats 800000 in
theorem not_complexPresent_of_approximate_massWeightedResidual
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = weightedExteriorCompression W A hA E z S)
    (hInv : ‖D.symm.toContinuousLinearMap‖ ≤ 1)
    {ρ q r l eL eR m : ℝ}
    (hP : ‖complexFormPencil A hA E z - complexFormPencil B hB E z‖ ≤ ρ)
    (hQ : ‖weightedExteriorPhysicalMap W S‖ ≤ q)
    (hR : ‖rawTrialDifference S R‖ ≤ r) (hL : ‖rawTrialDifference S L‖ ≤ l)
    (hℓ : ‖massWeightedLeftResidualOfRaw B hB E z S W L‖ ≤ eL)
    (hᵣ : ‖massWeightedRightResidualOfRaw B hB E z S W R‖ ≤ eR)
    (hm : ∀ v, m * ‖v‖ ≤ ‖massWeightedTrialEffectiveOfRaw B hB E z S W R L v‖)
    (hgap : (eL + q*l*ρ)*(eR + q*r*ρ) < m-l*r*ρ) : ¬ ComplexPresent A hA E z :=
  not_complexPresent_of_massWeightedResidual_pencil_error A B hA hB E E z S W R L D hD hInv hP hQ hR hL hℓ hᵣ hm hgap

end PeriodicAcoustic.ComplexResidual

namespace PeriodicAcoustic.RationalTrigTensor

open ComplexResidual

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2600000 in
/-- Transfer a rational point certificate to a distinct pencil at the same
phase. The margin pays for the full operator error, including a possible
energy displacement within the exterior cap. -/
theorem not_complexPresent_of_schurPointPasses_pencil_error
    (B : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper cap e : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (A : Field) (hA : BoundedField A) (hSym : ∀ x i j, A x i j = A x j i)
    (hEll : RealElliptic A (a : ℝ))
    (hUpper : ∀ x (v : Phase), ∑ i, ∑ j, A x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hW : ∀ n ∉ S, W.weight n = fourierEnergyUnit * (rationalSharpExteriorWeight a upper cap
      (fun j => (q j).re) (fun j => (q j).im) n : ℝ))
    (hPass : B.schurPointPasses q a upper cap e X c = true)
    (E : ℝ) (hCap : E ≤ fourierEnergyUnit * (cap : ℝ))
    {ρ d r l : ℝ}
    (hP : ‖complexFormPencil A hA E (rationalPhysicalComplexPhase q) -
      complexFormPencil B.toTrig.field B.toTrig.boundedField (fourierEnergyUnit * (e : ℝ))
        (rationalPhysicalComplexPhase q)‖ ≤ ρ)
    (hd : ‖weightedExteriorPhysicalMap W S‖ ≤ d)
    (hr : ‖rawTrialDifference S (X.rawRight hFS)‖ ≤ r)
    (hl : ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖ ≤ l)
    (hgap : (Real.sqrt fourierEnergyUnit*(c.left.bound : ℝ) + d*l*ρ) *
        (Real.sqrt fourierEnergyUnit*(c.right.bound : ℝ) + d*r*ρ) <
          fourierEnergyUnit*(c.effective.bound : ℝ) - l*r*ρ) :
    ¬ ComplexPresent A hA E (rationalPhysicalComplexPhase q) := by
  let k j := (q j).re
  let b j := (q j).im
  let kr := physicalPhase (fun j => (k j : ℝ))
  let bi := physicalPhase (fun j => (b j : ℝ))
  let Bim := (upper : ℝ) * ∑ j, (bi j)^2
  let w (n : Index) := rationalSharpExteriorWeight a upper cap k b n
  let E₀ := fourierEnergyUnit * (e : ℝ)
  let z := rationalPhysicalComplexPhase q
  simp only [schurPointPasses, Bool.and_eq_true, decide_eq_true_eq] at hPass
  obtain ⟨hFloor, _, hR, hL, hΓ⟩ := hPass
  obtain ⟨_, hw⟩ := rationalExteriorFloorPasses_sound a upper cap k b S c.cubeRadius c.phaseBound hFloor
  have hWphysical (n : Index) (hn : n ∉ S) : W.weight n =
      sharpExteriorFourierWeight (a : ℝ) kr Bim (fourierEnergyUnit * (cap : ℝ)) n :=
    (hW n hn).trans (rationalSharpExteriorWeight_eq_physical a upper cap k b n).symm
  have hw' (n : B.schurExteriorRows S F) : 0 < w n.1 := hw n.1 (Finset.mem_sdiff.mp n.2).2
  have hW' (n : B.schurExteriorRows S F) : W.weight n.1 = fourierEnergyUnit*(w n.1 : ℝ) :=
    hW n.1 (Finset.mem_sdiff.mp n.2).2
  obtain ⟨D, hD, hInv⟩ := weightedExteriorCompression_inverse_bound W A hA hSym hEll kr bi
    (imaginaryPhaseQuadratic_le_of_upper _ bi hUpper) hCap S hWphysical
  have hphase : phaseWithImaginaryPart kr bi = z := (rationalPhysicalComplexPhase_eq_split q).symm
  rw [hphase] at hD
  exact not_complexPresent_of_massWeightedResidual_pencil_error A B.toTrig.field hA B.toTrig.boundedField
    E E₀ z S W (X.rawRight hFS) (X.rawLeftAdjoint hFS) D hD hInv hP
    hd hr hl (B.physicalLeftResidual_opNorm_le q e X hFS W (fun n => w n.1) hw' hW' c.left hL)
    (B.physicalRightResidual_opNorm_le q e X hFS W (fun n => w n.1) hw' hW' c.right hR)
    (B.physicalTrialSchur_lower_of_gram q e X hFS W c.effective hΓ) hgap

set_option maxHeartbeats 2600000 in
/-- Transfer an exact rational point certificate to a nearby actual
coefficient. The strengthened inequality pays explicitly for its coefficient
error in all three trial blocks. The floor and imaginary-phase upper bound
apply to the actual field. -/
theorem not_complexPresent_of_approximate_schurPointPasses
    (B : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper cap e : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (A : Field) (hA : BoundedField A) (hSym : ∀ x i j, A x i j = A x j i)
    (hEll : RealElliptic A (a : ℝ))
    (hUpper : ∀ x (v : Phase), ∑ i, ∑ j, A x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hW : ∀ n ∉ S, W.weight n = fourierEnergyUnit * (rationalSharpExteriorWeight a upper cap
      (fun j => (q j).re) (fun j => (q j).im) n : ℝ))
    (hPass : B.schurPointPasses q a upper cap e X c = true)
    {δ M d r l : ℝ} (hδ : 0 ≤ δ) (hAB : EntrywiseUniformError A B.toTrig.field δ)
    (hM : 0 ≤ M) (hz : ∀ j, ‖rationalPhysicalComplexPhase q j‖ ≤ M)
    (hd : ‖weightedExteriorPhysicalMap W S‖ ≤ d)
    (hr : ‖rawTrialDifference S (X.rawRight hFS)‖ ≤ r)
    (hl : ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖ ≤ l)
    (hgap : let ρ := 9*(1+M)^2*δ
      (Real.sqrt fourierEnergyUnit*(c.left.bound : ℝ) + d*l*ρ) *
        (Real.sqrt fourierEnergyUnit*(c.right.bound : ℝ) + d*r*ρ) <
          fourierEnergyUnit*(c.effective.bound : ℝ) - l*r*ρ) :
    ¬ ComplexPresent A hA (fourierEnergyUnit * (e : ℝ)) (rationalPhysicalComplexPhase q) := by
  let E := fourierEnergyUnit * (e : ℝ)
  have hCap : E ≤ fourierEnergyUnit * (cap : ℝ) := by
    have h := hPass
    simp only [schurPointPasses, Bool.and_eq_true, decide_eq_true_eq] at h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.2.1.1) fourierEnergyUnit_pos.le
  exact B.not_complexPresent_of_schurPointPasses_pencil_error q a upper cap e X c hFS W A hA hSym
    hEll hUpper hW hPass E hCap
    (complexFormPencil_sub_norm_le_of_uniform_error A B.toTrig.field hA B.toTrig.boundedField E _ hδ hAB hM hz)
    hd hr hl hgap

end PeriodicAcoustic.RationalTrigTensor
