import PeriodicAcoustic.PassiveMeanProjection
import PeriodicAcoustic.CutoffCommutator
import PeriodicAcoustic.MarkedAxisAlignment
import PeriodicAcoustic.ScalarLeibniz

/-! An invariant active subspace for finite Fourier tensors. The mixed entries
may contain passive frequencies when their passive divergence vanishes. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The active principal block is independent of passive coordinates, and
each active column of the mixed block is divergence-free in the passive coordinates. -/
structure TrigTensor.PassiveSolenoidalData (A : TrigTensor) (P : Finset (Fin 3)) : Prop where
  activeBlock : ∀ g, ¬ PassiveMeanMode P g →
    ∀ i j, i ∉ P → j ∉ P → A.coefficient g i j = 0
  mixedDivergence : ∀ g j, j ∉ P → ∑ i ∈ P, (g i : ℂ)*A.coefficient g i j = 0

theorem TrigTensor.blochEntry_zero_from_passiveMeanMode {A : TrigTensor} {P : Finset (Fin 3)}
    (hA : A.PassiveSolenoidalData P) {k : Phase} (hk : ∀ i ∈ P, k i = 0)
    {m n : Index} (hm : ¬ PassiveMeanMode P m) (hn : PassiveMeanMode P n) :
    A.blochEntry k m n = 0 := by
  have hdiff : ¬ PassiveMeanMode P (m-n) := by
    intro h
    apply hm
    intro i hi
    simpa only [Pi.sub_apply,hn i hi,sub_zero] using h i hi
  unfold TrigTensor.blochEntry
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ P
  · simp [momentum,hk j hj,hn j hj]
  · rw [← Finset.sum_mul]
    have hcol : (∑ i, (momentum k m i : ℂ)*A.coefficient (m-n) i j) = 0 := by
      have hpass (i : Fin 3) (hi : i ∈ P) :
          (momentum k m i : ℂ) = ((2*Real.pi : ℝ) : ℂ)*((m-n) i : ℂ) := by
        simp [momentum,hk i hi,hn i hi,Pi.sub_apply]
      calc
        _ = ∑ i ∈ P, (momentum k m i : ℂ)*A.coefficient (m-n) i j :=
          (Finset.sum_subset (Finset.subset_univ P) fun i _ hi => by
            rw [hA.activeBlock _ hdiff i j hi hj,mul_zero]).symm
        _ = ((2*Real.pi : ℝ) : ℂ)*∑ i ∈ P, ((m-n) i : ℂ)*A.coefficient (m-n) i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [hpass i hi,mul_assoc]
        _ = 0 := by rw [hA.mixedDivergence _ _ hj,mul_zero]
    rw [hcol,zero_mul]

theorem TrigTensor.blochEntry_zero_to_passiveMeanMode {A : TrigTensor} {P : Finset (Fin 3)}
    (hA : A.PassiveSolenoidalData P) {k : Phase} (hk : ∀ i ∈ P, k i = 0)
    {m n : Index} (hm : PassiveMeanMode P m) (hn : ¬ PassiveMeanMode P n) :
    A.blochEntry k m n = 0 := by
  rw [A.blochEntry_hermitian k m n,A.blochEntry_zero_from_passiveMeanMode hA hk hn hm,map_zero]

theorem TrigTensor.weakForm_mode_passiveMean {A : TrigTensor} {P : Finset (Fin 3)}
    (hA : A.PassiveSolenoidalData P) {k : Phase} (hk : ∀ i ∈ P, k i = 0)
    (u : formGraph 0) (n : Index) :
    weakForm A.field (modeVector k n) (fibreChart k (passiveMeanGraph P 0 u)) =
      if PassiveMeanMode P n then weakForm A.field (modeVector k n) (fibreChart k u) else 0 := by
  rw [weakForm_outgoing,weakForm_outgoing]
  simp only [chart_value,passiveMeanGraph_value,passiveMeanL2_coeff]
  by_cases hn : PassiveMeanMode P n
  · rw [ite_eq_left hn]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : PassiveMeanMode P m
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm,A.blochEntry_zero_from_passiveMeanMode hA hk hm hn,map_zero,zero_mul,zero_mul]
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : PassiveMeanMode P m
    · rw [ite_eq_left hm,A.blochEntry_zero_to_passiveMeanMode hA hk hm hn,map_zero,zero_mul]
    · rw [ite_eq_right hm,mul_zero]

/-- Reduction on the full form domain, from unconditional Fourier expansion
of the test vector and exact off-block cancellation in every row. -/
theorem TrigTensor.weakForm_passiveMean_reduce {A : TrigTensor} {P : Finset (Fin 3)}
    (hA : A.PassiveSolenoidalData P) {k : Phase} (hk : ∀ i ∈ P, k i = 0)
    (v u : formGraph 0) :
    weakForm A.field (fibreChart k (passiveMeanGraph P 0 v)) (fibreChart k u) =
      weakForm A.field (fibreChart k v) (fibreChart k (passiveMeanGraph P 0 u)) := by
  rw [← (weakForm_mode_hasSum A.boundedField (fibreChart k (passiveMeanGraph P 0 v))
    (fibreChart k u)).tsum_eq,
    ← (weakForm_mode_hasSum A.boundedField (fibreChart k v)
    (fibreChart k (passiveMeanGraph P 0 u))).tsum_eq]
  apply tsum_congr
  intro n
  rw [A.weakForm_mode_passiveMean hA hk,chart_value,chart_value,passiveMeanGraph_value,
    passiveMeanL2_coeff]
  by_cases hn : PassiveMeanMode P n <;> simp [hn]

theorem TrigTensor.formPencil_passiveMean_reduce {A : TrigTensor} {P : Finset (Fin 3)}
    (hA : A.PassiveSolenoidalData P) {k : Phase} (hk : ∀ i ∈ P, k i = 0)
    (E : ℝ) (u : formGraph 0) :
    formPencil A.field A.boundedField E k (passiveMeanGraph P 0 u) =
      passiveMeanGraph P 0 (formPencil A.field A.boundedField E k u) := by
  apply ext_inner_left ℂ
  intro v
  rw [← passiveMeanGraph_inner,inner_formPencil_physical,inner_formPencil_physical]
  simp only [← chart_apply,passiveMeanGraph_value,passiveMeanL2_inner,
    A.weakForm_passiveMean_reduce hA hk]

/-- Zero-order terms and mass operators commuting with the value projection
preserve the exact decomposition of the generalized Bloch pencil. -/
theorem TrigTensor.weightedPencil_passiveMean_reduce {A : TrigTensor} {P : Finset (Fin 3)}
    (hA : A.PassiveSolenoidalData P) {k : Phase} (hk : ∀ i ∈ P, k i = 0)
    (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 P (W f) = W (passiveMeanL2 P f))
    (hM : ∀ f, passiveMeanL2 P (M f) = M (passiveMeanL2 P f)) (u : formGraph 0) :
    complexPencilWithPotential A.field A.boundedField 0 (W-(E : ℂ) • M)
        (fun j => (k j : ℂ)) (passiveMeanGraph P 0 u) =
      passiveMeanGraph P 0 (complexPencilWithPotential A.field A.boundedField 0
        (W-(E : ℂ) • M) (fun j => (k j : ℂ)) u) := by
  have hcomm (f : CellL2) : passiveMeanL2 P ((W-(E : ℂ) • M) f) =
      (W-(E : ℂ) • M) (passiveMeanL2 P f) := by
    simp only [sub_apply,smul_apply,map_sub,map_smul,hW,hM]
  apply ext_inner_left ℂ
  intro v
  rw [← passiveMeanGraph_inner,inner_complexPencilWithPotential,inner_complexPencilWithPotential,
    ← formPencil_eq_complexFormPencil,A.formPencil_passiveMean_reduce hA hk,
    ← passiveMeanGraph_inner,passiveMeanGraph_value,passiveMeanGraph_value,passiveMeanL2_inner,hcomm]

/-- Finite scalar Fourier multipliers with active frequencies preserve both
subspaces. This applies separately to a potential and a mass density. -/
theorem passiveMeanL2_fourierScalarL2Mul_commute (P : Finset (Fin 3)) (S : Finset Index)
    (b : Index → ℂ) (hS : ∀ r ∈ S, PassiveMeanMode P r) (f : CellL2) :
    passiveMeanL2 P (fourierScalarL2Mul S b f) = fourierScalarL2Mul S b (passiveMeanL2 P f) := by
  have hchar (r : Index) (hr : PassiveMeanMode P r) :
      passiveMeanL2 P (characterL2Mul r f) = characterL2Mul r (passiveMeanL2 P f) := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    have hnr : PassiveMeanMode P (n-r) ↔ PassiveMeanMode P n := by
      simp only [PassiveMeanMode] at hr ⊢
      simp only [Pi.sub_apply]
      constructor <;> intro h i hi <;> simpa only [hr i hi,sub_zero] using h i hi
    simp only [mFourierBasis_repr,passiveMeanL2_coeff,characterL2Mul_coeff,hnr]
  simp only [fourierScalarL2Mul,sum_apply,smul_apply,map_sum,map_smul]
  exact Finset.sum_congr rfl fun r hr => by rw [hchar r (hS r hr)]

/-- The weighted pencil on the active subspace, with its exact restricted
weak tests. Both trial and test functions have zero passive Fourier labels. -/
def PresentOnPassiveMean (A : Field) (W M : CellL2 →L[ℂ] CellL2) (P : Finset (Fin 3))
    (k : Phase) (E : ℝ) : Prop :=
  ∃ u : formGraph 0, u ≠ 0 ∧ passiveMeanGraph P 0 u = u ∧
    ∀ v : formGraph 0, passiveMeanGraph P 0 v = v →
      weakForm A (fibreChart k v) (fibreChart k u) +
        inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) =
      (E : ℂ) * inner ℂ (formGraphValue 0 v) (M (formGraphValue 0 u))

theorem inner_weightedPencil_realPhase (A : Field) (hA : BoundedField A)
    (W M : CellL2 →L[ℂ] CellL2) (k : Phase) (E : ℝ) (v u : formGraph 0) :
    inner ℂ v (complexPencilWithPotential A hA 0 (W-(E : ℂ) • M) (fun j => (k j : ℂ)) u) =
      weakForm A (fibreChart k v) (fibreChart k u) +
        inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) -
      (E : ℂ) * inner ℂ (formGraphValue 0 v) (M (formGraphValue 0 u)) := by
  rw [inner_complexPencilWithPotential, ← formPencil_eq_complexFormPencil,
    inner_formPencil_physical,← chart_apply,← chart_apply]
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,sub_apply,smul_apply,inner_sub_right,
    inner_smul_right]
  ring

/-- Strict positivity on the zero-passive-mean subspace reduces the full
weighted eigenvalue question to its active restriction. -/
theorem TrigTensor.presentWithPotentialAndMass_iff_presentOnPassiveMean
    {A : TrigTensor} {P : Finset (Fin 3)} (hA : A.PassiveSolenoidalData P)
    {k : Phase} (hk : ∀ i ∈ P, k i = 0) (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 P (W f) = W (passiveMeanL2 P f))
    (hM : ∀ f, passiveMeanL2 P (M f) = M (passiveMeanL2 P f))
    (hgap : ∀ u : formGraph 0, passiveMeanGraph P 0 u = 0 → u ≠ 0 →
      0 < (weakForm A.field (fibreChart k u) (fibreChart k u) +
        inner ℂ (formGraphValue 0 u) (W (formGraphValue 0 u)) -
      (E : ℂ) * inner ℂ (formGraphValue 0 u) (M (formGraphValue 0 u))).re) :
    PresentWithPotentialAndMass A.field W M k E ↔ PresentOnPassiveMean A.field W M P k E := by
  let Q := passiveMeanGraph P 0
  let L := complexPencilWithPotential A.field A.boundedField 0 (W-(E : ℂ) • M)
    (fun j => (k j : ℂ))
  have hcomm (u : formGraph 0) : L (Q u) = Q (L u) :=
    A.weightedPencil_passiveMean_reduce hA hk W M E hW hM u
  have hpair (v u : formGraph 0) := inner_weightedPencil_realPhase A.field A.boundedField W M k E v u
  rw [presentWithPotentialAndMass_iff,presentWithPotential_iff_real_pencil _ A.boundedField]
  change (∃ u, u ≠ 0 ∧ L u = 0) ↔ PresentOnPassiveMean A.field W M P k E
  constructor
  · rintro ⟨u,hu,hLu⟩
    have hfixed : Q u = u := by
      by_contra h
      have hzero : Q (u-Q u) = 0 := by
        rw [map_sub,show Q (Q u) = Q u from passiveMeanGraph_idempotent P 0 u,sub_self]
      have hne : u-Q u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hLzero : L (u-Q u) = 0 := by rw [map_sub,hcomm,hLu,map_zero,sub_self]
      have hpos := hgap (u-Q u) hzero hne
      rw [← hpair] at hpos
      change 0 < (inner ℂ (u-Q u) (L (u-Q u))).re at hpos
      rw [hLzero,inner_zero_right,Complex.zero_re] at hpos
      exact (lt_irrefl 0) hpos
    refine ⟨u,hu,hfixed,fun v _ => sub_eq_zero.mp ?_⟩
    rw [← hpair]
    change inner ℂ v (L u) = 0
    rw [hLu,inner_zero_right]
  · rintro ⟨u,hu,hfixed,htest⟩
    have hfixed' : Q u = u := hfixed
    have hLfixed : Q (L u) = L u := by rw [← hcomm,hfixed']
    have htest' := sub_eq_zero.mpr (htest (L u) hLfixed)
    rw [← hpair] at htest'
    exact ⟨u,hu,inner_self_eq_zero.mp htest'⟩

/-- A passive derivative of an active vector vanishes at zero passive phase.
Thus the active restriction uses exactly the active principal block. -/
theorem fibreChart_grad_eq_zero_on_passiveMean {P : Finset (Fin 3)} {k : Phase}
    (hk : ∀ i ∈ P, k i = 0) {u : formGraph 0} (hu : passiveMeanGraph P 0 u = u)
    {j : Fin 3} (hj : j ∈ P) : (fibreChart k u).grad j = 0 := by
  have hv : passiveMeanL2 P (formGraphValue 0 u) = formGraphValue 0 u := by
    rw [← passiveMeanGraph_value,hu]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,(fibreChart k u).grad_coeff,chart_value,map_zero,lp.coeFn_zero,Pi.zero_apply]
  by_cases hn : PassiveMeanMode P n
  · simp [momentum,hk j hj,hn j hj]
  · rw [(passiveMeanL2_eq_self_iff P _).mp hv n hn,mul_zero]

/-- Erasing every row and column involving a passive coordinate leaves the
restricted weak form unchanged. -/
theorem weakForm_passiveMean_eq_activeBlock (A : Field) {P : Finset (Fin 3)} {k : Phase}
    (hk : ∀ i ∈ P, k i = 0) {v u : formGraph 0}
    (hv : passiveMeanGraph P 0 v = v) (hu : passiveMeanGraph P 0 u = u) :
    weakForm A (fibreChart k v) (fibreChart k u) =
      weakForm (fun x i j => if i ∈ P ∨ j ∈ P then 0 else A x i j) (fibreChart k v) (fibreChart k u) := by
  unfold weakForm
  have hgrad (w : formGraph 0) (hw : passiveMeanGraph P 0 w = w) (j : Fin 3) :
      ∀ᵐ x ∂(volume : Measure Cell), j ∈ P → (fibreChart k w).grad j x = 0 := by
    by_cases hj : j ∈ P
    · rw [fibreChart_grad_eq_zero_on_passiveMean hk hw hj]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))]
        with x hx _ using hx
    · exact Filter.Eventually.of_forall fun _ h => (hj h).elim
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (hgrad v hv),ae_all_iff.mpr (hgrad u hu)] with x hxv hxu
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ∈ P ∨ j ∈ P
  · simp only [ite_eq_left h,Complex.ofReal_zero,zero_mul]
    rcases h with hi | hj
    · simp only [hxv i hi,inner_zero_left,mul_zero]
    · simp only [hxu j hj,inner_zero_right,mul_zero]
  · simp only [ite_eq_right h]

end PeriodicAcoustic
