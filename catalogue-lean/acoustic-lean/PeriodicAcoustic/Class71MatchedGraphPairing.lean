import PeriodicAcoustic.Class71WeightedKernelBound
import PeriodicAcoustic.Class37StrongTransverse
import PeriodicAcoustic.Class66MatchedPhysicalSigned

/-! The optical weighted form represents the actual two-sided weak
pencil of the stationary matched tensor. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class31 Class37 Class43 Class47 Class66

attribute [local instance] circleHaarMeasureSpace

def opticalTransverseProfile (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (i j : Fin 2) : C(Cell,ℝ) :=
  ⟨fun x => G (transversePoint x) i j,
    (hG i j).comp (continuous_pi fun k => continuous_apply k.succ)⟩

theorem realProfileMul_smul_real (r : ℝ) (F : C(Cell,ℝ)) (u : CellL2) :
    realProfileMul (r • F) u = (r : ℂ) • realProfileMul F u := by
  apply Lp.ext
  filter_upwards [realProfileMul_ae (r • F) u,realProfileMul_ae F u,
    Lp.coeFn_smul (r : ℂ) (realProfileMul F u)] with x hL hF hR
  rw [hL,hR]
  change (((r * F x : ℝ) : ℂ) * u x) = (r : ℂ) * realProfileMul F u x
  rw [hF,Complex.ofReal_mul,mul_assoc]

private theorem axialProfileMultiplier_realProfile (b : C(Cell,ℝ)) (u : CellL2) :
    axialProfileMultiplier b b.continuous u = realProfileMul b u := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => b x)
    (continuous_boundedField (fun _ _ => b.continuous)) 0 0 u,
    realProfileMul_ae b u] with x hL hR
  exact hL.trans hR.symm

private theorem sum_horizontalLift_shiftedGradient (c β : TransversePhase)
    (l : Fin 2) (u : formGraph 0) :
    (∑ i, (horizontalLift c l i : ℂ) • shiftedFormGrad (linkedPhase β c 0) i u) =
      linkedHorizontalMomentum c β l u := by
  rw [Fin.sum_univ_succ,Finset.sum_eq_single l]
  · have h₀ : shiftedFormGrad (linkedPhase β c 0) 0 u = formGraphGrad 0 0 u := by
      simp only [shiftedFormGrad,linkedPhase_zero_coordinate,
        Complex.ofReal_zero,zero_smul,add_zero]
    have h₁ : shiftedFormGrad (linkedPhase β c 0) l.succ u =
        formGraphGrad 0 l.succ u + (β l : ℂ) • formGraphValue 0 u := by
      simp only [shiftedFormGrad,add_apply,smul_apply,linkedPhase,Fin.cases_succ,mul_zero,sub_zero]
    rw [h₀,h₁]
    simp only [horizontalLift,Fin.cases_zero,Fin.cases_succ,ite_true,Complex.ofReal_one,one_smul,
      linkedHorizontalMomentum]
    abel
  · intro j _ hj
    simp [horizontalLift,hj]
  · simp

private theorem opticalTransverse_entry_mul
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : TransversePhase) (d : ℝ)
    (hB : BoundedField (stationaryField 0 (scaleTransverseTensor G (d^2)) c))
    (i j : Fin 3) (u : CellL2) :
    fieldEntryCLM (stationaryField 0 (scaleTransverseTensor G (d^2)) c) hB i j u =
      ∑ l, ∑ m, ((d^2 * horizontalLift c l i * horizontalLift c m j : ℝ) : ℂ) •
        realProfileMul (opticalTransverseProfile G hG l m) u := by
  let F : Fin 2 → Fin 2 → C(Cell,ℝ) := opticalTransverseProfile G hG
  let a (l m : Fin 2) := d^2 * horizontalLift c l i * horizontalLift c m j
  let S : C(Cell,ℝ) := ∑ l, ∑ m, a l m • F l m
  have hS (x : Cell) : stationaryField 0 (scaleTransverseTensor G (d^2)) c x i j = S x := by
    simp only [stationaryField,Pi.zero_apply,ite_self,zero_add,scaleTransverseTensor,
      S,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    change horizontalLift c l i * (d^2 * G (transversePoint x) l m) * horizontalLift c m j =
      (d^2 * horizontalLift c l i * horizontalLift c m j) * G (transversePoint x) l m
    ring
  have hEq : fieldEntryCLM (stationaryField 0 (scaleTransverseTensor G (d^2)) c) hB i j u =
      realProfileMul S u := by
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae _ hB i j u,realProfileMul_ae S u] with x hL hR
    rw [hL,hR,hS]
  rw [hEq]
  simp only [S,realProfileMul_finset_sum,realProfileMul_smul_real,F,a]

private theorem sum_exchange_middle_four
    {A B D F M : Type*} [Fintype A] [Fintype B] [Fintype D] [Fintype F]
    [AddCommMonoid M] (f : A → B → D → F → M) :
    (∑ a, ∑ b, ∑ d, ∑ f', f a b d f') = ∑ d, ∑ f', ∑ a, ∑ b, f a b d f' := by
  calc
    _ = ∑ a, ∑ d, ∑ b, ∑ f', f a b d f' :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ d, ∑ a, ∑ b, ∑ f', f a b d f' := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ f', ∑ b, f a b d f' :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun d _ => Finset.sum_comm)

/-- The horizontal square is the linked weak form with the exact
transverse tensor (d^2 G). -/
theorem stationaryReference_opticalHorizontal_pairing
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c β : TransversePhase) (d : ℝ)
    (hB : BoundedField (stationaryField 0 (scaleTransverseTensor G (d^2)) c))
    (v u : formGraph 0) :
    inner ℂ v (formPencil (stationaryField 0 (scaleTransverseTensor G (d^2)) c) hB 0
      (linkedPhase β c 0) u) =
      (d : ℂ)^2 * weightedOpticalHorizontalForm (opticalTransverseProfile G hG) c β v u := by
  rw [inner_formPencil]
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,opticalTransverse_entry_mul G hG c d,
    inner_sum,inner_smul_right,Complex.ofReal_mul,Complex.ofReal_pow,weightedOpticalHorizontalForm]
  rw [sum_exchange_middle_four]
  simp_rw [← sum_horizontalLift_shiftedGradient c β, map_sum, map_smul, inner_sum,
    sum_inner, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The general matched weighted pencil, after the height-dependent
quadratic mass term has been removed. -/
def opticalMatchedGraphPencil (b ρ₀ W : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c β : TransversePhase) (d τ E : ℝ)
    (hB : BoundedField (stationaryField b (scaleTransverseTensor G (d^2)) c)) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  complexFormPencil (stationaryField b (scaleTransverseTensor G (d^2)) c) hB 0
    (complexLinkedPhase β c ((Real.pi : ℂ)+Complex.I*(τ : ℂ))) +
    ((τ^2 : ℝ) : ℂ) • axialProfileQuadratic b b.continuous +
    fixedGraphPotential (realProfileMul W - (E : ℂ) • realProfileMul ρ₀)

theorem opticalMatchedGraphPencil_pairing (b ρ₀ W : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (hGs : ∀ y i j, G y i j = G y j i)
    (c β : TransversePhase) (d τ E : ℝ)
    (hB : BoundedField (stationaryField b (scaleTransverseTensor G (d^2)) c))
    (v u : formGraph 0) :
    inner ℂ v (opticalMatchedGraphPencil b ρ₀ W G c β d τ E hB u) =
      weightedOpticalMatchedPairing b ρ₀ W (opticalTransverseProfile G hG) c β d τ E v u := by
  let s : ℂ := (Real.pi : ℂ)+Complex.I*(τ : ℂ)
  let D := scaleTransverseTensor G (d^2)
  have hDs : ∀ y i j, D y i j = D y j i := by
    intro y i j
    simp only [D,scaleTransverseTensor,hGs]
  have h0 : BoundedField (stationaryField 0 D c) :=
    transverseReferenceBounded D (scaleTransverseTensor_continuous G hG _) c
  have hz : complexLinkedPhase β c s = alignedShift (linkedPhase β c 0) (linkedDirection c) s := by
    funext i
    simp [complexLinkedPhase,alignedShift,smul_eq_mul]
  have hZ : axialShiftedMomentum s u =
      opticalAxialMomentum u + (Complex.I*(τ : ℂ)) • formGraphValue 0 u := by
    simp only [axialShiftedMomentum,opticalAxialMomentum,s,add_smul,add_assoc]
  have hZ' : axialShiftedMomentum (conj s) v =
      opticalAxialMomentum v + (-(Complex.I*(τ : ℂ))) • formGraphValue 0 v := by
    simp only [s,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,
      axialShiftedMomentum,opticalAxialMomentum,add_smul,add_assoc]
  have hQuadratic : inner ℂ v ((((τ^2 : ℝ) : ℂ) • axialProfileQuadratic b b.continuous) u) =
      (τ : ℂ)^2 * inner ℂ (formGraphValue 0 v) (realProfileMul b (formGraphValue 0 u)) := by
    change inner ℂ v (((τ^2 : ℝ) : ℂ) •
      (formGraphValue 0).adjoint (axialProfileMultiplier b b.continuous (formGraphValue 0 u))) = _
    calc
      _ = ((τ^2 : ℝ) : ℂ) * inner ℂ v
          ((formGraphValue 0).adjoint (axialProfileMultiplier b b.continuous (formGraphValue 0 u))) :=
        inner_smul_right v _ _
      _ = _ := by
        rw [ContinuousLinearMap.adjoint_inner_right,axialProfileMultiplier_realProfile,Complex.ofReal_pow]
  change inner ℂ v ((complexFormPencil (stationaryField b D c) hB 0
    (complexLinkedPhase β c s) + ((τ^2 : ℝ) : ℂ) • axialProfileQuadratic b b.continuous +
      fixedGraphPotential (realProfileMul W - (E : ℂ) • realProfileMul ρ₀)) u) = _
  rw [hz]
  simp only [add_apply,inner_add_right,hQuadratic,inner_fixedGraphPotential]
  rw [stationaryField_linkedPencil_axial_split b b.continuous D hDs β c hB h0 0 s v u,
    stationaryReference_opticalHorizontal_pairing G hG c β d h0 v u,hZ,hZ']
  simp only [axialProfileMultiplier_realProfile, map_add, map_smul,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
    Complex.conj_I, map_mul, map_neg, Complex.conj_ofReal, neg_mul, neg_neg,
    weightedOpticalMatchedPairing, sub_apply, smul_apply, inner_sub_right]
  ring_nf
  rw [Complex.I_sq]
  ring

end PeriodicAcoustic.Class71
