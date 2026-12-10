import PeriodicAcoustic.Class201NegativeReference

/-! The literal passive cosine acts on both graph and mass. A common
negative shift gives an exact inverse by the bounded Neumann argument. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def passiveMode : Index := ![0,0,1]

/-- Literal cosine multiplication, as a bounded map on the full graph. -/
def class201PassiveGraphOperator (c : ℝ) (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  ((c/2 : ℝ) : ℂ) • (1 : formGraph k →L[ℂ] formGraph k) +
    ((c/4 : ℝ) : ℂ) • characterGraphMul k passiveMode +
    ((c/4 : ℝ) : ℂ) • characterGraphMul k (-passiveMode)

/-- Literal passive potential on mass. -/
def class201LiteralPassivePotentialOperator (c : ℝ) : CellL2 →L[ℂ] CellL2 :=
  potentialOperator (class201PassivePotential c)
    (continuous_boundedPotential (class201PassivePotential_continuous c))

theorem class201PassiveGraphOperator_value (c : ℝ) (k : Phase) (v : formGraph k) :
    formGraphValue k (class201PassiveGraphOperator c k v) =
      class201LiteralPassivePotentialOperator c (formGraphValue k v) := by
  let w := formGraphValue k v
  let p := ((c/2 : ℝ) : ℂ) • w
  let q := ((c/4 : ℝ) : ℂ) • characterL2Mul passiveMode w
  let r := ((c/4 : ℝ) : ℂ) • characterL2Mul (-passiveMode) w
  have hw : formGraphValue k (class201PassiveGraphOperator c k v) = p+q+r := by
    simp only [class201PassiveGraphOperator,add_apply,smul_apply,one_apply_eq_self,map_add,map_smul,
      characterGraphMul_value,p,q,r,w]
  rw [hw]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (p+q) r,Lp.coeFn_add p q,Lp.coeFn_smul ((c/2 : ℝ) : ℂ) w,
    Lp.coeFn_smul ((c/4 : ℝ) : ℂ) (characterL2Mul passiveMode w),
    Lp.coeFn_smul ((c/4 : ℝ) : ℂ) (characterL2Mul (-passiveMode) w),characterL2Mul_ae passiveMode w,
    characterL2Mul_ae (-passiveMode) w,
    potentialOperator_ae (class201PassivePotential c)
      (continuous_boundedPotential (class201PassivePotential_continuous c)) w]
    with x hx hsum hp hq hr ha hb hc
  rw [hx, Pi.add_apply, hsum, Pi.add_apply]
  change (((c/2 : ℝ) : ℂ) • w) x +
      (((c/4 : ℝ) : ℂ) • characterL2Mul passiveMode w) x +
      (((c/4 : ℝ) : ℂ) • characterL2Mul (-passiveMode) w) x =
    potentialOperator (class201PassivePotential c)
      (continuous_boundedPotential (class201PassivePotential_continuous c)) w x
  rw [hp,hq,hr,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    ha,hb,hc,class201PassivePotential,mFourier_neg]
  change ((c/2 : ℝ) : ℂ)*w x + ((c/4 : ℝ) : ℂ)*(mFourier passiveMode x*w x) +
      ((c/4 : ℝ) : ℂ)*(conj (mFourier passiveMode x)*w x) =
    (↑((c/2)*(1+(mFourier passiveMode x).re)) : ℂ)*w x
  have h := Complex.add_conj (mFourier passiveMode x)
  push_cast at h ⊢
  linear_combination (((c : ℂ)/4)*w x) * h

/-- Perturb a negative reference resolvent by any bounded value
operator that admits a compatible graph action. -/
def IncrementGraphResolvent.affinePotentialNeumann {A : Field} {k : Phase} {β : ℝ}
    (R : IncrementGraphResolvent A k β) (V : CellL2 →L[ℂ] CellL2)
    (G : formGraph k →L[ℂ] formGraph k)
    (hG : ∀ u, formGraphValue k (G u) = V (formGraphValue k u))
    (hp : ‖R.physical*V‖ < 1) (hg : ‖R.graph*G‖ < 1) :
    IncrementGraphResolventWithPotential A V k β := by
  let Lp := 1 + R.physical*V
  let Lg := 1 + R.graph*G
  have hLp : IsUnit Lp := by
    simpa only [Lp,sub_neg_eq_add] using
      isUnit_one_sub_of_norm_lt_one (x := -(R.physical*V)) (by rwa [norm_neg])
  have hLg : IsUnit Lg := by
    simpa only [Lg,sub_neg_eq_add] using
      isUnit_one_sub_of_norm_lt_one (x := -(R.graph*G)) (by simpa only [norm_neg (R.graph*G)] using hg)
  let P := Ring.inverse Lp * R.physical
  let T := Ring.inverse Lg * R.graph
  have hTeq (u : formGraph k) : T u + R.graph (G (T u)) = R.graph u := by
    have he : Lg*T = R.graph := by
      change Lg*(Ring.inverse Lg*R.graph) = R.graph
      rw [← mul_assoc, Ring.mul_inverse_cancel _ hLg, one_mul]
    exact congrArg (fun X : formGraph k →L[ℂ] formGraph k => X u) he
  have hval (u : formGraph k) : formGraphValue k (T u) = P (formGraphValue k u) := by
    have he := congrArg (formGraphValue k) (hTeq u)
    rw [map_add, R.value_graph, R.value_graph, hG] at he
    change Lp (formGraphValue k (T u)) = R.physical (formGraphValue k u) at he
    have hi := congrArg (fun f : CellL2 => Ring.inverse Lp f) he
    change (Ring.inverse Lp * Lp) (formGraphValue k (T u)) = P (formGraphValue k u) at hi
    rwa [Ring.inverse_mul_cancel _ hLp, one_apply_eq_self] at hi
  refine ⟨P,T,hval,fun v u => ?_⟩
  have he : R.graph (u - G (T u)) = T u := by
    rw [map_sub, ← hTeq u]
    abel
  have hw := R.weak_equation v (u-G (T u))
  rw [he,map_sub,hG,inner_sub_right] at hw
  linear_combination hw

/-- The actual passive example has a bounded negative resolvent on the
full graph and mass spaces for every sufficiently large positive shift. -/
def class201NegativeGraphResolvent (c a b : ℝ) {β : ℝ} (hβ : 0 < β)
    (hp : ‖class201LiteralPassivePotentialOperator c‖ < β)
    (hg : ‖class201PassiveGraphOperator c (class201ActivePhase a b)‖ < β) :
    IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β := by
  let R : IncrementGraphResolvent class201ActiveTensor.field (class201ActivePhase a b) β :=
    ⟨class201FreeNegativeMass a b hβ,class201FreeNegativeGraph a b hβ,
      class201FreeNegativeGraph_value a b hβ,class201FreeNegativeGraph_weak a b hβ⟩
  refine R.affinePotentialNeumann _ _ (class201PassiveGraphOperator_value c _) ?_ ?_
  · calc
      _ ≤ ‖R.physical‖ * ‖class201LiteralPassivePotentialOperator c‖ := norm_mul_le _ _
      _ ≤ β⁻¹ * ‖class201LiteralPassivePotentialOperator c‖ :=
        mul_le_mul_of_nonneg_right (class201FreeNegativeMass_norm a b hβ) (norm_nonneg _)
      _ < 1 := (inv_mul_lt_iff₀ hβ).mpr (by simpa only [mul_one] using hp)
  · calc
      _ ≤ ‖R.graph‖ * ‖class201PassiveGraphOperator c (class201ActivePhase a b)‖ :=
        R.graph.opNorm_comp_le (class201PassiveGraphOperator c (class201ActivePhase a b))
      _ ≤ β⁻¹ * ‖class201PassiveGraphOperator c (class201ActivePhase a b)‖ :=
        mul_le_mul_of_nonneg_right (class201FreeNegativeGraph_norm a b hβ)
          (norm_nonneg (class201PassiveGraphOperator c (class201ActivePhase a b)))
      _ < 1 := (inv_mul_lt_iff₀ hβ).mpr (by simpa only [mul_one] using hg)

/-- A finite panel has one common valid negative shift. -/
theorem class201_exists_commonNegativeGraphResolvent {ι : Type*} [Fintype ι]
    (c : ℝ) (a b : ι → ℝ) :
    ∃ β > 0, Nonempty (∀ j, IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase (a j) (b j)) β) := by
  classical
  let C := ∑ j, ‖class201PassiveGraphOperator c (class201ActivePhase (a j) (b j))‖
  let β := 1 + ‖class201LiteralPassivePotentialOperator c‖ + C
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    norm_nonneg (class201PassiveGraphOperator c (class201ActivePhase (a j) (b j)))
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hp : ‖class201LiteralPassivePotentialOperator c‖ < β := by dsimp only [β]; linarith only [hC]
  have hg (j : ι) : ‖class201PassiveGraphOperator c (class201ActivePhase (a j) (b j))‖ < β := by
    have hCg : ‖class201PassiveGraphOperator c (class201ActivePhase (a j) (b j))‖ ≤ C :=
      Finset.single_le_sum (fun l _ => norm_nonneg (class201PassiveGraphOperator c (class201ActivePhase (a l) (b l))))
        (Finset.mem_univ j)
    dsimp only [β]
    linarith only [hCg,norm_nonneg (class201LiteralPassivePotentialOperator c)]
  exact ⟨β,hβ,⟨fun j => class201NegativeGraphResolvent c (a j) (b j) hβ hp (hg j)⟩⟩

end PeriodicAcoustic
