import PeriodicAcoustic.Class71WeightedGraphIBP

/-! The exact weighted horizontal form has the divergence correction
of the stationary transport coefficients. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class71

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- Stationarity in the axial coordinate, in original torus variables. -/
def AxiallyStationary (f : Cell → ℝ) : Prop :=
  ∀ x t, f (x+coordinateShift 0 t) = f x

theorem realProfileDerivative_stationary (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (h : AxiallyStationary f) (j : Fin 3) :
    AxiallyStationary (realProfileDerivative f hf j) := by
  intro x t
  change deriv (fun s => f (x+coordinateShift 0 t+coordinateShift j s)) 0 =
    deriv (fun s => f (x+coordinateShift j s)) 0
  have he : (fun s => f (x+coordinateShift 0 t+coordinateShift j s)) =
      (fun s => f (x+coordinateShift j s)) := by
    funext s
    rw [add_right_comm,h]
  rw [he]

theorem realProfileMul_product (f g : C(Cell,ℝ)) (u : CellL2) :
    realProfileMul (f*g) u = realProfileMul f (realProfileMul g u) := by
  apply Lp.ext
  filter_upwards [realProfileMul_ae (f*g) u,realProfileMul_ae f (realProfileMul g u),
    realProfileMul_ae g u] with x ha hb hc
  rw [ha,hb,hc,ContinuousMap.mul_apply,Complex.ofReal_mul,mul_assoc]

theorem realProfileMul_finset_sum {ι : Type*} [Countable ι] (S : Finset ι) (f : ι → C(Cell,ℝ))
    (u : CellL2) :
    realProfileMul (∑ i ∈ S, f i) u = ∑ i ∈ S, realProfileMul (f i) u := by
  apply Lp.ext
  filter_upwards [realProfileMul_ae (∑ i ∈ S, f i) u,
    Lp.coeFn_finsetSum S (fun i => realProfileMul (f i) u),
    ae_all_iff.mpr (fun i => realProfileMul_ae (f i) u)] with x h₀ h₁ h₂
  rw [h₀,h₁]
  simp only [ContinuousMap.sum_apply,Finset.sum_apply,h₂,Complex.ofReal_sum,Finset.sum_mul]

/-- The stationary horizontal tensor form, represented on the literal
closed graph by its linked covariant momenta. -/
def weightedOpticalHorizontalForm (G : Fin 2 → Fin 2 → C(Cell,ℝ)) (c β : TransversePhase)
    (v u : formGraph 0) : ℂ :=
  ∑ i, ∑ j, inner ℂ (linkedHorizontalMomentum c β i v)
    (realProfileMul (G i j) (linkedHorizontalMomentum c β j u))

theorem weightedOpticalHorizontalForm_conj_swap
    (G : Fin 2 → Fin 2 → C(Cell,ℝ)) (hG : ∀ i j, G i j = G j i)
    (c β : TransversePhase) (v u : formGraph 0) :
    conj (weightedOpticalHorizontalForm G c β v u) = weightedOpticalHorizontalForm G c β u v := by
  simp only [weightedOpticalHorizontalForm,map_sum,inner_conj_symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hG j i]
  exact (realProfileMul_isSymmetric (G i j)) _ _

def horizontalWeightFlux (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (i : Fin 2) : C(Cell,ℝ) :=
  ∑ j, G i j*realProfileDerivative w hw j.succ

theorem horizontalWeightFlux_smooth (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hG : ∀ i j, ContDiff ℝ ∞ (G i j ∘ torusProjection))
    (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (i : Fin 2) :
    ContDiff ℝ ∞ (horizontalWeightFlux G w hw i ∘ torusProjection) := by
  change ContDiff ℝ ∞ (fun y : Phase => horizontalWeightFlux G w hw i (torusProjection y))
  simp only [horizontalWeightFlux,ContinuousMap.sum_apply,ContinuousMap.mul_apply]
  exact ContDiff.sum (fun j _ => (hG i j).mul (realProfileDerivative_smooth w hw j.succ))

theorem horizontalWeightFlux_stationary (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hG : ∀ i j, AxiallyStationary (G i j))
    (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (hws : AxiallyStationary w) (i : Fin 2) :
    AxiallyStationary (horizontalWeightFlux G w hw i) := by
  intro x t
  simp only [horizontalWeightFlux,ContinuousMap.sum_apply,ContinuousMap.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hG i j x t,realProfileDerivative_stationary w hw hws j.succ x t]

/-- The full (operatorname{div}_y(G
abla_y w)) term, on the actual
stationary physical profiles. -/
def horizontalWeightDivergence (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hG : ∀ i j, ContDiff ℝ ∞ (G i j ∘ torusProjection))
    (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) : C(Cell,ℝ) :=
  ∑ i, realProfileDerivative (horizontalWeightFlux G w hw i)
    (horizontalWeightFlux_smooth G hG w hw i) i.succ

theorem weightedOpticalHorizontalForm_real_ibp
    (G : Fin 2 → Fin 2 → C(Cell,ℝ)) (hG : ∀ i j, ContDiff ℝ ∞ (G i j ∘ torusProjection))
    (hGs : ∀ i j, AxiallyStationary (G i j))
    (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (hws : AxiallyStationary w)
    (c β : TransversePhase) (u : formGraph 0) :
    (weightedOpticalHorizontalForm G c β u (realProfileGraphMul w hw u)).re =
      (weightedOpticalHorizontalForm (fun i j => G i j*w) c β u u).re-
      (inner ℂ (formGraphValue 0 u)
        (realProfileMul (horizontalWeightDivergence G hG w hw) (formGraphValue 0 u))).re/2 := by
  let V := formGraphValue 0 u
  let Z := fun i => linkedHorizontalMomentum c β i u
  have hC : weightedOpticalHorizontalForm G c β u (realProfileGraphMul w hw u) =
      weightedOpticalHorizontalForm (fun i j => G i j*w) c β u u+
        ∑ i, inner ℂ (Z i) ((-Complex.I) • realProfileMul (horizontalWeightFlux G w hw i) V) := by
    simp only [weightedOpticalHorizontalForm,
      linkedHorizontalMomentum_stationary_leibniz c β _ w hw hws u,map_add,map_smul,
      inner_add_right,← realProfileMul_product,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [horizontalWeightFlux,realProfileMul_finset_sum,Finset.smul_sum,inner_sum,Z,V]
  rw [hC,Complex.add_re,Complex.re_sum]
  dsimp only [Z,V]
  simp_rw [linkedHorizontalMomentum_real_weighted_ibp c β _
    (horizontalWeightFlux G w hw _) (horizontalWeightFlux_smooth G hG w hw _)
    (horizontalWeightFlux_stationary G hGs w hw hws _) u]
  simp only [horizontalWeightDivergence,realProfileMul_finset_sum,inner_sum,Complex.re_sum,
    ← Finset.sum_div,Finset.sum_neg_distrib]
  ring

end PeriodicAcoustic.Class71

