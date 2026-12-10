import PeriodicAcoustic.Class41EnergyWeakOptical
import PeriodicAcoustic.Class38LayeredFirstChannelShell

/-! A fixed first-transverse channel of the diagonal layered physical
fibre has only the last-coordinate kinetic term. The first-transverse
kinetic contribution is exactly the scalar potential q²B. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus Set
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

def rankOneLastField (a : Cell → ℝ) : Field :=
  fun x i j => if i = 2 ∧ j = 2 then a x else 0

private theorem fieldEntryCLM_eq_potential_of_fieldEq (A : Field) (hA : BoundedField A)
    (V : Cell → ℝ) (hV : BoundedPotential V) (i j : Fin 3) (h : ∀ x, A x i j = V x) :
    fieldEntryCLM A hA i j = potentialOperator V hV := by
  ext1 u
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j u,potentialOperator_ae V hV u] with x hx hy
  rw [hx,hy,h]

private theorem weakForm_diagonal_potentials (A : Field) (hA : BoundedField A)
    (d : Fin 3 → Cell → ℝ) (hd : ∀ i, BoundedPotential (d i))
    (hD : ∀ x i, A x i i = d i x) (hZero : ∀ x i j, i ≠ j → A x i j = 0)
    {k : Phase} (v u : FormVector k) :
    weakForm A v u = ∑ i, inner ℂ (v.grad i) (potentialOperator (d i) (hd i) (u.grad i)) := by
  rw [weakForm_eq_fieldEntryCLM A hA]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i (fun j _ hij => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
  · rw [fieldEntryCLM_eq_potential_of_fieldEq A hA (d i) (hd i) i i (fun x => hD x i)]
  · have hOp : fieldEntryCLM A hA i j = 0 := by
      ext1 w
      apply Lp.ext
      filter_upwards [fieldEntryCLM_ae A hA i j w,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx hz
      simp only [hx,hZero x i j hij.symm,Complex.ofReal_zero,zero_mul,zero_apply,hz,Pi.zero_apply]
    simp [hOp]

private theorem stationary_layered_diagonal_entries (B F : UnitAddCircle → ℝ)
    (d : ℝ) (x : Cell) (i : Fin 3) :
    stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0 x i i =
      ![d,B (x 2),F (x 2)] i := by
  let G := layeredTransverseMatrix B 0 F (transversePoint x)
  change paddedTransverseMatrix d G i i = _
  fin_cases i
  · exact paddedTransverseMatrix_zero_zero d G
  · change paddedTransverseMatrix d G (0 : Fin 2).succ (0 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  · change paddedTransverseMatrix d G (1 : Fin 2).succ (1 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl

private theorem firstChannel_grad_on_fixed_value {k : Phase} (m : ℤ) (u : FormVector k)
    (hu : firstChannelL2Projection m u.val = u.val) (i : Fin 3) :
    firstChannelL2Projection m (u.grad i) = u.grad i := by
  apply (firstChannelL2Projection_eq_self_iff _ _).mpr
  intro n hn
  rw [u.grad_coeff,(firstChannelL2Projection_eq_self_iff _ _).mp hu n hn,mul_zero]

private theorem firstChannel_grad_eq_momentum {k : Phase} (m : ℤ) (u : FormVector k)
    (hu : firstChannelL2Projection m u.val = u.val) :
    u.grad 1 = ((2*Real.pi*(m:ℝ)+k 1 : ℝ) : ℂ) • u.val := by
  simpa only [firstChannelFormProjection_grad,firstChannel_grad_on_fixed_value m u hu,
    firstChannelFormProjection_value,hu] using firstChannelFormProjection_first_grad m u

private theorem lastProfile_passiveInvariant_first (B : UnitAddCircle → ℝ) :
    PassiveInvariantScalar {1} (fun x : Cell => B (x 2)) := by
  intro p hp t
  have hp' : p = 1 := Finset.mem_singleton.mp hp
  subst p
  exact Eventually.of_forall fun x => by simp

/-- The exact weak-form reduction for a physical fixed-x-channel state
in the zero axial row. It holds against every form-domain test. -/
theorem layered_physicalChannel_weakForm_split (B F : UnitAddCircle → ℝ)
    (hB : Continuous B) (hF : Continuous F) (d : ℝ) {k : Phase} (m : ℤ)
    (v u : FormVector k) (hu0 : u.grad 0 = 0)
    (hu : firstChannelL2Projection m u.val = u.val) :
    let q := 2*Real.pi*(m:ℝ)+k 1
    let V := fun x : Cell => q^2*B (x 2)
    let hV := continuous_boundedPotential (continuous_const.mul (hB.comp (continuous_apply 2)))
    weakForm (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) v u =
      weakForm (rankOneLastField (fun x => F (x 2))) v u+
        inner ℂ v.val (potentialOperator V hV u.val) := by
  dsimp only
  let q := 2*Real.pi*(m:ℝ)+k 1
  let Bp := fun x : Cell => B (x 2)
  let hBp := continuous_boundedPotential (hB.comp (continuous_apply 2))
  let Fp := fun x : Cell => F (x 2)
  let hFp := continuous_boundedPotential (hF.comp (continuous_apply 2))
  let V : Cell → ℝ := fun x => q^2*Bp x
  let hVp : BoundedPotential V :=
    continuous_boundedPotential (continuous_const.mul (hB.comp (continuous_apply 2)))
  let U := potentialOperator Bp hBp
  let Vop := potentialOperator V hVp
  let A := stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0
  have hAcont (i j : Fin 3) : Continuous (fun x => A x i j) := by
    by_cases he : i = j
    · subst j
      simp_rw [A,stationary_layered_diagonal_entries]
      fin_cases i
      · exact continuous_const
      · exact hB.comp (continuous_apply 2)
      · exact hF.comp (continuous_apply 2)
    · simp_rw [A,stationary_layered_diagonal B F d _ _ _ he]
      exact continuous_const
  have hCcont (i j : Fin 3) : Continuous (fun x => rankOneLastField Fp x i j) := by
    by_cases hij : i = 2 ∧ j = 2
    · simp only [rankOneLastField,hij]
      exact hF.comp (continuous_apply 2)
    · simp only [rankOneLastField,hij,ite_false]
      exact continuous_const
  let L : Fin 3 → Cell → ℝ := ![fun _ => d, Bp, Fp]
  let M : Fin 3 → Cell → ℝ := ![0,0,Fp]
  have hL (i : Fin 3) : BoundedPotential (L i) := by
    fin_cases i
    · exact continuous_boundedPotential continuous_const
    · exact hBp
    · exact hFp
  have hM (i : Fin 3) : BoundedPotential (M i) := by
    fin_cases i
    · exact continuous_boundedPotential continuous_const
    · exact continuous_boundedPotential continuous_const
    · exact hFp
  have hMain := weakForm_diagonal_potentials A (continuous_boundedField hAcont) L hL
    (fun x i => by
      rw [show A x i i = _ from stationary_layered_diagonal_entries B F d x i]
      fin_cases i <;> rfl)
    (stationary_layered_diagonal B F d) v u
  have hRank := weakForm_diagonal_potentials (rankOneLastField Fp) (continuous_boundedField hCcont) M hM
    (fun x i => by fin_cases i <;> rfl)
    (fun x i j hij => by
      have h : ¬ (i = 2 ∧ j = 2) := fun p => hij (p.1.trans p.2.symm)
      simp only [rankOneLastField,h,ite_false]) v u
  have hVop (w : CellL2) : Vop w = ((q^2 : ℝ) : ℂ) • U w := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae V hVp w,potentialOperator_ae Bp hBp w,
      Lp.coeFn_smul ((q^2 : ℝ) : ℂ) (U w)] with x hx hy hz
    change Vop w x = (V x : ℂ)*w x at hx
    change U w x = (Bp x : ℂ)*w x at hy
    rw [hz,Pi.smul_apply,smul_eq_mul,hy,hx]
    simp only [V,Complex.ofReal_mul,mul_assoc]
  have hBu : firstChannelL2Projection m (U u.val) = U u.val := by
    rw [show U = potentialOperator Bp hBp from rfl,
      firstChannelL2Projection_potential_commute _ _ (lastProfile_passiveInvariant_first B),hu]
  have hCross :
      inner ℂ (v.grad 1) (U (u.grad 1)) = inner ℂ v.val (Vop u.val) := by
    rw [firstChannel_grad_eq_momentum m u hu,map_smul,inner_smul_right,hVop,inner_smul_right]
    have hv : firstChannelL2Projection m (v.grad 1) =
        (q : ℂ) • firstChannelL2Projection m v.val :=
      firstChannelFormProjection_first_grad m v
    have he : inner ℂ (v.grad 1) (U u.val) = (q : ℂ)*inner ℂ v.val (U u.val) := by
      rw [← hBu,← firstChannelL2Projection_inner,hv,inner_smul_left,Complex.conj_ofReal,
        firstChannelL2Projection_inner,hBu]
    rw [he,Complex.ofReal_pow]
    ring
  have hZeroOp (i : Fin 3) (hi : i ≠ 2) : potentialOperator (M i) (hM i) = 0 := by
    ext1 w
    apply Lp.ext
    filter_upwards [potentialOperator_ae (M i) (hM i) w,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx hz
    fin_cases i <;> simp_all [M]
  change weakForm A v u = weakForm (rankOneLastField Fp) v u+inner ℂ v.val (Vop u.val)
  simp only [hMain,hRank,Fin.sum_univ_three,hu0,hZeroOp 1 (by decide),map_zero,zero_apply,
    inner_zero_right,zero_add]
  change inner ℂ (v.grad 1) (U (u.grad 1)) + _ = _ + inner ℂ v.val (Vop u.val)
  rw [hCross]
  exact add_comm _ _

end PeriodicAcoustic.Class41
