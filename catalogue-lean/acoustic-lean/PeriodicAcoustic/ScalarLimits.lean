import PeriodicAcoustic.ScalarInverse
import Mathlib.Algebra.Module.ZLattice.Summable

/-! Construction of graph multipliers by strong limits of scalar multipliers
and their first derivatives. The approximating family may be any nontrivial net. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Topology BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def candidate (k : Phase) (F : CellL2 →L[ℂ] CellL2) (D : Fin 3 → CellL2 →L[ℂ] CellL2) :
    formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      t.elim (F.comp (formGraphValue k)) (fun j =>
        F.comp (formGraphGrad k j) + (D j).comp (formGraphValue k))))

private theorem ambient_convergence {ι : Type*} {l : Filter ι} (k : Phase)
    (F : CellL2 →L[ℂ] CellL2) (D : Fin 3 → CellL2 →L[ℂ] CellL2)
    (Fₙ : ι → CellL2 →L[ℂ] CellL2) (Dₙ : ι → Fin 3 → CellL2 →L[ℂ] CellL2)
    (Tₙ : ι → formGraph k →L[ℂ] formGraph k) (hₙ : ∀ n, GraphMultiplier k (Fₙ n) (Dₙ n) (Tₙ n))
    (hF : ∀ v, Tendsto (fun i => Fₙ i v) l (𝓝 (F v)))
    (hD : ∀ j v, Tendsto (fun i => Dₙ i j v) l (𝓝 (D j v))) (u : formGraph k) :
    Tendsto (fun i => (Tₙ i u : FormAmbient)) l (𝓝 (candidate k F D u)) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)
  have hcoord : Tendsto (fun i => e (Tₙ i u : FormAmbient)) l (𝓝 (e (candidate k F D u))) := by
    apply tendsto_pi_nhds.mpr
    intro t
    cases t with
    | none =>
      change Tendsto (fun i => formGraphValue k (Tₙ i u)) l (𝓝 (F (formGraphValue k u)))
      simp_rw [fun i => (hₙ i).value u]
      exact hF _
    | some j =>
      change Tendsto (fun i => formGraphGrad k j (Tₙ i u)) l
        (𝓝 (F (formGraphGrad k j u) + D j (formGraphValue k u)))
      simp_rw [fun i => (hₙ i).grad u j]
      exact (hF _).add (hD j _)
  simpa only [Function.comp_def, e.symm_apply_apply] using
    (e.symm.continuous.tendsto _).comp hcoord

/-- Strong limits of the multiplier and its derivative multipliers have a
bounded graph lift. On each graph vector the same approximants converge in
the graph norm. No uniform bound on the graph inverses is assumed. -/
theorem exists_graphMultiplier_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (k : Phase)
    (F : CellL2 →L[ℂ] CellL2) (D : Fin 3 → CellL2 →L[ℂ] CellL2)
    (Fₙ : ι → CellL2 →L[ℂ] CellL2) (Dₙ : ι → Fin 3 → CellL2 →L[ℂ] CellL2)
    (Tₙ : ι → formGraph k →L[ℂ] formGraph k) (hₙ : ∀ n, GraphMultiplier k (Fₙ n) (Dₙ n) (Tₙ n))
    (hF : ∀ v, Tendsto (fun i => Fₙ i v) l (𝓝 (F v)))
    (hD : ∀ j v, Tendsto (fun i => Dₙ i j v) l (𝓝 (D j v))) :
    ∃ T : formGraph k →L[ℂ] formGraph k, GraphMultiplier k F D T ∧
      ∀ u, Tendsto (fun i => Tₙ i u) l (𝓝 (T u)) := by
  have ht := ambient_convergence k F D Fₙ Dₙ Tₙ hₙ hF hD
  have hmem (u : formGraph k) : candidate k F D u ∈ formGraph k :=
    (isClosed_formGraph k).mem_of_tendsto (ht u) (.of_forall fun i => (Tₙ i u).property)
  refine ⟨(candidate k F D).codRestrict (formGraph k) hmem, ⟨fun u => rfl, fun u j => rfl⟩,
    fun u => tendsto_subtype_rng.mpr (ht u)⟩

/-- Direct interface for approximation by finite Fourier polynomials and their
first derivatives, with the derivative coefficients in physical units. -/
theorem exists_graphMultiplier_of_fourier_approx {ι : Type*} {l : Filter ι} [l.NeBot] (k : Phase)
    (S : ι → Finset Index) (b : ι → Index → ℂ) (F : CellL2 →L[ℂ] CellL2)
    (D : Fin 3 → CellL2 →L[ℂ] CellL2)
    (hF : ∀ v, Tendsto (fun i => fourierScalarL2Mul (S i) (b i) v) l (𝓝 (F v)))
    (hD : ∀ j v, Tendsto (fun i => fourierScalarL2Mul (S i)
      (fun r => b i r * ((2*Real.pi*r j : ℝ) : ℂ)) v) l (𝓝 (D j v))) :
    ∃ T : formGraph k →L[ℂ] formGraph k, GraphMultiplier k F D T ∧
      ∀ u, Tendsto (fun i => fourierScalarGraphMul k (S i) (b i) u) l (𝓝 (T u)) :=
  exists_graphMultiplier_of_tendsto k F D _ _ _ (fun i => fourierScalarGraphMultiplier k (S i) (b i)) hF hD

private theorem cmul_mem (f : C(Cell, ℂ)) (u : CellL2) :
    MemLp (fun x => f x * u x) 2 (volume : Measure Cell) :=
  (Lp.memLp u).mul' (p := ⊤) (memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (.of_forall f.norm_coe_le_norm))

private def cmul (f : C(Cell, ℂ)) (u : CellL2) : CellL2 := (cmul_mem f u).toLp _

private theorem cmul_ae (f : C(Cell, ℂ)) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), cmul f u x = f x * u x := (cmul_mem f u).coeFn_toLp

private theorem cmul_norm (f : C(Cell, ℂ)) (u : CellL2) : ‖cmul f u‖ ≤ ‖f‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cmul_ae f u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

private def cmulLinear (f : C(Cell, ℂ)) : CellL2 →ₗ[ℂ] CellL2 where
  toFun := cmul f
  map_add' u v := by
    apply Lp.ext
    filter_upwards [cmul_ae f (u+v), cmul_ae f u, cmul_ae f v, Lp.coeFn_add u v,
      Lp.coeFn_add (cmul f u) (cmul f v)] with x hs hu hv ha hb
    simp only [hs, ha, hb, Pi.add_apply, hu, hv, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [cmul_ae f (c • u), cmul_ae f u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (cmul f u)] with x hs hu ha hb
    simp only [RingHom.id_apply, hs, ha, hb, Pi.smul_apply, hu, smul_eq_mul, mul_left_comm]

private def cmulCLM (f : C(Cell, ℂ)) : CellL2 →L[ℂ] CellL2 :=
  (cmulLinear f).mkContinuous ‖f‖ (cmul_norm f)

private def cmulSymbol : C(Cell, ℂ) →ₗ[ℂ] (CellL2 →L[ℂ] CellL2) where
  toFun := cmulCLM
  map_add' f g := by
    ext1 u
    apply Lp.ext
    filter_upwards [cmul_ae (f+g) u, cmul_ae f u, cmul_ae g u,
      Lp.coeFn_add (cmul f u) (cmul g u)] with x hs hf hg ht
    change cmul (f+g) u x = (cmul f u + cmul g u : CellL2) x
    simp only [hs, ht, Pi.add_apply, hf, hg, ContinuousMap.add_apply, add_mul]
  map_smul' c f := by
    ext1 u
    apply Lp.ext
    filter_upwards [cmul_ae (c • f) u, cmul_ae f u, Lp.coeFn_smul c (cmul f u)] with x hs hf ht
    change cmul (c • f) u x = (c • cmul f u : CellL2) x
    simp only [hs, ht, Pi.smul_apply, hf, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]

/-- The continuous complex symbol-to-multiplication map in the L² operator norm. -/
def continuousScalarL2Mul : C(Cell, ℂ) →L[ℂ] (CellL2 →L[ℂ] CellL2) :=
  cmulSymbol.mkContinuous 1 fun f => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (cmul_norm f)

theorem continuousScalarL2Mul_ae (f : C(Cell, ℂ)) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), continuousScalarL2Mul f u x = f x * u x := cmul_ae f u

theorem continuousScalarL2Mul_character (r : Index) :
    continuousScalarL2Mul (mFourier r) = characterL2Mul r := by
  ext1 u
  apply Lp.ext
  filter_upwards [continuousScalarL2Mul_ae (mFourier r) u, characterL2Mul_ae r u] with x hx hy
  exact hx.trans hy.symm

/-- Absolute convergence of the physical Fourier coefficients gives operator-norm
convergence of the L² multiplier series to multiplication by the original symbol. -/
theorem hasSum_fourierScalarL2Mul (f : C(Cell, ℂ)) (hf : Summable (mFourierCoeff f)) :
    HasSum (fun r => mFourierCoeff f r • characterL2Mul r) (continuousScalarL2Mul f) := by
  simpa only [map_smul, continuousScalarL2Mul_character] using
    continuousScalarL2Mul.hasSum (hasSum_mFourier_series_of_summable hf)

theorem tendsto_fourierScalarL2Mul (f : C(Cell, ℂ)) (hf : Summable (mFourierCoeff f)) :
    Tendsto (fun S => fourierScalarL2Mul S (mFourierCoeff f)) atTop (𝓝 (continuousScalarL2Mul f)) :=
  hasSum_fourierScalarL2Mul f hf

theorem tendsto_fourierScalarL2Mul_apply (f : C(Cell, ℂ)) (hf : Summable (mFourierCoeff f))
    (u : CellL2) : Tendsto (fun S => fourierScalarL2Mul S (mFourierCoeff f) u) atTop
      (𝓝 (continuousScalarL2Mul f u)) := by
  let ev : (CellL2 →L[ℂ] CellL2) →L[ℂ] CellL2 := ContinuousLinearMap.apply ℂ CellL2 u
  change Tendsto (ev ∘ fun S => fourierScalarL2Mul S (mFourierCoeff f)) atTop
    (𝓝 (ev (continuousScalarL2Mul f)))
  exact (ev.continuous.tendsto _).comp (tendsto_fourierScalarL2Mul f hf)

theorem fourierIndex_real_norm (n : Index) : ‖fun i => (n i : ℝ)‖ = ‖n‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Real.norm_eq_abs, Int.norm_eq_abs] using norm_le_pi_norm n i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Real.norm_eq_abs, Int.norm_eq_abs] using norm_le_pi_norm (fun j => (n j : ℝ)) i

/-- In three dimensions, every power strictly below minus three is summable
over nonzero integer Fourier modes. Real powers assign zero at the zero mode. -/
theorem fourierIndex_summable_norm_rpow (s : ℝ) (hs : s < -3) :
    Summable (fun n : Index => ‖n‖ ^ s) := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))
  let e : Index → L := fun n => ⟨fun i => (n i : ℝ),
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨n i, by simp⟩)⟩
  have he : Function.Injective e := by
    intro x y h
    funext i
    have hi := congrArg (fun v : L => v.val i) h
    exact_mod_cast (show (x i : ℝ) = (y i : ℝ) from hi)
  have hn (n : Index) : ‖e n‖ = ‖n‖ := fourierIndex_real_norm n
  have hr : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
    rfl
  have h := (ZLattice.summable_norm_rpow L s (by simpa [hr] using hs)).comp_injective he
  simpa only [Function.comp_def, hn] using h

theorem fourierIndex_summable_real_norm_inv_pow (p : ℕ) (hp : 3 < p) :
    Summable (fun n : Index => ‖fun i => (n i : ℝ)‖⁻¹ ^ p) := by
  have hpr : (3 : ℝ) < p := by exact_mod_cast hp
  have hs : -(p : ℝ) < -3 := neg_lt_neg hpr
  simpa only [fourierIndex_real_norm, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
    using fourierIndex_summable_norm_rpow (-(p : ℝ)) hs

/-- The nonsingular weight used in absolute-convergence comparisons. -/
theorem fourierIndex_summable_one_add_norm_rpow (s : ℝ) (hs : s < -3) :
    Summable (fun n : Index => (1 + ‖n‖) ^ s) := by
  apply (fourierIndex_summable_norm_rpow s hs).of_norm_bounded_eventually
  have hne : ∀ᶠ n : Index in cofinite, n ≠ 0 := (Set.finite_singleton (0 : Index)).compl_mem_cofinite
  filter_upwards [hne] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hn) (by linarith) (by linarith)

end PeriodicAcoustic
