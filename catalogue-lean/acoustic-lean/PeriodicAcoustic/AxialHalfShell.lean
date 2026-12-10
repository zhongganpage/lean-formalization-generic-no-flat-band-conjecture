import PeriodicAcoustic.FreeFibre
import PeriodicAcoustic.AxialLogCollisions

/-! The two lowest modes at any single-coordinate half-period phase.
The associated nonzero gradients point along the selected axis almost
everywhere. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The nonzero index in the two-mode lowest shell at the phase `πe_j`. -/
def axialHalfOtherIndex (j : Fin 3) : Index := Pi.single j (-1)

def axialHalfLowestShell (j : Fin 3) : Finset Index := {0,axialHalfOtherIndex j}

theorem axialHalfOtherIndex_ne_zero (j : Fin 3) : axialHalfOtherIndex j ≠ 0 := by
  intro h
  have h' := congrFun h j
  norm_num [axialHalfOtherIndex] at h'

private def axialHalfComponent (j : Fin 3) (n : Index) (i : Fin 3) : ℤ :=
  2*n i + if i = j then 1 else 0

private theorem axialHalf_modeWeight (j : Fin 3) (n : Index) :
    modeWeight (axialComparisonPhase j) n =
      Real.pi^2 * (∑ i, (axialHalfComponent j n i : ℝ)^2) := by
  rw [modeWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [momentum,axialComparisonPhase,axialHalfComponent]
    ring
  · simp [momentum,axialComparisonPhase,axialHalfComponent,hi]
    ring

theorem axialHalf_momentum_zero (j i : Fin 3) :
    momentum (axialComparisonPhase j) 0 i = if i = j then Real.pi else 0 := by
  by_cases hi : i = j
  · subst i
    simp [momentum,axialComparisonPhase]
  · simp [momentum,axialComparisonPhase,hi]

theorem axialHalf_momentum_other (j i : Fin 3) :
    momentum (axialComparisonPhase j) (axialHalfOtherIndex j) i =
      if i = j then -Real.pi else 0 := by
  by_cases hi : i = j
  · subst i
    simp [momentum,axialComparisonPhase,axialHalfOtherIndex]
    ring
  · simp [momentum,axialComparisonPhase,axialHalfOtherIndex,hi]

/-- Both retained modes have exact energy π². -/
theorem axialHalfLowestShell_modeWeight (j : Fin 3) {n : Index}
    (hn : n ∈ axialHalfLowestShell j) :
    modeWeight (axialComparisonPhase j) n = Real.pi^2 := by
  simp only [axialHalfLowestShell,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · simp [modeWeight,axialHalf_momentum_zero]
  · simp [modeWeight,axialHalf_momentum_other]

private theorem int_sq_ge_sq {z m : ℤ} (hm : 0 ≤ m)
    (h : z ≤ -m ∨ m ≤ z) : m^2 ≤ z^2 := by
  rcases h with hd | hd
  · have hz : m ≤ -z := by omega
    simpa only [neg_sq] using (sq_le_sq₀ hm (hm.trans hz)).mpr hz
  · exact (sq_le_sq₀ hm (hm.trans hd)).mpr hd

/-- Every other mode lies at or above the next free shell, of energy 5π². -/
theorem axialHalfLowestShell_exterior_modeWeight (j : Fin 3) {n : Index}
    (hn : n ∉ axialHalfLowestShell j) :
    5*Real.pi^2 ≤ modeWeight (axialComparisonPhase j) n := by
  have hj : (1 : ℤ) ≤ axialHalfComponent j n j ^ 2 := by
    change (1 : ℤ)^2 ≤ _
    apply int_sq_ge_sq (by norm_num)
    simp only [axialHalfComponent,ite_true]
    omega
  have hsum : (5 : ℤ) ≤ ∑ i, axialHalfComponent j n i ^ 2 := by
    by_cases h : ∃ i, i ≠ j ∧ n i ≠ 0
    · obtain ⟨i,hij,hi⟩ := h
      have hfour : (4 : ℤ) ≤ axialHalfComponent j n i ^ 2 := by
        change (2 : ℤ)^2 ≤ _
        apply int_sq_ge_sq (by norm_num)
        simp only [axialHalfComponent,hij,ite_false,add_zero]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p : Fin 3 => axialHalfComponent j n p ^ 2)
        (Finset.subset_univ ({i,j} : Finset (Fin 3))) (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_pair hij] at hle
      omega
    · have ht (i : Fin 3) (hi : i ≠ j) : n i = 0 := by
        by_contra hn₀
        exact h ⟨i,hi,hn₀⟩
      have hn0 : n j ≠ 0 := by
        intro hz
        apply hn
        apply Finset.mem_insert.mpr
        left
        funext i
        by_cases hi : i = j
        · simpa [hi] using hz
        · exact ht i hi
      have hnm : n j ≠ -1 := by
        intro hz
        apply hn
        apply Finset.mem_insert.mpr
        right
        apply Finset.mem_singleton.mpr
        funext i
        by_cases hi : i = j
        · subst i
          simpa [axialHalfOtherIndex] using hz
        · simpa [axialHalfOtherIndex,Pi.single_eq_of_ne hi] using ht i hi
      have hnine : (9 : ℤ) ≤ axialHalfComponent j n j ^ 2 := by
        change (3 : ℤ)^2 ≤ _
        apply int_sq_ge_sq (by norm_num)
        simp only [axialHalfComponent,ite_true]
        omega
      have hle := Finset.single_le_sum (f := fun i : Fin 3 => axialHalfComponent j n i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      omega
  rw [axialHalf_modeWeight,mul_comm 5]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (sq_nonneg _)

/-- No modes other than the two listed ones have weight π². -/
theorem axialHalf_modeWeight_eq_iff (j : Fin 3) (n : Index) :
    modeWeight (axialComparisonPhase j) n = Real.pi^2 ↔ n ∈ axialHalfLowestShell j := by
  constructor
  · intro he
    by_contra hn
    have hl := axialHalfLowestShell_exterior_modeWeight j hn
    have hp : 0 < Real.pi^2 := by positivity
    linarith
  · exact axialHalfLowestShell_modeWeight j

private theorem cellL2_eq_zero_of_coeff_zero (f : CellL2)
    (h : ∀ n, mFourierCoeff f n = 0) : f = 0 := by
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,lp.coeFn_zero,Pi.zero_apply]
  exact h n

private theorem cellL2_eq_two_modes (f : CellL2) (n m : Index) (hnm : n ≠ m)
    (h : ∀ k, k ≠ n → k ≠ m → mFourierCoeff f k = 0) :
    f = mFourierCoeff f n • mFourierBasis n + mFourierCoeff f m • mFourierBasis m := by
  apply mFourierBasis.repr.injective
  rw [map_add,map_smul,map_smul,HilbertBasis.repr_self,HilbertBasis.repr_self]
  apply lp.ext
  funext k
  rw [mFourierBasis_repr,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_smul,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply,lp.single_apply,lp.single_apply]
  by_cases hkn : k = n
  · subst k
    simp [hnm]
  · by_cases hkm : k = m
    · subst k
      simp [Ne.symm hnm]
    · simp [hkn,hkm,h k hkn hkm]

private theorem axialHalf_character (j : Fin 3) (x : Cell) :
    mFourier (axialHalfOtherIndex j) x = conj (fourier 1 (x j)) := by
  have hn : axialHalfOtherIndex j = -(Pi.single j 1 : Index) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [axialHalfOtherIndex]
    · simp [axialHalfOtherIndex,hi]
  rw [hn,mFourier_neg,mFourier_single]

/-- Each level set of the nonconstant axial character has Haar measure zero. -/
theorem ae_axialHalf_character_ne (j : Fin 3) (z : ℂ) :
    ∀ᵐ x ∂(volume : Measure Cell), mFourier (axialHalfOtherIndex j) x ≠ z := by
  let f (x : UnitAddCircle) : ℂ := conj (fourier 1 x)
  have hinj : Function.Injective f := by
    intro x y h
    have hh := star_injective (show star (fourier 1 x) = star (fourier 1 y) from h)
    rw [fourier_one,fourier_one] at hh
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.coe_injective hh)
  by_cases h : ∃ t, f t = z
  · obtain ⟨t,ht⟩ := h
    let : IsFiniteMeasure (volume : Measure UnitAddCircle) := by
      change IsFiniteMeasure AddCircle.haarAddCircle
      infer_instance
    let : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun y => by
      change AddCircle.haarAddCircle (T := 1) {y} = 0
      have hnorm := AddCircle.volume_eq_smul_haarAddCircle (T := 1)
      simp only [ENNReal.ofReal_one,one_smul] at hnorm
      have hy := AddCircle.volume_closedBall (T := 1) (x := y) 0
      simpa [hnorm] using hy⟩
    have hne : ∀ᵐ x ∂(volume : Measure Cell), x j ≠ t :=
      Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) j t
    filter_upwards [hne] with x hx he
    apply hx
    apply hinj
    rwa [axialHalf_character,← ht] at he
  · exact Filter.Eventually.of_forall fun x he => h ⟨x j,(axialHalf_character j x).symm.trans he⟩

private theorem ae_ne_zero_of_axialHalf_two_modes (j : Fin 3) (f : CellL2) (hf : f ≠ 0)
    (hs : ∀ n ∉ axialHalfLowestShell j, mFourierCoeff f n = 0) :
    ∀ᵐ x ∂(volume : Measure Cell), f x ≠ 0 := by
  let n := axialHalfOtherIndex j
  let a := mFourierCoeff f 0
  let b := mFourierCoeff f n
  have heq : f = a • mFourierBasis 0 + b • mFourierBasis n := by
    apply cellL2_eq_two_modes f 0 n (Ne.symm (axialHalfOtherIndex_ne_zero j))
    intro k hk₀ hk₁
    exact hs k (by simp [axialHalfLowestShell,hk₀,show k ≠ axialHalfOtherIndex j from hk₁])
  rw [heq]
  have heq₀ : (mFourierBasis (d := Fin 3) 0 : CellL2) =ᵐ[volume] mFourier 0 := by
    rw [coe_mFourierBasis]
    exact coeFn_mFourierLp 2 0
  have heq₁ : (mFourierBasis (d := Fin 3) n : CellL2) =ᵐ[volume] mFourier n := by
    rw [coe_mFourierBasis]
    exact coeFn_mFourierLp 2 n
  have hR : ((a • mFourierBasis 0 + b • mFourierBasis n : CellL2) : Cell → ℂ)
      =ᵐ[volume] fun x => a + b * mFourier n x := by
    filter_upwards [Lp.coeFn_add (a • mFourierBasis 0) (b • mFourierBasis n),
      Lp.coeFn_smul a (mFourierBasis 0),Lp.coeFn_smul b (mFourierBasis n),heq₀,heq₁]
        with x hx hxa hxb h₀ h₁
    rw [hx,Pi.add_apply,hxa,hxb]
    change a * (mFourierBasis 0 : CellL2) x + b * (mFourierBasis n : CellL2) x = _
    rw [h₀,h₁,mFourier_zero,ContinuousMap.one_apply,mul_one]
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha
      apply hf
      simp [heq,ha,hb]
    filter_upwards [hR] with x hx
    rw [hx,hb,zero_mul,add_zero]
    exact ha
  · filter_upwards [hR,ae_axialHalf_character_ne j (-a/b)] with x hx hc
    intro hz
    apply hc
    apply (eq_div_iff hb).mpr
    have hh : a + b * mFourier n x = 0 := hx.symm.trans hz
    linear_combination hh

private theorem axialHalf_shell_grad_coeff_zero (j : Fin 3)
    (u : FormVector (axialComparisonPhase j))
    (hs : ∀ n ∉ axialHalfLowestShell j, mFourierCoeff u.val n = 0) (i : Fin 3)
    (hi : i ≠ j) : u.grad i = 0 := by
  apply cellL2_eq_zero_of_coeff_zero
  intro n
  rw [u.grad_coeff]
  by_cases hn : n ∈ axialHalfLowestShell j
  · simp only [axialHalfLowestShell,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · simp [axialHalf_momentum_zero,hi]
    · simp [axialHalf_momentum_other,hi]
  · simp [hs n hn]

/-- A nonzero vector on the axial two-mode shell has zero transverse
gradient and an axial gradient which is nonzero almost everywhere. -/
theorem ae_axialHalfLowestShell_grad (j : Fin 3)
    (u : FormVector (axialComparisonPhase j)) (hu : u.val ≠ 0)
    (hs : ∀ n ∉ axialHalfLowestShell j, mFourierCoeff u.val n = 0) :
    ∀ᵐ x ∂(volume : Measure Cell), u.grad j x ≠ 0 ∧ ∀ i ≠ j, u.grad i x = 0 := by
  have hgs (n : Index) (hn : n ∉ axialHalfLowestShell j) :
      mFourierCoeff (u.grad j) n = 0 := by
    rw [u.grad_coeff,hs n hn,mul_zero]
  have hgrad : u.grad j ≠ 0 := by
    intro hz
    apply hu
    apply cellL2_eq_zero_of_coeff_zero
    intro n
    by_cases hn : n ∈ axialHalfLowestShell j
    · have hcn : mFourierCoeff (u.grad j) n = 0 := by
        rw [hz,← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]
      rw [u.grad_coeff] at hcn
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [axialHalfLowestShell,Finset.mem_insert,Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · simp only [axialHalf_momentum_zero,ite_true] at hcn
        exact (mul_eq_zero.mp hcn).resolve_left hπ
      · simp only [axialHalf_momentum_other,ite_true,Complex.ofReal_neg] at hcn
        exact (mul_eq_zero.mp hcn).resolve_left (neg_ne_zero.mpr hπ)
    · exact hs n hn
  have hzero : ∀ᵐ x ∂(volume : Measure Cell), ∀ i ≠ j, u.grad i x = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i ≠ j
    · rw [axialHalf_shell_grad_coeff_zero j u hs i hi]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Cell))] with x hx _
      exact hx
    · exact Filter.Eventually.of_forall fun x h => False.elim (hi h)
  exact (ae_ne_zero_of_axialHalf_two_modes j (u.grad j) hgrad hgs).and hzero


end PeriodicAcoustic
