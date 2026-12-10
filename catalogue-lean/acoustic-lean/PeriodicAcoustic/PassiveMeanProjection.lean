import PeriodicAcoustic.DirectionProjection

/-! The exact Fourier projection onto the subspace with zero labels in
all passive coordinates. The value and every shifted derivative use the
same mask on the full weak form domain. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The Fourier labels of functions depending only on the active coordinates. -/
def PassiveMeanMode (P : Finset (Fin 3)) (n : Index) : Prop :=
  ∀ i ∈ P, n i = 0

noncomputable instance (P : Finset (Fin 3)) (n : Index) : Decidable (PassiveMeanMode P n) :=
  Classical.propDecidable _

/-- The active-component projection in physical L². -/
def passiveMeanL2 (P : Finset (Fin 3)) : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection (fun n => if PassiveMeanMode P n then 0 else 1) 0

theorem passiveMeanL2_coeff (P : Finset (Fin 3)) (u : CellL2) (n : Index) :
    mFourierCoeff (passiveMeanL2 P u) n =
      if PassiveMeanMode P n then mFourierCoeff u n else 0 := by
  rw [passiveMeanL2,labelL2Projection_coeff]
  by_cases hn : PassiveMeanMode P n <;> simp [hn]

private theorem cellL2_ext_coeff {u v : CellL2}
    (h : ∀ n, mFourierCoeff u n = mFourierCoeff v n) : u = v := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem passiveMeanL2_idempotent (P : Finset (Fin 3)) (u : CellL2) :
    passiveMeanL2 P (passiveMeanL2 P u) = passiveMeanL2 P u := by
  apply cellL2_ext_coeff
  intro n
  by_cases hn : PassiveMeanMode P n <;> simp [passiveMeanL2_coeff,hn]

theorem passiveMeanL2_inner (P : Finset (Fin 3)) (u v : CellL2) :
    inner ℂ (passiveMeanL2 P u) v = inner ℂ u (passiveMeanL2 P v) := by
  simp only [MeasureTheory.L2.inner_def,RCLike.inner_apply']
  rw [← (hasSum_prod_mFourierCoeff (passiveMeanL2 P u) v).tsum_eq,
    ← (hasSum_prod_mFourierCoeff u (passiveMeanL2 P v)).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hn : PassiveMeanMode P n <;> simp [passiveMeanL2_coeff,hn]

theorem passiveMeanL2_eq_self_iff (P : Finset (Fin 3)) (u : CellL2) :
    passiveMeanL2 P u = u ↔ ∀ n, ¬ PassiveMeanMode P n → mFourierCoeff u n = 0 := by
  constructor
  · intro h n hn
    simpa only [h,ite_eq_right hn] using passiveMeanL2_coeff P u n
  · intro h
    apply cellL2_ext_coeff
    intro n
    by_cases hn : PassiveMeanMode P n <;> simp [passiveMeanL2_coeff,hn,h]

theorem passiveMeanL2_eq_zero_iff (P : Finset (Fin 3)) (u : CellL2) :
    passiveMeanL2 P u = 0 ↔ ∀ n, PassiveMeanMode P n → mFourierCoeff u n = 0 := by
  have hzero (n : Index) : mFourierCoeff (0 : CellL2) n = 0 := by
    rw [← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]
  constructor
  · intro h n hn
    simpa only [h,hzero,ite_eq_left hn] using (passiveMeanL2_coeff P u n).symm
  · intro h
    apply cellL2_ext_coeff
    intro n
    rw [passiveMeanL2_coeff,hzero]
    split_ifs with hn
    · exact h n hn
    · rfl

private def passiveMeanAmbient (P : Finset (Fin 3)) (k : Phase) :
    formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (passiveMeanL2 P).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem passiveMeanAmbient_apply (P : Finset (Fin 3)) (k : Phase) (u : formGraph k)
    (t : Option (Fin 3)) : passiveMeanAmbient P k u t = passiveMeanL2 P (u.1 t) := rfl

/-- The active-component projection acts continuously on the fibre form graph. -/
def passiveMeanGraph (P : Finset (Fin 3)) (k : Phase) :
    formGraph k →L[ℂ] formGraph k :=
  (passiveMeanAmbient P k).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro i n
    simp only [passiveMeanAmbient_apply,passiveMeanL2_coeff]
    by_cases hn : PassiveMeanMode P n <;> simp [hn,(mem_formGraph k _).mp u.property i n]))

private theorem passiveMeanGraph_coord (P : Finset (Fin 3)) (k : Phase) (u : formGraph k)
    (t : Option (Fin 3)) : (passiveMeanGraph P k u).1 t = passiveMeanL2 P (u.1 t) :=
  passiveMeanAmbient_apply P k u t

theorem passiveMeanGraph_value (P : Finset (Fin 3)) (k : Phase) (u : formGraph k) :
    formGraphValue k (passiveMeanGraph P k u) = passiveMeanL2 P (formGraphValue k u) :=
  passiveMeanGraph_coord P k u none

theorem passiveMeanGraph_grad (P : Finset (Fin 3)) (k : Phase) (u : formGraph k) (i : Fin 3) :
    formGraphGrad k i (passiveMeanGraph P k u) = passiveMeanL2 P (formGraphGrad k i u) :=
  passiveMeanGraph_coord P k u (some i)

theorem passiveMeanGraph_idempotent (P : Finset (Fin 3)) (k : Phase) (u : formGraph k) :
    passiveMeanGraph P k (passiveMeanGraph P k u) = passiveMeanGraph P k u := by
  apply Subtype.ext
  ext1 t
  simp only [passiveMeanGraph_coord,passiveMeanL2_idempotent]

theorem passiveMeanGraph_inner (P : Finset (Fin 3)) (k : Phase) (u v : formGraph k) :
    inner ℂ (passiveMeanGraph P k u) v = inner ℂ u (passiveMeanGraph P k v) := by
  change inner ℂ (passiveMeanGraph P k u).1 v.1 = inner ℂ u.1 (passiveMeanGraph P k v).1
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [passiveMeanGraph_coord,passiveMeanGraph_coord,passiveMeanL2_inner]

/-- A commuting positive mass makes its orthogonal complement to the
active subspace exactly the kernel of the passive-mean projection. -/
theorem passiveMeanL2_eq_zero_iff_mass_orthogonal (P : Finset (Fin 3))
    (M : CellL2 →L[ℂ] CellL2)
    (hcomm : ∀ u, passiveMeanL2 P (M u) = M (passiveMeanL2 P u))
    {δ : ℝ} (hδ : 0 < δ)
    (hM : ∀ u, δ*‖u‖^2 ≤ (inner ℂ u (M u)).re)
    (u : CellL2) :
    passiveMeanL2 P u = 0 ↔
      ∀ v : CellL2, passiveMeanL2 P v = v → inner ℂ v (M u) = 0 := by
  constructor
  · intro hu v hv
    conv_lhs => rw [← hv,passiveMeanL2_inner,hcomm,hu,map_zero,inner_zero_right]
  · intro h
    let v := passiveMeanL2 P u
    have hv : passiveMeanL2 P v = v := passiveMeanL2_idempotent P u
    have hzero : inner ℂ v (M v) = 0 := by
      change inner ℂ v (M (passiveMeanL2 P u)) = 0
      rw [← hcomm,← passiveMeanL2_inner,hv,h v hv]
    have hh := hM v
    rw [hzero,Complex.zero_re] at hh
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hn)))

end PeriodicAcoustic
