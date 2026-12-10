import PeriodicAcoustic.DirectionNoFlat
import PeriodicAcoustic.UniformApproximationAffineExceptions
import PeriodicAcoustic.UniformApproximationNamedEnumeration

/-! An invariant-direction anchor obtained by averaging over a single
coordinate. The interpolation scales just the modes that depend on that
coordinate, so every other coefficient remains fixed. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.TrigTensor

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))

private theorem integrable_on_circle {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : UnitAddCircle → Z} (h : Continuous f) : Integrable f :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Keep precisely the stored Fourier modes that are constant in coordinate `j`. -/
def coordinateMean (A : TrigTensor) (j : Fin 3) : TrigTensor :=
  { A with
    frequencies := A.frequencies.filter (fun g => g j = 0)
    amplitude_symm := fun g hg => A.amplitude_symm g (Finset.mem_filter.mp hg).1 }

/-- Keep precisely the remaining modes, and remove the constant coefficient. -/
def coordinateFluctuation (A : TrigTensor) (j : Fin 3) : TrigTensor :=
  { A with
    frequencies := A.frequencies.filter (fun g => g j ≠ 0)
    background := 0
    background_symm := fun _ _ => rfl
    amplitude_symm := fun g hg => A.amplitude_symm g (Finset.mem_filter.mp hg).1 }

private theorem continuous_update_coordinate (x : Cell) (j : Fin 3) :
    Continuous (fun t : UnitAddCircle => Function.update x j t) := by
  apply continuous_pi
  intro i
  by_cases h : i = j
  · subst i
    simp only [Function.update_self]
    exact continuous_id
  · simpa only [Function.update_of_ne h] using
      (continuous_const : Continuous (fun _ : UnitAddCircle => x i))

private theorem integral_fourier_nonzero {m : ℤ} (hm : m ≠ 0) :
    (∫ t : UnitAddCircle, (fourier m t : ℂ)) = 0 := by
  change (∫ t, (fourier (T := 1) m t : ℂ) ∂AddCircle.haarAddCircle) = 0
  have h := congrFun (fourierCoeff_fourier (T := 1) m) 0
  simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,
    one_smul,Pi.single_eq_of_ne (Ne.symm hm)] using h

private theorem mFourier_update (g : Index) (x : Cell) (j : Fin 3) (t : UnitAddCircle) :
    mFourier g (Function.update x j t) =
      fourier (g j) t * ∏ i ∈ Finset.univ.erase j, fourier (g i) (x i) := by
  change (∏ i, fourier (g i) (Function.update x j t i)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private theorem integral_mode_update (g : Index) (x : Cell) (j : Fin 3) (c : ℂ) :
    (∫ t : UnitAddCircle, (2 * (c * mFourier g (Function.update x j t)).re : ℝ)) =
      if g j = 0 then 2 * (c * mFourier g x).re else 0 := by
  by_cases h : g j = 0
  · rw [ite_eq_left h]
    have he (t : UnitAddCircle) : mFourier g (Function.update x j t) = mFourier g x := by
      have hx := mFourier_update g x j (x j)
      rw [Function.update_eq_self] at hx
      rw [mFourier_update,hx]
      simp [h]
    simp only [he,integral_const,probReal_univ,one_smul]
  · rw [ite_eq_right h,integral_const_mul]
    have hc : Continuous (fun t : UnitAddCircle => c * mFourier g (Function.update x j t)) :=
      continuous_const.mul ((mFourier g).continuous.comp (continuous_update_coordinate x j))
    have he :
        (∫ t : UnitAddCircle, c * mFourier g (Function.update x j t)) = 0 := by
      simp only [mFourier_update,← mul_assoc]
      rw [integral_mul_const, integral_const_mul, integral_fourier_nonzero h, mul_zero,zero_mul]
    have hi : (∫ t : UnitAddCircle, (c * mFourier g (Function.update x j t)).re) =
        (∫ t : UnitAddCircle, c * mFourier g (Function.update x j t)).re :=
      integral_re (integrable_on_circle hc)
    rw [hi,he,Complex.zero_re,mul_zero]

/-- The filter on stored labels represents the actual normalized Haar
average in that coordinate, without any restriction on the other labels. -/
theorem coordinateMean_field (A : TrigTensor) (j : Fin 3) (x : Cell) (i k : Fin 3) :
    (A.coordinateMean j).field x i k =
      ∫ t : UnitAddCircle, A.field (Function.update x j t) i k := by
  let f (g : Index) (t : UnitAddCircle) := (2 * (A.amplitude g i k *
    mFourier g (Function.update x j t)).re : ℝ)
  have hf (g : Index) : Continuous (f g) := by
    dsimp [f]
    have h := (mFourier g).continuous.comp (continuous_update_coordinate x j)
    fun_prop
  have hg : Continuous (fun t => ∑ g ∈ A.frequencies, f g t) := continuous_finsetSum _ fun g _ => hf g
  change A.background i k + ∑ g ∈ A.frequencies.filter (fun g => g j = 0),
      2 * (A.amplitude g i k * mFourier g x).re =
    ∫ t : UnitAddCircle, A.background i k + ∑ g ∈ A.frequencies, f g t
  rw [integral_add (integrable_const _) (integrable_on_circle hg),integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun g _ => integrable_on_circle (hf g)),Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun g _ => (integral_mode_update g x j _).symm

/-- Coordinate averaging preserves the same uniform ellipticity floor. -/
theorem coordinateMean_elliptic (A : TrigTensor) (j : Fin 3) {a : ℝ}
    (h : RealElliptic A.field a) : RealElliptic (A.coordinateMean j).field a := by
  intro x v
  simp_rw [coordinateMean_field]
  let f (t : UnitAddCircle) := ∑ i, ∑ k, A.field (Function.update x j t) i k * (v i * v k)
  have hc (i k : Fin 3) :
      Continuous (fun t => A.field (Function.update x j t) i k * (v i * v k)) :=
    ((A.field_continuous i k).comp (continuous_update_coordinate x j)).mul continuous_const
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => hc i k
  have hEq : (∫ t : UnitAddCircle, f t) =
      ∑ i, ∑ k, (∫ t : UnitAddCircle, A.field (Function.update x j t) i k) * (v i * v k) := by
    rw [show f = _ from rfl,integral_finsetSum _
      (fun i _ => integrable_on_circle (continuous_finsetSum _ fun k _ => hc i k))]
    simp_rw [integral_finsetSum _ (fun k _ => integrable_on_circle (hc _ k)),integral_mul_const]
  rw [← hEq]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_const _) (integrable_on_circle hf) (fun t => h (Function.update x j t) v)

/-- The coordinate average has no flat energy, with no upper contrast limit. -/
theorem coordinateMean_noFlatOn (A : TrigTensor) (j : Fin 3) {a : ℝ} (ha : 0 < a)
    (h : RealElliptic A.field a) : NoFlatOn (A.coordinateMean j).field univ := by
  let d : Index := Pi.single j 1
  have hd : d ≠ 0 := by
    intro hd₀
    have he := congrFun hd₀ j
    simp [d] at he
  apply (A.coordinateMean j).noFlatOn_univ_of_directionSupport d hd _ a ha (A.coordinateMean_elliptic j h)
  apply (A.coordinateMean j).directionSupport_of_frequencies d
  intro g hg
  change g ∈ A.frequencies.filter (fun g => g j = 0) at hg
  simpa [d,modeMark,Pi.single_apply] using (Finset.mem_filter.mp hg).2

/-- Scale the modes with nonzero coordinate label and keep the original
finite set of stored frequencies. -/
def coordinateMeanPath (A : TrigTensor) (j : Fin 3) (s : ℝ) : TrigTensor :=
  { A with
    amplitude := fun g i k => if g j = 0 then A.amplitude g i k else (s : ℂ) * A.amplitude g i k
    amplitude_symm := fun g hg i k => by rw [A.amplitude_symm g hg i k] }

/-- The same rule applies to the actual signed Fourier coefficients,
even if the stored support has redundant representatives. -/
theorem coordinateMeanPath_coefficient (A : TrigTensor) (j : Fin 3) (s : ℝ)
    (g : Index) (i k : Fin 3) :
    (A.coordinateMeanPath j s).coefficient g i k =
      if g j = 0 then A.coefficient g i k else (s : ℂ) * A.coefficient g i k := by
  by_cases hg : g j = 0
  · simp only [ite_eq_left hg,coefficient,coordinateMeanPath]
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    have hn (hfg : -f = g) : f j = 0 := by
      have he := congrFun hfg j
      simpa only [Pi.neg_apply, hg, neg_eq_zero] using he
    congr 1
    · by_cases hfg : f = g <;> simp [hfg,hg]
    · by_cases hfg : -f = g <;> simp [hfg,hn]
  · have hgz : g ≠ 0 := fun h => hg (by simp [h])
    simp only [ite_eq_right hg,coefficient,coordinateMeanPath,ite_eq_right hgz,zero_add,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [mul_add]
    have hn (hfg : -f = g) : f j ≠ 0 := by
      have he := congrFun hfg j
      exact fun h => hg (by simpa only [Pi.neg_apply,h,neg_zero] using he.symm)
    congr 1
    · by_cases hfg : f = g <;> simp [hfg,hg]
    · by_cases hfg : -f = g <;> simp [hfg,hn]

theorem coordinateMeanPath_field (A : TrigTensor) (j : Fin 3) (s : ℝ) :
    (A.coordinateMeanPath j s).field = affineField (A.coordinateMean j).field (A.coordinateFluctuation j).field s := by
  funext x i k
  simp only [coordinateMeanPath,coordinateMean,coordinateFluctuation,TrigTensor.field,affineField,Pi.zero_apply,
    zero_add,Finset.sum_filter,Finset.mul_sum]
  rw [add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : g j = 0
  · simp [h]
  · simp only [ite_eq_right h,ite_eq_left h,zero_add,mul_assoc,Complex.re_ofReal_mul]
    ring

@[simp] theorem coordinateMeanPath_one_field (A : TrigTensor) (j : Fin 3) :
    (A.coordinateMeanPath j 1).field = A.field := by
  funext x i k
  simp only [coordinateMeanPath,TrigTensor.field,Complex.ofReal_one,one_mul,ite_self]

/-- The field is the affine combination of the coordinate average and
the original field. -/
theorem coordinateMeanPath_field_convex (A : TrigTensor) (j : Fin 3) (s : ℝ) (x : Cell)
    (i k : Fin 3) :
    (A.coordinateMeanPath j s).field x i k = (1-s) * (A.coordinateMean j).field x i k + s * A.field x i k := by
  have h1 : affineField (A.coordinateMean j).field (A.coordinateFluctuation j).field 1 = A.field :=
    (A.coordinateMeanPath_field j 1).symm.trans (A.coordinateMeanPath_one_field j)
  rw [A.coordinateMeanPath_field j s,← h1]
  unfold affineField
  ring

/-- Partial averaging preserves the uniform floor for every interpolation
parameter between zero and one. -/
theorem coordinateMeanPath_elliptic (A : TrigTensor) (j : Fin 3) {a s : ℝ}
    (hA : RealElliptic A.field a) (hs : s ∈ Icc (0 : ℝ) 1) : RealElliptic (A.coordinateMeanPath j s).field a := by
  intro x v
  simp_rw [A.coordinateMeanPath_field_convex]
  have hQ :
      (∑ i, ∑ k, ((1 - s) * (A.coordinateMean j).field x i k + s * A.field x i k) * (v i * v k)) =
        (1-s) * (∑ i, ∑ k, (A.coordinateMean j).field x i k * (v i * v k)) +
          s * (∑ i, ∑ k, A.field x i k * (v i * v k)) := by
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  rw [hQ]
  have h0 := mul_le_mul_of_nonneg_left (A.coordinateMean_elliptic j hA x v) (sub_nonneg.mpr hs.2)
  have h1 := mul_le_mul_of_nonneg_left (hA x v) hs.1
  linarith only [h0,h1]

/-- The affine path through the coordinate average has only finitely many
exceptional parameters on each compact physical energy window. -/
theorem coordinateMeanPath_flatParameters_finite (A : TrigTensor) (j : Fin 3)
    {a : ℝ} (ha : 0 < a) (hA : RealElliptic A.field a) (M : ℝ) :
    {s ∈ Icc (0 : ℝ) 1 | ∃ E ∈ Icc (0 : ℝ) M, Flat (A.coordinateMeanPath j s).field E}.Finite := by
  let C := (A.coordinateMean j).field
  let B := (A.coordinateFluctuation j).field
  let D := incrementEllipticityDomain C B
  have hO : IsOpen D :=
    UniformAffineChecker.isOpen_natural_affine_domain C B (A.coordinateFluctuation j).field_continuous
  have hD : Icc (0 : ℝ) 1 ⊆ D := by
    intro s hs
    exact ⟨a,ha,(A.coordinateMeanPath_field j s) ▸ A.coordinateMeanPath_elliptic j hA hs⟩
  have h0 : (0 : ℝ) ∈ D := hD ⟨le_rfl,zero_le_one⟩
  have hsym s x i k : affineField C B s x i k = affineField C B s x k i := by
    change affineField (A.coordinateMean j).field (A.coordinateFluctuation j).field s x i k =
      affineField (A.coordinateMean j).field (A.coordinateFluctuation j).field s x k i
    rw [← A.coordinateMeanPath_field]
    exact (A.coordinateMeanPath j s).field_symmetric x i k
  simpa only [A.coordinateMeanPath_field,C,B] using
    UniformAffineCover.affine_flatParameters_finite_on_window C B (A.coordinateMean j).boundedField
      (A.coordinateFluctuation j).boundedField hO (UniformAffineCover.incrementDomain_ordConnected C B).isPreconnected
      h0 hsym (fun _ h => h) (A.coordinateMean_noFlatOn j ha hA)
      (l := 0) (u := 1) (E₀ := 0) (E₁ := M) zero_le_one hD le_rfl

/-- Except at countably many scales, partial averaging along one coordinate
gives no flat energy. In particular good scales approach the original
tensor from within the segment, even if the endpoint is exceptional. -/
theorem coordinateMeanPath_flatParameters_countable (A : TrigTensor) (j : Fin 3)
    {a : ℝ} (ha : 0 < a) (hA : RealElliptic A.field a) :
    {s ∈ Icc (0 : ℝ) 1 | ¬ NoFlatOn (A.coordinateMeanPath j s).field univ}.Countable := by
  let bad (m : ℕ) := {s ∈ Icc (0 : ℝ) 1 |
    ∃ E ∈ Icc (0 : ℝ) (m : ℝ), Flat (A.coordinateMeanPath j s).field E}
  have hcount : (⋃ m : ℕ, bad m).Countable :=
    countable_iUnion (fun m => (A.coordinateMeanPath_flatParameters_finite j ha hA m).countable)
  apply hcount.mono
  rintro s ⟨hs,hbad⟩
  simp only [noFlatOn_iff_not_flat,mem_univ,forall_true_left,not_forall,not_not] at hbad
  obtain ⟨E,hflat⟩ := hbad
  have hEll := A.coordinateMeanPath_elliptic j hA hs
  have hE := present_nonneg ha.le (A.coordinateMeanPath j s).boundedField hEll (hflat 0)
  obtain ⟨m,hm⟩ := exists_nat_ge E
  exact Set.mem_iUnion.mpr ⟨m,show s ∈ bad m from ⟨hs,E,⟨hE,hm⟩,hflat⟩⟩

/-- Good scales approach the original field from the interior of the
same support-preserving segment. -/
theorem coordinateMeanPath_noFlat_near_one (A : TrigTensor) (j : Fin 3)
    {a ε : ℝ} (ha : 0 < a) (hA : RealElliptic A.field a) (hε : 0 < ε) :
    ∃ s ∈ Ioo (max 0 (1-ε)) (1 : ℝ), NoFlatOn (A.coordinateMeanPath j s).field univ := by
  have hL : max (0 : ℝ) (1-ε) < 1 := max_lt (by norm_num) (sub_lt_self _ hε)
  obtain ⟨s,hs,hgood⟩ := dense_iff_inter_open.mp ((A.coordinateMeanPath_flatParameters_countable j ha hA).dense_compl ℝ)
    _ isOpen_Ioo (nonempty_Ioo.mpr hL)
  refine ⟨s,hs,?_⟩
  by_contra hbad
  exact hgood ⟨⟨(le_max_left _ _).trans hs.1.le,hs.2.le⟩,hbad⟩

end PeriodicAcoustic.TrigTensor
