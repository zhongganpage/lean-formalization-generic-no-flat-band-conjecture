import PeriodicAcoustic.Class59PairFourierPartitions

/-! The reflected-pair Schur estimate uses the entrywise absolute sum of the
two directions of one Fourier hop. This retains the disjoint coordinate
supports of the forward and reverse entries. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

variable {ι : Type*} [Fintype ι]

abbrev ReflectedFiber (ι : Type*) [Fintype ι] := EuclideanSpace ℂ (ι × Bool)

def reflectedEntry (A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι) (r c : ι × Bool) : ℂ := by
  classical
  exact A (EuclideanSpace.single c 1) r

theorem reflectedEntry_apply (A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι)
    (v : ReflectedFiber ι) (r : ι × Bool) :
    A v r = ∑ c, reflectedEntry A r c * v c := by
  classical
  have h : (∑ c : ι × Bool, v c • EuclideanSpace.single c (1 : ℂ)) = v := by
    ext c
    simp [EuclideanSpace.single, Pi.single_apply, mul_ite]
  conv_lhs => rw [← h]
  simp only [reflectedEntry, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem reflectedEntry_adjoint (A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι) (r c : ι × Bool) :
    reflectedEntry A.adjoint r c = star (reflectedEntry A c r) := by
  classical
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul, reflectedEntry, Complex.star_def] using
    (ContinuousLinearMap.adjoint_inner_right A (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))

def reflectedEntryCap (A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι) (i j : ι) (s t : Bool) : ℝ :=
  ‖reflectedEntry A (i,s) (j,t)‖ + ‖reflectedEntry A.adjoint (i,s) (j,t)‖

/-- The row and column bounds on the 2-by-2 absolute entry majorant of
one forward and backward hop. -/
def ReflectedPairCap (A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι) (K : ι → ι → ℝ) : Prop :=
  ∀ i j, (∀ s, (∑ t : Bool, reflectedEntryCap A i j s t) ≤ K i j) ∧
    (∀ t, (∑ s : Bool, reflectedEntryCap A i j s t) ≤ K i j)

theorem ReflectedPairCap.nonnegative {A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι}
    {K : ι → ι → ℝ} (hK : ReflectedPairCap A K) (i j : ι) : 0 ≤ K i j :=
  (Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)).trans ((hK i j).1 false)

private def scalarShift (q : TransverseMode) (c : TransverseMode → ℂ) (k : ℝ)
    (h : ∀ m, ‖c m‖ ≤ k) : TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  transverseBlockShift q (fun m => c m • ContinuousLinearMap.id ℂ ℂ) k (fun m =>
    (by simpa [norm_smul, ContinuousLinearMap.norm_id] using h m))

@[simp] private theorem scalarShift_apply (q : TransverseMode) (c : TransverseMode → ℂ) (k : ℝ)
    (h : ∀ m, ‖c m‖ ≤ k) (u : TransverseBlockL2 ℂ) (m : TransverseMode) :
    scalarShift q c k h u m = c m * u (m-q) := by
  simp [scalarShift, smul_eq_mul]

private theorem scalarShift_norm_le (q : TransverseMode) (c : TransverseMode → ℂ)
    (k : ℝ) (h : ∀ m, ‖c m‖ ≤ k) (u : TransverseBlockL2 ℂ) :
    ‖scalarShift q c k h u‖ ≤ k * ‖u‖ :=
  (scalarShift q c k h).le_of_opNorm_le (by
    unfold scalarShift
    exact transverseBlockShift_opNorm_le _ _ _ _) _

private theorem reflectedCoordinate_twoHop_le (A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι)
    (q : TransverseMode) (b c : TransverseMode → ℂ) (k : ℝ)
    (hb : ∀ m, ‖b m‖ ≤ k) (hc : ∀ m, ‖c m‖ ≤ k) (u v : ReflectedBlocks ι)
    (hv : ∀ m, v m = b m • A (u (m-q)) + c m • A.adjoint (u (m+q))) (r : ι × Bool) :
    ‖transverseCoordinate r v‖ ≤ ∑ j, ∑ t : Bool,
      (k * reflectedEntryCap A r.1 j r.2 t) * ‖transverseCoordinate (j,t) u‖ := by
  let L (a : ι × Bool) :=
    scalarShift q (fun m => b m * reflectedEntry A r a) (k * ‖reflectedEntry A r a‖)
      (fun m => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb m) (norm_nonneg _))
  let R (a : ι × Bool) :=
    scalarShift (-q) (fun m => c m * reflectedEntry A.adjoint r a) (k * ‖reflectedEntry A.adjoint r a‖)
      (fun m => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc m) (norm_nonneg _))
  have he : transverseCoordinate r v = ∑ a : ι × Bool,
      (L a (transverseCoordinate a u) + R a (transverseCoordinate a u)) := by
    apply lp.ext
    funext m
    simp only [transverseCoordinate_apply, hv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      reflectedEntry_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_add, Pi.add_apply,
      L, R, scalarShift_apply, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, ← Fintype.sum_prod_type (fun a : ι × Bool =>
    (k * reflectedEntryCap A r.1 a.1 r.2 a.2) * ‖transverseCoordinate a u‖)]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  calc
    _ ≤ ‖L a (transverseCoordinate a u)‖ + ‖R a (transverseCoordinate a u)‖ := norm_add_le _ _
    _ ≤ (k * ‖reflectedEntry A r a‖) * ‖transverseCoordinate a u‖ +
          (k * ‖reflectedEntry A.adjoint r a‖) * ‖transverseCoordinate a u‖ :=
      add_le_add (scalarShift_norm_le _ _ _ _ _) (scalarShift_norm_le _ _ _ _ _)
    _ = _ := by rcases a with ⟨j,t⟩; unfold reflectedEntryCap; ring

private def twoVector (x : Bool → ℝ) : EuclideanSpace ℝ Bool := WithLp.toLp 2 x

private theorem twoVector_norm_sq (x : Bool → ℝ) : ‖twoVector x‖ ^ 2 = ∑ s, x s ^ 2 := by
  simp [twoVector, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

private theorem twoVector_norm_mono {x y : Bool → ℝ}
    (hx : ∀ s, 0 ≤ x s) (h : ∀ s, x s ≤ y s) : ‖twoVector x‖ ≤ ‖twoVector y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [twoVector_norm_sq]
  exact Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (hx s) (h s) 2

private theorem twoVector_schur (M : Bool → Bool → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ s t, 0 ≤ M s t) (hr : ∀ s, (∑ t, M s t) ≤ K)
    (hc : ∀ t, (∑ s, M s t) ≤ K) (x : Bool → ℝ) :
    ‖twoVector (fun s => ∑ t, M s t * x t)‖ ≤ K * ‖twoVector x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [twoVector_norm_sq, mul_pow, twoVector_norm_sq]
  have hpoint (s : Bool) :
      (∑ t, M s t * x t)^2 ≤ K * ∑ t, M s t * x t^2 := by
    have h : (∑ t, M s t * x t)^2 ≤ (∑ t, M s t) * ∑ t, M s t * x t^2 := by
      simp only [Fintype.sum_bool]
      nlinarith only [mul_nonneg (mul_nonneg (hm s false) (hm s true)) (sq_nonneg (x false - x true))]
    exact h.trans (mul_le_mul_of_nonneg_right (hr s)
      (Finset.sum_nonneg fun t _ => mul_nonneg (hm s t) (sq_nonneg _)))
  calc
    _ ≤ ∑ s, K * ∑ t, M s t * x t^2 := Finset.sum_le_sum (fun s _ => hpoint s)
    _ = K * ∑ t, (∑ s, M s t) * x t^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ K * ∑ t, K * x t^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hc t) (sq_nonneg _))) hK
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem twoVector_coordinateNorm (u : ReflectedBlocks ι) (i : ι) :
    ‖twoVector (fun s => ‖transverseCoordinate (i,s) u‖)‖ = ‖transversePair i u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [twoVector_norm_sq, transversePair_norm_sq]

/-- Convert scalar coordinate bounds into rectangular reflected pair
bounds using 2-by-2 nonnegative row and column majorants. -/
theorem transversePair_of_coordinate_bounds {κ : Type*} [Fintype κ]
    (u : ReflectedBlocks κ) (v : ReflectedBlocks ι)
    (M : ι → κ → Bool → Bool → ℝ) (K : ι → κ → ℝ)
    (hm : ∀ i j s t, 0 ≤ M i j s t)
    (hr : ∀ i j s, (∑ t, M i j s t) ≤ K i j)
    (hc : ∀ i j t, (∑ s, M i j s t) ≤ K i j)
    (h : ∀ i s, ‖transverseCoordinate (i,s) v‖ ≤
      ∑ j, ∑ t, M i j s t * ‖transverseCoordinate (j,t) u‖) (i : ι) :
    ‖transversePair i v‖ ≤ ∑ j, K i j * ‖transversePair j u‖ := by
  let x (j : κ) (t : Bool) := ‖transverseCoordinate (j,t) u‖
  let f (j : κ) (s : Bool) := ∑ t, M i j s t * x j t
  let F (j : κ) : EuclideanSpace ℝ Bool := twoVector (f j)
  have hF (s : Bool) : (∑ j, F j) s = ∑ j, ∑ t, M i j s t * x j t := by
    simp only [F, f, twoVector, WithLp.ofLp_sum, Finset.sum_apply]
  have hsum :
      ‖twoVector (fun s => ‖transverseCoordinate (i,s) v‖)‖ ≤ ‖∑ j, F j‖ := by
    change _ ≤ ‖twoVector (fun s => (∑ j, F j) s)‖
    exact twoVector_norm_mono (fun _ => norm_nonneg _) (fun s => by rw [hF]; exact h i s)
  rw [← twoVector_coordinateNorm v i]
  refine hsum.trans ((norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro j _
  change ‖twoVector (f j)‖ ≤ K i j * ‖transversePair j u‖
  rw [← twoVector_coordinateNorm u j]
  exact twoVector_schur _ ((Finset.sum_nonneg fun t _ => hm i j false t).trans (hr i j false))
    (hm i j) (hr i j) (hc i j) _

/-- Pairwise norm estimate for arbitrary bounded scalar masks on the
forward and backward terms of one material shift. -/
theorem transversePair_twoHop_le (A : ReflectedFiber ι →L[ℂ] ReflectedFiber ι)
    (q : TransverseMode) (b c : TransverseMode → ℂ) (ρ : ℝ)
    (hb : ∀ m, ‖b m‖ ≤ ρ) (hc : ∀ m, ‖c m‖ ≤ ρ)
    (K : ι → ι → ℝ) (hK : ReflectedPairCap A K) (u v : ReflectedBlocks ι)
    (hv : ∀ m, v m = b m • A (u (m-q)) + c m • A.adjoint (u (m+q))) (i : ι) :
    ‖transversePair i v‖ ≤ ∑ j, ρ * K i j * ‖transversePair j u‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hb 0)
  refine transversePair_of_coordinate_bounds u v (fun i j s t => ρ * reflectedEntryCap A i j s t)
    (fun i j => ρ * K i j)
    (fun _ _ _ _ => mul_nonneg hρ (add_nonneg (norm_nonneg _) (norm_nonneg _))) ?_ ?_
    (fun i s => reflectedCoordinate_twoHop_le A q b c ρ hb hc u v hv (i,s)) i
  · intro i j s
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hK i j).1 s) hρ
  · intro i j t
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hK i j).2 t) hρ

end PeriodicAcoustic.Class59
