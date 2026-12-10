import PeriodicAcoustic.ResidualSemialgebraic
import PeriodicAcoustic.ResidualNearbyEnergy

/-! The ordered-ring operator-norm sentence detects exactly the compact
no-flat-band windows below a fixed energy cap with positive observed mass. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.ResidualSemialgebraic

private def trialMatrixOperator {F Y : Finset Index} (U : Index → Index → ℂ) :
    EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ F :=
  (Matrix.toEuclideanLin (Matrix.of (fun j : F => fun n : Y => U j.1 n.1))).toContinuousLinearMap

private theorem trialMatrixOperator_apply {F Y : Finset Index} (U : Index → Index → ℂ)
    (x : EuclideanSpace ℂ Y) (j : F) : trialMatrixOperator U x j = ∑ n : Y, U j.1 n.1 * x n := rfl

/-- The rowwise polynomial encoding uses the exact finite operator with
all outgoing rows from the ambient Fourier residual. -/
theorem finiteResidualOperator_eq_finiteSectionResidual (A : TrigTensor) (q : Phase) (s : ℝ)
    (F Y : Finset Index) (U : Index → Index → ℂ) :
    finiteResidualOperator A q s F Y (A.residualRows Y F) U =
      A.finiteSectionResidual q s F Y (trialMatrixOperator U) := by
  classical
  ext x : 1
  ext m
  rw [finiteResidualOperator_apply, A.finiteSectionResidual_entrywise]
  have hobs := fourierObservationInclusion_entrywise Y x m.1
  rw [fourierObservationInclusion_apply] at hobs
  rw [hobs]
  let C (j : Index) := A.normalizedEntry q m.1 j - (if m.1 = j then (s : ℂ) else 0)
  change (∑ n : Y, ((∑ j ∈ F, C j * U j n.1) - (if m.1 = n.1 then 1 else 0)) * x n) =
    (∑ j : F, C j.1 * trialMatrixOperator U x j) - ∑ n : Y, (if m.1 = n.1 then 1 else 0) * x n
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_mul, trialMatrixOperator_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_coe_sort F (fun j => ∑ n : Y, C j * (U j n.1 * x n))]
  simp only [mul_assoc]

private theorem finiteResidualOperator_norm_le_frobenius (A : TrigTensor) (q : Phase) (s : ℝ)
    (F Y T : Finset Index) (U : Index → Index → ℂ) :
    ‖finiteResidualOperator A q s F Y T U‖ ≤
      Real.sqrt (∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q s F U m n‖^2) := by
  let R := finiteResidualOperator A q s F Y T U
  let D (m n : Index) := A.residual q s F U m n
  let S := ∑ n ∈ Y, ∑ m ∈ T, ‖D m n‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ‖R‖ ≤ Real.sqrt S
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq (R x)]
  have hrow (m : T) : ‖R x m‖ ≤ (Real.sqrt (∑ n : Y, ‖D m.1 n.1‖^2)) * ‖x‖ := by
    rw [finiteResidualOperator_apply]
    calc
      _ ≤ ∑ n : Y, ‖D m.1 n.1 * x n‖ := norm_sum_le _ _
      _ = ∑ n : Y, ‖D m.1 n.1‖ * ‖x n‖ := by simp only [norm_mul]
      _ ≤ _ := by
        rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq x]
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have htotal : (∑ m : T, ∑ n : Y, ‖D m.1 n.1‖^2) = S := by
    rw [Finset.sum_comm, Finset.sum_coe_sort Y (fun n => ∑ m : T, ‖D m.1 n‖^2)]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_coe_sort T (fun m => ‖D m n‖^2)
  calc
    _ ≤ ∑ m : T, (∑ n : Y, ‖D m.1 n.1‖^2) * ‖x‖^2 := by
      apply Finset.sum_le_sum
      intro m _
      have h := (sq_le_sq₀ (norm_nonneg (R x m))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr (hrow m)
      rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    _ = _ := by rw [← Finset.sum_mul,htotal]

private theorem finiteResidualOperator_trialFromParts (A : TrigTensor) (q : Phase) (s : ℝ)
    (F Y T : Finset Index) (U : Index → Index → ℂ) :
    finiteResidualOperator A q s F Y T (trialFromParts (fun (j : F) (n : Y) => (U j.1 n.1).re)
      (fun j n => (U j.1 n.1).im)) = finiteResidualOperator A q s F Y T U := by
  ext x : 1
  ext m
  rw [finiteResidualOperator_apply,finiteResidualOperator_apply]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  unfold TrigTensor.residual
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [trialFromParts,hj,n.2]

private theorem compact_uniform_residual (A : TrigTensor) (a : ℝ) (P : ℕ) (W : Set ℝ) {η : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hell : RealElliptic A.field a) (hW : IsCompact W)
    (homit : NoFlatOn A.field ((fun s : ℝ => 4*Real.pi^2*s) '' W)) :
    ∃ J₀ ≥ P, ∀ J ≥ J₀, ∀ s ∈ W, ∃ (q : Phase) (U : Index → Index → ℂ),
      (∀ i, |q i| ≤ 1/2) ∧
        (∑ n ∈ modeCube P, ∑ m ∈ A.residualRows (modeCube P) (modeCube J),
          ‖A.residual q s (modeCube J) U m n‖^2) < η := by
  classical
  have hp (s : W) : ∃ (q : Phase) (F : Finset Index) (U : Index → Index → ℂ),
      (∀ i, |q i| ≤ 1/2) ∧ (∑ n ∈ modeCube P, ∑ m ∈ A.residualRows (modeCube P) F,
        ‖A.residual q s F U m n‖^2) < η := by
    obtain ⟨k,hk⟩ := homit _ ⟨s.1,s.2,rfl⟩
    obtain ⟨q,hq,he⟩ := exists_zone_representative A k (4 * Real.pi ^ 2 * s.1)
    have hd := A.denseRange_trialAction_of_omitted q s.1 a ha hell hq (fun h => hk (he.mp h))
    obtain ⟨F,U,hU⟩ := A.exists_residual_lt_of_denseRange q s.1 hd (modeCube P) hη
    exact ⟨q,F,U,hq,hU _⟩
  choose q F U hq hpass using hp
  let O (x : W) : Set ℝ := {s | (∑ n ∈ modeCube P, ∑ m ∈ A.residualRows (modeCube P) (F x),
    ‖A.residual (q x) s (F x) (U x) m n‖^2) < η}
  have hO (x : W) : IsOpen (O x) := by
    apply isOpen_lt _ continuous_const
    exact continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun m _ =>
      ((A.continuous_residual_phase_energy (F x) (U x) m n).comp
        (continuous_const.prodMk continuous_id)).norm.pow 2
  obtain ⟨D,hD⟩ := hW.elim_finite_subcover O hO (fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hpass ⟨s,hs⟩⟩)
  obtain ⟨L,hL⟩ := exists_eventual_subset_modeCube (D.biUnion F)
  refine ⟨max P L,le_max_left _ _,?_⟩
  intro J hJ s hs
  obtain ⟨x,hx,ht⟩ := Set.mem_iUnion₂.mp (hD hs)
  have hF : F x ⊆ modeCube J := fun j hj =>
    hL J ((le_max_right P L).trans hJ) (Finset.mem_biUnion.mpr ⟨x,hx,hj⟩)
  refine ⟨q x,fun j n => if j ∈ F x then U x j n else 0,hq x,?_⟩
  rw [A.residual_frobeniusSq_zeroExtend (q x) s P (F x) (modeCube J) hF (U x)]
  exact ht

/-- The exact operator-norm sentences with the fixed Class 576 threshold
hold eventually in the trial cutoff precisely on no-flat-band windows. -/
theorem noFlatOn_iff_exists_operatorWindowFormula {K : Type*} [CommRing K]
    (μ : K →+* ℝ) (A : TrigTensor) (cR cI : CoefficientTable K)
    (hR : ∀ g i j, μ (cR g i j) = (A.coefficient g i j).re)
    (hI : ∀ g i j, μ (cI g i j) = (A.coefficient g i j).im)
    (a B : ℝ) (P : ℕ) (η lo hi : K) (hη : 0 < μ η)
    (hmass : μ η = 1-B/(a*((P : ℝ)+1/2)^2)) (hcap : μ hi ≤ B)
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    NoFlatOn A.field ((fun s : ℝ => 4*Real.pi^2*s) '' Icc (μ lo) (μ hi)) ↔
      ∃ J₀ ≥ P, ∀ J ≥ J₀, operatorWindowFormula (F := modeCube J) (Y := modeCube P) μ cR cI η lo hi
        (A.residualRows (modeCube P) (modeCube J)) := by
  constructor
  · intro h
    obtain ⟨J₀,hJ₀,hU⟩ := compact_uniform_residual A a P (Icc (μ lo) (μ hi)) hη ha hell isCompact_Icc h
    refine ⟨J₀,hJ₀,fun J hJ => (operatorWindowFormula_iff (F := modeCube J) (Y := modeCube P)
      μ A cR cI hR hI η lo hi hη _).mpr ?_⟩
    intro s hs
    obtain ⟨q,U,hq,hpass⟩ := hU J hJ s hs
    refine ⟨q,fun j n => (U j.1 n.1).re,fun j n => (U j.1 n.1).im,hq,?_⟩
    rw [finiteResidualOperator_trialFromParts]
    exact (finiteResidualOperator_norm_le_frobenius A q s _ _ _ U).trans_lt
      ((Real.sqrt_lt_sqrt_iff_of_pos hη).mpr hpass)
  · rintro ⟨J₀,_,h⟩ _ ⟨s,hs,rfl⟩
    have hp := (operatorWindowFormula_iff (F := modeCube J₀) (Y := modeCube P)
      μ A cR cI hR hI η lo hi hη _).mp (h J₀ le_rfl)
    obtain ⟨q,uR,uI,hq,hpass⟩ := hp s hs
    rw [finiteResidualOperator_eq_finiteSectionResidual,hmass] at hpass
    exact ⟨physicalPhase q,A.omitted_of_finiteSectionResidual_opNorm_lt q s a B P (modeCube J₀)
      ha hell hq (hs.2.trans hcap) _ hpass⟩

end PeriodicAcoustic.ResidualSemialgebraic
