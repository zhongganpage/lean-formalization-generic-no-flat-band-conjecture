import PeriodicAcoustic.ResidualPolynomialTest
import PeriodicAcoustic.ResidualPolynomialLocalization

/-! Flatness is equivalent to nonnegativity of every finite polynomial
residual section. A fixed strict trial at one omitted phase suffices for
the converse after scalar polynomial localization. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic

/-- A nonflat energy has a single finite degree with a strict negative
direction. The physical trial is chosen before localizing in phase. -/
theorem TrigTensor.exists_negative_residualPolynomialForm_of_nonflat
    (A : TrigTensor) (s a B : ℝ) (K : ℕ)
    (ha : 0 < a) (hell : RealElliptic A.field a)
    (hreserve : 0 < polynomialMassReserve a B K)
    (hO : ¬ Flat A.field (4*Real.pi^2*s)) :
    ∃ D ≥ K, ∃ (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial),
      p.totalDegree ≤ D ∧ (∀ j ∈ modeCube D, ∀ n ∈ modeCube K, (v j n).totalDegree ≤ D) ∧
      A.residualPolynomialForm s (polynomialMassReserve a B K) K D p v < 0 := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp hO
  obtain ⟨q,hq,hzone⟩ := exists_zone_representative A k (4*Real.pi^2*s)
  have hqO : ¬ Present A.field (physicalPhase q) (4*Real.pi^2*s) := fun h => hk (hzone.mp h)
  have hden := A.denseRange_trialAction_of_omitted q s a ha hell hq hqO
  let η := polynomialMassReserve a B K
  obtain ⟨J,hJK,U,hU⟩ := A.exists_eventual_cube_residual_lt_of_denseRange q s hden (modeCube K) K hreserve
  let F := modeCube J
  let g (x : Phase) := A.residualFrobeniusSq x s K F U - η
  have hneg : g q < 0 := sub_neg.mpr (hU J le_rfl (A.residualRows (modeCube K) F))
  have hq' : q ∈ closure (interior residualPhaseCube) :=
    residualPhaseCube_subset_closure_interior ((mem_residualPhaseCube q).mpr hq)
  obtain ⟨p,hpol⟩ := exists_phasePolynomial_weighted_integral_neg volume residualPhaseCube_isCompact
    ((A.continuous_residualFrobeniusSq s K F U).sub continuous_const).continuousOn hq' hneg
  let P : ResidualPhasePolynomial := MvPolynomial.map Complex.ofRealHom p
  have hP (x : Phase) : phasePolynomialEval x P = (MvPolynomial.eval x p : ℂ) := by
    unfold phasePolynomialEval P
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp Complex.ofRealHom x p).symm
  obtain ⟨J₀,hJ₀⟩ := exists_eventual_subset_modeCube F
  let D := max (max K J₀) P.totalDegree
  have hD : K ≤ D := (le_max_left K J₀).trans (le_max_left _ _)
  have hFD : F ⊆ modeCube D := hJ₀ D ((le_max_right K J₀).trans (le_max_left _ _))
  let U' (j n : Index) := if j ∈ F then U j n else 0
  let V (j n : Index) : ResidualPhasePolynomial := P * MvPolynomial.C (U' j n)
  have hdeg : P.totalDegree ≤ D := le_max_right _ _
  have hVdeg (j n : Index) : (V j n).totalDegree ≤ D := by
    unfold V
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa only [MvPolynomial.totalDegree_C,add_zero] using hdeg)
  have hv (x : Phase) (j n : Index) : phasePolynomialEval x (V j n) = phasePolynomialEval x P * U' j n := by
    simp [phasePolynomialEval,V]
  have hident (x : Phase) :
      A.residualPolynomialIntegrand s η K (modeCube D) P V x = (MvPolynomial.eval x p)^2 * g x := by
    rw [A.residualPolynomialIntegrand_scaled s η K (modeCube D) P V x U' (fun j _ n _ => hv x j n),hP]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold g TrigTensor.residualFrobeniusSq
    rw [show (∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) (modeCube D),
      ‖A.residual x s (modeCube D) U' m n‖^2) =
      ∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) F, ‖A.residual x s F U m n‖^2
      from A.residual_frobeniusSq_zeroExtend x s K F (modeCube D) hFD U]
  refine ⟨D,hD,P,V,hdeg,fun j _ n _ => hVdeg j n,?_⟩
  change (∫ x in residualPhaseCube, A.residualPolynomialIntegrand s η K (modeCube D) P V x) < 0
  exact (integral_congr_ae (ae_of_all (volume.restrict residualPhaseCube) hident)).trans_lt hpol

theorem TrigTensor.flat_iff_residualPolynomialPSD_all
    (A : TrigTensor) (s a B : ℝ) (K : ℕ) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hsB : s ≤ B) (hreserve : 0 < polynomialMassReserve a B K) :
    Flat A.field (4*Real.pi^2*s) ↔
      ∀ D ≥ K, A.residualPolynomialPSD s (polynomialMassReserve a B K) K D := by
  constructor
  · intro h D _ p v _ _
    exact A.residualPolynomialForm_nonneg_of_flat s a B K D ha hell hsB h p v
  · intro h
    by_contra hflat
    obtain ⟨D,hKD,p,v,hp,hv,hn⟩ := A.exists_negative_residualPolynomialForm_of_nonflat s a B K ha hell hreserve hflat
    exact (not_lt_of_ge (h D hKD p v hp hv)) hn

end PeriodicAcoustic
