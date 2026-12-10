import PeriodicAcoustic.Class49
import PeriodicAcoustic.RelativeOperatorNormOrder

/-! Class 57 for the literal Class 49 tensor. Its reference energy window
is an explicit hypothesis, so the existing benchmark certificate can be
used without changing its verification status. -/

noncomputable section

open Set UnitAddTorus
open scoped Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class49

/-- The upper endpoint (20.70π²) of the Class 57 energy window. -/
def relativeNeighborhoodEnergy : ℝ := (207/10) * Real.pi^2

/-- A single finite panel works for all bounded symmetric perturbations
whose relative size is less than the Class 57 gap threshold. -/
theorem exists_relativeNeighborhood_panel
    (hbase : NoFlatOn tensor.field (Icc 0 relativeNeighborhoodEnergy)) :
    ∃ (P : Finset Phase) (gap : ℝ), 0 < gap ∧
      (∀ E ∈ Icc 0 relativeNeighborhoodEnergy, ∃ k ∈ P,
        gap ≤ Metric.infDist E
          (realOperatorSpectrum (realFibreOperator tensor.field tensor.boundedField
            (1/50) (by norm_num) elliptic k))) ∧
      ∀ (B : Field) (_ : BoundedField B) (_ : ∀ x i j, B x i j = B x j i)
        (d : ℝ), 0 ≤ d → 50*d < gap/(relativeNeighborhoodEnergy+gap) →
        (∀ x, coefficientDifferenceOpNorm tensor.field B x ≤ d) →
        ∀ E ∈ Icc 0 relativeNeighborhoodEnergy, ∃ k ∈ P, ¬ Present B k E := by
  obtain ⟨P,gap,hgap,hP,hnear⟩ := exists_same_panel_of_operatorNorm_perturbation
    tensor.field tensor.boundedField tensor.field_symmetric (1/50) (by norm_num) elliptic
    relativeNeighborhoodEnergy hbase
  refine ⟨P,gap,hgap,hP,fun B hB hsym d hd hsize hbound => ?_⟩
  have hsmall : d < (1/50 : ℝ)*(gap/(relativeNeighborhoodEnergy+gap)) := by
    linarith only [hsize]
  exact hnear B hB hsym d hd hsmall hbound

/-- The all-energy base reference supplies the hypothesis needed by the
bounded Class 57 neighborhood theorem. -/
theorem relativeNeighborhood_baseWindow_of_allEnergy (hbase : NoFlatOn tensor.field univ) :
    NoFlatOn tensor.field (Icc 0 relativeNeighborhoodEnergy) :=
  fun E _ => hbase E (mem_univ E)

/-- Add a cosine in the ((t+y₁+y₂)) frequency to the (y₁,y₁) entry. -/
def transverseCosineTensor (ε : ℝ) : TrigTensor where
  frequencies := tensor.frequencies
  background := tensor.background
  amplitude q i j := tensor.amplitude q i j +
    if q = g 1 1 1 ∧ i = 1 ∧ j = 1 then ((ε/2 : ℝ) : ℂ) else 0
  background_symm := tensor.background_symm
  amplitude_symm q hq i j := by
    rw [tensor.amplitude_symm q hq i j]
    by_cases h : q = g 1 1 1 ∧ i = 1 ∧ j = 1
    · simp [h.1,h.2.1,h.2.2]
    · have h' : ¬ (q = g 1 1 1 ∧ j = 1 ∧ i = 1) := fun hh =>
        h ⟨hh.1,hh.2.2,hh.2.1⟩
      simp only [ite_eq_right h,ite_eq_right h']

private theorem transverseCosineFrequency_mem : g 1 1 1 ∈ tensor.frequencies := by
  change g 1 1 1 ∈ frequencies
  unfold frequencies
  exact Finset.mem_map.mpr ⟨5,Finset.mem_univ _,rfl⟩

/-- The perturbation has exactly the stipulated real-space entry. -/
theorem transverseCosineTensor_field (ε : ℝ) (x : Cell) (i j : Fin 3) :
    (transverseCosineTensor ε).field x i j =
      tensor.field x i j + if i = 1 ∧ j = 1 then ε*cosine (g 1 1 1) x else 0 := by
  by_cases hij : i = 1 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := hij
    have hadd : (∑ q ∈ tensor.frequencies,
        2 * ((if q = g 1 1 1 then ((ε/2 : ℝ) : ℂ) else 0) * mFourier q x).re) =
        ε*cosine (g 1 1 1) x := by
      rw [Finset.sum_eq_single_of_mem (g 1 1 1) transverseCosineFrequency_mem]
      · simp only [ite_true,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,cosine]
        ring
      · intro q _ hq
        simp [hq]
    simp only [TrigTensor.field,transverseCosineTensor,and_self,and_true,ite_true,
      add_mul,Complex.add_re,mul_add,Finset.sum_add_distrib,hadd]
    abel
  · simp only [TrigTensor.field,transverseCosineTensor,hij,and_false,ite_false,add_zero]

/-- The pointwise Euclidean matrix norm is exactly the absolute value of
the added entry. -/
theorem transverseCosineTensor_opNorm (ε : ℝ) (x : Cell) :
    coefficientDifferenceOpNorm tensor.field (transverseCosineTensor ε).field x =
      |ε*cosine (g 1 1 1) x| := by
  let v : Fin 3 → ℝ := fun i => if i = 1 then ε*cosine (g 1 1 1) x else 0
  have hmat : (fun i j => (transverseCosineTensor ε).field x i j - tensor.field x i j :
      Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal v := by
    ext i j
    rw [transverseCosineTensor_field]
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · simp [hi,hj,v]
    · simp [hi,hj,Ne.symm hj,v]
    · simp [hj,hi,v]
    · by_cases h : i = j <;> simp [hi,hj,h,v]
  unfold coefficientDifferenceOpNorm
  rw [hmat,Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    by_cases hi : i = 1
    · simp [v,hi,Real.norm_eq_abs]
    · simpa only [v,hi,ite_false,norm_zero] using abs_nonneg (ε*cosine (g 1 1 1) x)
  · simpa [v,Real.norm_eq_abs] using norm_le_pi_norm v 1

theorem transverseCosineTensor_opNorm_le (ε : ℝ) (x : Cell) :
    coefficientDifferenceOpNorm tensor.field (transverseCosineTensor ε).field x ≤ |ε| := by
  rw [transverseCosineTensor_opNorm,abs_mul]
  have hchar : |cosine (g 1 1 1) x| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    exact ((mFourier (g 1 1 1)).norm_coe_le_norm x).trans_eq
      (mFourier_norm (n := g 1 1 1))
  exact mul_le_of_le_one_right (abs_nonneg ε) hchar

private theorem transverseCosine_at_zero : cosine (g 1 1 1) (0 : Cell) = 1 := by
  simp only [cosine,mFourier,ContinuousMap.coe_mk,Pi.zero_apply,fourier_eval_zero,
    Finset.prod_const_one,Complex.one_re]

/-- The upper bound on the uniform coefficient change is attained at zero. -/
theorem transverseCosineTensor_opNorm_zero (ε : ℝ) :
    coefficientDifferenceOpNorm tensor.field (transverseCosineTensor ε).field 0 = |ε| := by
  rw [transverseCosineTensor_opNorm,transverseCosine_at_zero,mul_one]

theorem transverseCosineTensor_ne_base {ε : ℝ} (hε : ε ≠ 0) :
    (transverseCosineTensor ε).field ≠ tensor.field := by
  intro h
  have he := congrFun (congrFun (congrFun h (0 : Cell)) 1) 1
  rw [transverseCosineTensor_field] at he
  simp only [and_self,ite_true,transverseCosine_at_zero,mul_one] at he
  exact hε (by linarith)

/-- The explicitly perturbed finite Fourier tensors have no flat band on
the entire Class 57 window for all sufficiently small amplitudes. -/
theorem exists_transverseCosineTensor_noFlat_neighborhood
    (hbase : NoFlatOn tensor.field (Icc 0 relativeNeighborhoodEnergy)) :
    ∃ r > 0, ∀ ε : ℝ, |ε| < r →
      NoFlatOn (transverseCosineTensor ε).field (Icc 0 relativeNeighborhoodEnergy) := by
  obtain ⟨P,gap,hgap,_,hn⟩ := exists_relativeNeighborhood_panel hbase
  have hM : 0 < relativeNeighborhoodEnergy := by
    unfold relativeNeighborhoodEnergy
    positivity
  refine ⟨gap/(relativeNeighborhoodEnergy+gap)/50,by positivity,fun ε hε E hE => ?_⟩
  have he : 50*|ε| < gap/(relativeNeighborhoodEnergy+gap) := by linarith only [hε]
  obtain ⟨k,_,hk⟩ := hn (transverseCosineTensor ε).field (transverseCosineTensor ε).boundedField
    (transverseCosineTensor ε).field_symmetric |ε| (abs_nonneg _) he
    (transverseCosineTensor_opNorm_le ε) E hE
  exact ⟨k,hk⟩

end PeriodicAcoustic.Class49
