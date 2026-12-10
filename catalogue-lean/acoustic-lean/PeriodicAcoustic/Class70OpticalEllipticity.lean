import PeriodicAcoustic.Class70IndependentOpticalPerturbedGauge
import PeriodicAcoustic.Class70StretchedEllipticity

/-! The normalized fixed-scale reference has a real ellipticity floor
independent of winding. A small principal error retains half the floor. -/

noncomputable section

open UnitAddTorus Matrix Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem exists_realElliptic_independentOpticalReference
    (b u : Fin 2 → UnitAddCircle → ℝ)
    (hb : ∀ j, Continuous (b j)) (hu : ∀ j, Continuous (fun t : ℝ => u j t))
    (hbPos : ∀ j t, 0 < b j t) (huPos : ∀ j t, 0 < u j t) :
    ∃ a > 0, ∀ N, RealElliptic (independentOpticalReference b u N) a := by
  have hL (j : Fin 2) : 0 < independentOpticalLength u j :=
    opticalLength_pos _ _ (hu j) continuous_const (fun t => huPos j t) (fun _ => zero_lt_one)
  have hMin (j : Fin 2) : ∃ m > 0, ∀ t, m ≤ b j t := by
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn
      (univ_nonempty : (univ : Set UnitAddCircle).Nonempty) (hb j).continuousOn
    exact ⟨b j t,hbPos j t,fun s => ht (mem_univ s)⟩
  choose m hm hB using hMin
  let a := min 1 (min (m 0/(independentOpticalLength u 0)^2)
    (m 1/(independentOpticalLength u 1)^2))
  have ha : 0 < a := lt_min zero_lt_one
    (lt_min (div_pos (hm 0) (sq_pos_of_pos (hL 0))) (div_pos (hm 1) (sq_pos_of_pos (hL 1))))
  refine ⟨a,ha,fun N x z => ?_⟩
  let d : Fin 3 → ℝ := Fin.cases 1
    (fun j => b j (N • x 0)/(independentOpticalLength u j)^2)
  have hMin' (j : Fin 2) : a ≤ m j/(independentOpticalLength u j)^2 := by
    fin_cases j
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hd (i : Fin 3) : a ≤ d i := by
    refine Fin.cases (min_le_left _ _) (fun j => ?_) i
    exact (hMin' j).trans (div_le_div_of_nonneg_right (hB j _) (sq_nonneg _))
  have hSum (i : Fin 3) : ∑ j, Matrix.diagonal d i j*(z i*z j) = d i*z i^2 := by
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq,pow_two]
    · intro j _ hij
      simp only [Matrix.diagonal_apply_ne _ hij.symm,zero_mul]
    · simp
  change a*(∑ i, z i^2) ≤ ∑ i, ∑ j, Matrix.diagonal d i j*(z i*z j)
  simp only [hSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

theorem realElliptic_perturbedOpticalReference_of_entry_bound
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    {C : ∀ j, AxialOpticalChart (independentOpticalJacobian u j)}
    (D : AngularOpticalDisplacement C) (R : Field) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 ≤ ε) (hSmall : ε ≤ a/6)
    (hRef : RealElliptic (independentOpticalReference b u N) a)
    (hR : ∀ x i j, |normalizedAngularPrincipalError D α R x i j| ≤ ε) :
    RealElliptic (perturbedOpticalReference D α b u N R) (a/2) := by
  have hMargin : a/2 ≤ a-3*ε := by linarith only [hSmall]
  have h := realElliptic_stretchedTensorField_of_entry_bound
    (independentOpticalReference b u N) (normalizedAngularPrincipalError D α R) 1 a ε
    zero_le_one le_rfl hε ((by positivity : 0 ≤ a/2).trans hMargin) hRef hR
  have hStretch : transverseStretch 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    unfold transverseStretch
    apply congrArg Matrix.diagonal
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  intro x z
  have hMass : 0 ≤ ∑ i, z i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h' := h x z
  simp only [stretchedTensorField,hStretch,one_mul,mul_one,Matrix.of_apply,one_pow] at h'
  exact (mul_le_mul_of_nonneg_right hMargin hMass).trans h'

end PeriodicAcoustic.Class70
