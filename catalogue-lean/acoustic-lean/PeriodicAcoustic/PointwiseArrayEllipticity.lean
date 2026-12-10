import PeriodicAcoustic.FiniteCoefficientArrays

/-! For continuous torus coefficients the open region of uniformly elliptic
arrays is exactly the pointwise positive-definite region. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace PeriodicAcoustic

def positiveField (A : Field) : Prop := ∀ x (w : Phase), w ≠ 0 →
  0 < ∑ i,∑ j,A x i j*(w i*w j)

private theorem unitVector_nonzero (w : Phase) (h : ‖w‖=1) : w≠0 :=
  fun he => by simp [he] at h

theorem positiveField_iff_uniform {A : Field} (hA : ∀ i j, Continuous (fun x => A x i j)) :
    positiveField A ↔ ∃ a > 0, RealElliptic A a := by
  constructor
  · intro hp
    let K := (univ : Set Cell) ×ˢ Metric.sphere (0:Phase) 1
    let Q := fun p : Cell × Phase => ∑ i,∑ j,A p.1 i j*(p.2 i*p.2 j)
    have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
    have hN : K.Nonempty := by
      refine ⟨(0, fun _ => 1),mem_univ _,?_⟩
      simp
    have hcont : Continuous Q := by
      dsimp only [Q]
      fun_prop (disch := exact hA _ _)
    obtain ⟨p,hpK,hmin⟩ := hK.exists_isMinOn hN hcont.continuousOn
    have hunit : ‖p.2‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hpK.2
    have ha : 0 < Q p := hp p.1 p.2 (unitVector_nonzero _ hunit)
    refine ⟨Q p/3,by positivity,fun x w => ?_⟩
    by_cases hw : w=0
    · simp [hw]
    have hn := norm_pos_iff.mpr hw
    let v := ‖w‖⁻¹ • w
    have hv : (x,v) ∈ K := ⟨mem_univ _,by
      simp [v,norm_smul,hn.ne']⟩
    have he : Q p ≤ Q (x,v) := hmin hv
    have hq : Q (x,v) = ‖w‖⁻¹ ^ 2 * Q (x,w) := by
      simp only [Q,v,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hq] at he
    have hstop : Q p * ‖w‖^2 ≤ Q (x,w) := by
      calc
        _ ≤ (‖w‖⁻¹ ^ 2 * Q (x,w)) * ‖w‖^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
        _ = _ := by field_simp
    have hwq : ∑ i,w i^2 ≤ 3*‖w‖^2 := calc
      _ ≤ ∑ _i : Fin 3,‖w‖^2 := Finset.sum_le_sum fun i _ => by
        simpa [Real.norm_eq_abs] using (sq_le_sq₀ (norm_nonneg (w i)) (norm_nonneg w)).mpr (norm_le_pi_norm w i)
      _ = _ := by simp
    change Q p/3*(∑ i,w i^2) ≤ Q (x,w)
    exact (mul_le_mul_of_nonneg_left hwq (by positivity : 0 ≤ Q p / 3)).trans (by linarith only [hstop])
  · rintro ⟨a,ha,hell⟩ x w hw
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h; exact hw (funext fun i => h i)
    have hs : 0 < ∑ j,w j^2 := (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
    exact (mul_pos ha hs).trans_le (hell x w)

theorem positiveCoefficientSet_isOpen {ι : Type*} [Fintype ι] (C : Field) (B : ι → Field)
    (hC : ∀ i j, Continuous (fun x => C x i j))
    (hB : ∀ l i j, Continuous (fun x => B l x i j)) :
    IsOpen {v : ι → ℝ | positiveField (coefficientField C B v)} := by
  have he : {v : ι→ℝ | positiveField (coefficientField C B v)} = admissibleCoefficientSet C B := by
    ext v
    apply positiveField_iff_uniform
    intro i j
    unfold coefficientField coefficientDirection
    fun_prop (disch := first | exact hC _ _ | exact hB _ _ _)
  rw [he]
  exact admissibleCoefficientSet_isOpen C B hB

end PeriodicAcoustic
