import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import PeriodicAcoustic.ResidualTruncationBoundary

/-! Convert a quadratic prefactor times an exponential Fourier tail into
the logarithmic dependence on the inverse gap in Class 576. -/

namespace PeriodicAcoustic

private theorem quadratic_le_half_exponential {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    (1+x)^2 ≤ (8*Real.exp (ε/2)/ε^2)*Real.exp (ε*x/2) := by
  have hpow := Real.pow_div_factorial_le_exp (x := ε*(1+x)/2) (by positivity) 2
  norm_num at hpow
  have hnum : ε^2*(1+x)^2 ≤ 8*Real.exp (ε*(1+x)/2) := by nlinarith only [hpow]
  have hexp : Real.exp (ε*(1+x)/2) = Real.exp (ε/2)*Real.exp (ε*x/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hnum
  have hquot := (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by
    simpa only [mul_comm (ε^2), mul_assoc] using hnum :
    (1+x)^2*ε^2 ≤ (8*Real.exp (ε/2))*Real.exp (ε*x/2))
  simpa only [div_mul_eq_mul_div] using hquot

/-- An integer cutoff with logarithmic dependence on the upper bound
`M` for the inverse gap. The constant depends only on the exponential
rate, its quadratic prefactor and the desired tolerance. Applications
take `K` to include the inner radius and the largest Fourier hop. -/
theorem exists_logarithmic_exponential_cutoff {ε C δ : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ C' > 0, ∀ (K M : ℝ), 0 ≤ K → 0 ≤ M → ∃ J : ℕ,
      K ≤ (J : ℝ) ∧ (J : ℝ) ≤ C'*(1+K+Real.log (2+M)) ∧
        C*(1+(J : ℝ))^2*(1+M)*Real.exp (-ε*((J : ℝ)-K)) < δ := by
  let P := 8*Real.exp (ε/2)/ε^2
  have hP : 0 < P := by dsimp [P]; positivity
  let t := 2/ε
  have ht : 0 < t := by dsimp [t]; positivity
  let Q := 1+C*P/δ
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (div_nonneg (mul_nonneg hC hP.le) hδ.le)
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  let C' := 3+t*(1+Real.log Q)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C',hC',fun K M hK hM => ?_⟩
  let L := Real.log (2+M)
  have hM₂ : 0 < 2+M := by linarith only [hM]
  have hL : 0 ≤ L := Real.log_nonneg (by linarith only [hM])
  let T := 2*K+t*(Real.log Q+L)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let J := ⌈T⌉₊
  have hJ : T ≤ (J : ℝ) := Nat.le_ceil T
  have hJK : K ≤ (J : ℝ) := by
    have hterm : 0 ≤ t*(Real.log Q+L) := by positivity
    exact (show K ≤ T by dsimp [T]; linarith only [hterm,hK]).trans hJ
  have hJ_upper : (J : ℝ) ≤ C'*(1+K+L) := by
    refine (Nat.ceil_lt_add_one hT).le.trans ?_
    dsimp [T,C']
    nlinarith only [hK,hL,ht.le,mul_nonneg ht.le hK,mul_nonneg hlogQ hK,
      mul_nonneg hlogQ hL,mul_nonneg ht.le (mul_nonneg hlogQ hK),
      mul_nonneg ht.le (mul_nonneg hlogQ hL)]
  refine ⟨J,hJK,hJ_upper,?_⟩
  have heq : ε*t/2 = 1 := by dsimp [t]; field_simp
  have hsum : ε*K-ε*(J : ℝ)/2 ≤ -(Real.log Q+L) := by
    have h := mul_le_mul_of_nonneg_left hJ (show 0 ≤ ε/2 by positivity)
    have hT' : (ε/2)*T = ε*K+(Real.log Q+L) := by
      dsimp [T]
      calc
        _ = ε*K+(ε*t/2)*(Real.log Q+L) := by ring
        _ = _ := by rw [heq,one_mul]
    rw [hT'] at h
    linarith only [h]
  have hQδ : C*P ≤ δ*Q := by
    dsimp [Q]
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']
    linarith only [hδ.le]
  have hInv : Real.exp (-(Real.log Q+L)) = (Q*(2+M))⁻¹ := by
    rw [Real.exp_neg,Real.exp_add,Real.exp_log hQ₀, show Real.exp L = 2+M from Real.exp_log hM₂]
  calc
    _ ≤ C*(P*Real.exp (ε*(J : ℝ)/2))*(1+M)*Real.exp (-ε*((J : ℝ)-K)) := by
      gcongr
      exact quadratic_le_half_exponential hε (Nat.cast_nonneg J)
    _ = C*P*(1+M)*Real.exp (ε*K-ε*(J : ℝ)/2) := by
      rw [show ε*K-ε*(J : ℝ)/2 = ε*(J : ℝ)/2 + (-ε*((J : ℝ)-K)) by ring,Real.exp_add]
      ring
    _ ≤ C*P*(1+M)*Real.exp (-(Real.log Q+L)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (by positivity)
    _ ≤ δ*Q*(1+M)*(Q*(2+M))⁻¹ := by
      rw [hInv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQδ (by positivity))
        (inv_nonneg.mpr (mul_nonneg hQ₀.le hM₂.le))
    _ < δ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (mul_pos hQ₀ hM₂)]
      nlinarith only [mul_pos hδ hQ₀]

/-- The verified commutator bound has a cutoff of the claimed size.
This selects the sizes from the tail estimate. Application to the
physical resolvent requires its weighted norm estimate. -/
theorem TrigTensor.exists_logarithmic_commutator_cutoff (A : TrigTensor) {a ε δ : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C > 0, ∀ B M : ℝ, 0 ≤ B → 0 ≤ M → ∃ K J : ℕ,
      K ≤ J ∧ 2*B+2 ≤ (a/2)*((K : ℝ)+1/2)^2 ∧
      (J : ℝ) ≤ C*(1+Real.sqrt B+Real.log (2+M)) ∧
      (A.modeCubeCommutatorBound J * Real.exp (-ε*((J : ℝ)-A.fourierHopRadiusBound-K)))^2 *
        (2*(1+M))^2 < δ^2 := by
  let r := A.fourierHopRadiusBound
  have hr : 0 ≤ r := A.fourierHopRadiusBound_nonneg
  let S := ∑ h ∈ A.outgoing 0, A.fourierCoefficientEntrySum h
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C₀ := 8*(1+r)^2*S
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨C,hC,hcutoff⟩ := exists_logarithmic_exponential_cutoff hε hC₀ hδ
  let c := Real.sqrt (4/a)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2 = 4/a := Real.sq_sqrt (div_nonneg (by norm_num) ha.le)
  let C' := C*(2+c+r)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C',hC',fun B M hB hM => ?_⟩
  let x := c*(1+Real.sqrt B)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  let K := ⌈x⌉₊
  have hK := Nat.le_ceil x
  have hsq : 1+B ≤ (1+Real.sqrt B)^2 := by
    nlinarith only [Real.sq_sqrt hB, Real.sqrt_nonneg B]
  have hlow : 2*B+2 ≤ (a/2)*((K : ℝ)+1/2)^2 := by
    have hcx : x ≤ (K : ℝ)+1/2 := hK.trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (a/2)*c^2 by positivity)
    have hco : (a/2)*c^2 = 2 := by
      rw [hc2]
      field_simp
      norm_num
    rw [hco] at hmul
    have hrewrite : (a/2)*x^2 = 2*(1+Real.sqrt B)^2 := by
      dsimp [x]
      calc
        _ = ((a/2)*c^2)*(1+Real.sqrt B)^2 := by ring
        _ = _ := by rw [hco]
    rw [← hrewrite] at hmul
    exact (by linarith only [hmul] : 2*B+2 ≤ (a/2)*x^2).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx (hx.trans hcx)).mpr hcx) (by positivity))
  obtain ⟨J,hJK,hJmax,hsmall⟩ := hcutoff ((K : ℝ)+r) M (by positivity) hM
  have hKJ : K ≤ J := by exact_mod_cast (le_add_of_nonneg_right hr).trans hJK
  have hsize : 1+((K : ℝ)+r)+Real.log (2+M) ≤ (2+c+r)*(1+Real.sqrt B+Real.log (2+M)) := by
    have Kupper : (K : ℝ) ≤ c*(1+Real.sqrt B)+1 := (Nat.ceil_lt_add_one hx).le
    have hL : 0 ≤ Real.log (2+M) := Real.log_nonneg (by linarith only [hM])
    nlinarith only [Kupper,Real.sqrt_nonneg B,hL,mul_nonneg hc hL,
      mul_nonneg hr (Real.sqrt_nonneg B),mul_nonneg hr hL]
  refine ⟨K,J,hKJ,hlow,hJmax.trans ?_,?_⟩
  · simpa only [C',mul_assoc] using mul_le_mul_of_nonneg_left hsize hC.le
  · let e := Real.exp (-ε*((J : ℝ)-r-K))
    have hB₀ : 0 ≤ A.modeCubeCommutatorBound J := mul_nonneg (sq_nonneg _) hS
    have hsize₀ : 1+((J : ℝ)+r) ≤ (1+r)*(1+(J : ℝ)) := by
      nlinarith only [mul_nonneg hr (Nat.cast_nonneg (α := ℝ) J)]
    have hBcut : 2*A.modeCubeCommutatorBound J ≤ C₀*(1+(J : ℝ))^2 := by
      have h := (sq_le_sq₀ (by positivity : 0 ≤ 1+((J : ℝ)+r)) (by positivity)).mpr hsize₀
      dsimp [TrigTensor.modeCubeCommutatorBound,C₀,S] at *
      calc
        _ = (8*(∑ h ∈ A.outgoing 0, A.fourierCoefficientEntrySum h))*(1+((J : ℝ)+r))^2 := by ring
        _ ≤ (8*(∑ h ∈ A.outgoing 0, A.fourierCoefficientEntrySum h))*((1+r)*(1+(J : ℝ)))^2 :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have htail : (A.modeCubeCommutatorBound J*e)*(2*(1+M)) < δ := by
      calc
        _ = (2*A.modeCubeCommutatorBound J)*(1+M)*e := by ring
        _ ≤ C₀*(1+(J : ℝ))^2*(1+M)*e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBcut (by positivity)) (Real.exp_pos _).le
        _ < δ := by simpa only [e,sub_add_eq_sub_sub,add_comm (K : ℝ) r] using hsmall
    rw [← mul_pow]
    exact (sq_lt_sq₀ (by positivity) hδ.le).mpr htail

end PeriodicAcoustic
