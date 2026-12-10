import PeriodicAcoustic.Class70Class49LayeredExample
import PeriodicAcoustic.Class11Geometry

/-! A nonzero frozen transverse Poisson bracket in the literal moving
shape family with the original Class 49 axial coefficient. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class70

def class49MovingTransverseSymbol (η d ν t y z ξ ζ : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, class49MovingTransverseBlock η d ν (torusProjection ![t,y,z]) i j *
    ((![ξ,ζ] : Fin 2 → ℝ) i * (![ξ,ζ] : Fin 2 → ℝ) j)

theorem class49MovingTransverseSymbol_eq (η d ν t y z ξ ζ : ℝ) :
    class49MovingTransverseSymbol η d ν t y z ξ ζ =
      d^2*(Class49.alpha (torusProjection ![t,y,z])+ν)*
        ((1+η*Real.cos (2*Real.pi*t))*ξ^2+(1-η*Real.cos (2*Real.pi*t))*ζ^2) := by
  have ht : (fourier 1 (torusProjection ![t,y,z] 0)).re = Real.cos (2*Real.pi*t) :=
    fourier_one_re_real t
  unfold class49MovingTransverseSymbol
  simp only [class49MovingTransverseBlock_eq,class49LayeredShape,ht]
  norm_num [Fin.sum_univ_two,Matrix.diagonal_apply]
  ring

private theorem class49Cosine_lift (n : Index) (x : Phase) :
    Class49.cosine n (torusProjection x) = Real.cos (2*Real.pi*∑ i, (n i : ℝ)*x i) := by
  have hchar : mFourier n (torusProjection x) =
      Complex.exp (((2*Real.pi*∑ i, (n i : ℝ)*x i : ℝ) : ℂ)*Complex.I) := by
    simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Class49.cosine,hchar,Complex.exp_ofReal_mul_I_re]

theorem class49Alpha_firstTransverseZero (t z : ℝ) :
    Class49.alpha (torusProjection ![t,0,z]) =
      21/20 - (1/20)*Real.cos (2*Real.pi*z) +
        (49/50)*Real.cos (2*Real.pi*(2*t+z)) := by
  have hvI (a b c : ℤ) : (![a,b,c] : Index) 2 = c := rfl
  have hvR (a b c : ℝ) : (![a,b,c] : Phase) 2 = c := rfl
  have h0 : Class49.cosine (Class49.g 0 1 0) (torusProjection ![t,0,z]) = 1 := by
    rw [class49Cosine_lift]
    norm_num [Class49.g,Fin.sum_univ_three,hvI,hvR]
  have h1 : Class49.cosine (Class49.g 0 1 1) (torusProjection ![t,0,z]) =
      Real.cos (2*Real.pi*z) := by
    rw [class49Cosine_lift]
    norm_num [Class49.g,Fin.sum_univ_three,hvI,hvR]
  have h2 : Class49.cosine (Class49.g 2 0 1) (torusProjection ![t,0,z]) =
      Real.cos (2*Real.pi*(2*t+z)) := by
    rw [class49Cosine_lift]
    norm_num [Class49.g,Fin.sum_univ_three,hvI,hvR]
  simp only [Class49.alpha,h0,h1,h2,sub_self,mul_zero,zero_mul,add_zero]
  ring

private theorem realScaledCos_hasDerivAt (a x : ℝ) :
    HasDerivAt (fun r : ℝ => Real.cos (a*r)) (-Real.sin (a*x)*a) x := by
  have h : HasDerivAt (fun r : ℝ => a*r) a x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul a
  exact (Real.hasDerivAt_cos (a*x)).comp x h

private theorem deriv_scaled_quadratic (k a b x : ℝ) :
    deriv (fun r => k*(a*r^2+b)) x = 2*k*a*x := by
  have h := ((((hasDerivAt_id x).pow 2).const_mul a).add_const b).const_mul k
  convert h.deriv using 1
  all_goals simp only [id_eq,Pi.pow_apply]
  all_goals ring

/-- At the two source slices and the covector in the second transverse
direction, the canonical bracket is explicitly positive. -/
theorem class49MovingTransversePoisson_value (η d ν : ℝ) :
    Class11.transversePoisson (class49MovingTransverseSymbol η d ν 0)
      (class49MovingTransverseSymbol η d ν (1/4)) 0 (1/4) 0 1 =
        (196/25)*Real.pi*d^4*(1-η)*(21/20+ν) := by
  let P := class49MovingTransverseSymbol η d ν 0
  let Q := class49MovingTransverseSymbol η d ν (1/4)
  let k := d^2*(1-η)
  let l := d^2
  let h := 21/20+ν
  have hQuarter : 2*Real.pi*(1/4 : ℝ) = Real.pi/2 := by ring
  have hP (z r : ℝ) : P 0 z 0 r = k*(h+(93/100)*Real.cos (2*Real.pi*z))*r^2 := by
    simp only [P,class49MovingTransverseSymbol_eq,class49Alpha_firstTransverseZero,
      mul_zero,zero_add,Real.cos_zero,mul_one,show (0:ℝ)^2 = 0 by norm_num]
    dsimp only [k,h]
    ring
  have hQ (z r : ℝ) : Q 0 z 0 r = l*(h-(103/100)*Real.cos (2*Real.pi*z))*r^2 := by
    simp only [Q,class49MovingTransverseSymbol_eq,class49Alpha_firstTransverseZero,
      hQuarter,Real.cos_pi_div_two,mul_zero,sub_zero,zero_add,add_zero,one_mul,
      show (0:ℝ)^2 = 0 by norm_num]
    rw [show 2*Real.pi*(2*(1/4 : ℝ)+z) = 2*Real.pi*z+Real.pi by ring,Real.cos_add_pi]
    dsimp only [l,h]
    ring
  have hXi (t : ℝ) :
      deriv (fun r => class49MovingTransverseSymbol η d ν t 0 (1/4) r 1) 0 = 0 := by
    simp only [class49MovingTransverseSymbol_eq,one_pow,mul_one,deriv_scaled_quadratic,mul_zero]
  have hpζ : deriv (fun r => P 0 (1/4) 0 r) 1 = 2*k*h := by
    simp only [hP,hQuarter,Real.cos_pi_div_two,mul_zero,add_zero]
    have he : (fun r : ℝ => k*h*r^2) = fun r => 1*((k*h)*r^2+0) := by funext; ring
    rw [he,deriv_scaled_quadratic]
    ring
  have hqζ : deriv (fun r => Q 0 (1/4) 0 r) 1 = 2*l*h := by
    simp only [hQ,hQuarter,Real.cos_pi_div_two,mul_zero,sub_zero]
    have he : (fun r : ℝ => l*h*r^2) = fun r => 1*((l*h)*r^2+0) := by funext; ring
    rw [he,deriv_scaled_quadratic]
    ring
  have hpz : deriv (fun z => P 0 z 0 1) (1/4) = -k*(93/100)*(2*Real.pi) := by
    simp only [hP,one_pow,mul_one]
    have hD := (((realScaledCos_hasDerivAt (2*Real.pi) (1/4)).const_mul (93/100)).const_add h).const_mul k
    rw [hD.deriv,hQuarter,Real.sin_pi_div_two]
    ring
  have hqz : deriv (fun z => Q 0 z 0 1) (1/4) = l*(103/100)*(2*Real.pi) := by
    simp only [hQ,one_pow,mul_one]
    have hD := ((hasDerivAt_const (1/4 : ℝ) h).sub
      ((realScaledCos_hasDerivAt (2*Real.pi) (1/4)).const_mul (103/100))).const_mul l
    change HasDerivAt (fun z : ℝ => l*(h-103/100*Real.cos (2*Real.pi*z))) _ (1/4) at hD
    rw [hD.deriv,hQuarter,Real.sin_pi_div_two]
    ring
  change Class11.transversePoisson P Q 0 (1/4) 0 1 = _
  unfold Class11.transversePoisson
  rw [show deriv (fun r => P 0 (1/4) r 1) 0 = 0 from hXi 0,
    show deriv (fun r => Q 0 (1/4) r 1) 0 = 0 from hXi (1/4),hpζ,hqζ,hpz,hqz]
  dsimp only [k,l,h]
  ring

theorem class49MovingTransversePoisson_pos (η d ν : ℝ) (hη : |η| < 1) (hd : 0 < d) (hν : 0 ≤ ν) :
    0 < Class11.transversePoisson (class49MovingTransverseSymbol η d ν 0)
      (class49MovingTransverseSymbol η d ν (1/4)) 0 (1/4) 0 1 := by
  rw [class49MovingTransversePoisson_value]
  have h : 0 < 1-η := sub_pos.mpr (abs_lt.mp hη).2
  positivity

end PeriodicAcoustic.Class70
