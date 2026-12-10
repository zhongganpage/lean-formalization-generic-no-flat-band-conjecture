import PeriodicAcoustic.Class69WeakFluxSystem
import PeriodicAcoustic.Class69ScalarFloquet
import PeriodicAcoustic.AxialProfileWronskian

/-! The real scalar equation and its conjugate cannot have the two
distinct non-unit-modulus source multipliers. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

def sourceAxialPhase : ℂ := (Real.pi:ℂ)/2+Complex.I

private theorem sourceMultiplier_ne_conj :
    Complex.exp (sourceAxialPhase*Complex.I) ≠ conj (Complex.exp (sourceAxialPhase*Complex.I)) := by
  have hμ : Complex.exp (sourceAxialPhase*Complex.I) = Complex.I*(Real.exp (-1):ℂ) :=
    sourceBlochMultiplier_eq
  have hI : (Complex.exp (sourceAxialPhase*Complex.I)).im = Real.exp (-1) := by
    rw [hμ]
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,zero_add]
  intro he
  have hi := congrArg Complex.im he
  rw [Complex.conj_im,hI] at hi
  linarith only [hi,Real.exp_pos (-1)]

private theorem sourceMultiplier_mul_conj_ne_one :
    Complex.exp (sourceAxialPhase*Complex.I)*conj (Complex.exp (sourceAxialPhase*Complex.I)) ≠ 1 := by
  have hμ : Complex.exp (sourceAxialPhase*Complex.I) = Complex.I*(Real.exp (-1):ℂ) :=
    sourceBlochMultiplier_eq
  have hn : ‖Complex.exp (sourceAxialPhase*Complex.I)‖ = Real.exp (-1) := by
    rw [hμ,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  have hLt : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  intro he
  have h := congrArg norm he
  rw [norm_mul,Complex.norm_conj,hn,norm_one] at h
  have hp := Real.exp_pos (-1)
  nlinarith only [h,hLt,hp]

/-- Every weak scalar channel is trivial at the source axial phase. -/
theorem WeakScalarFlux.value_eq_zero_at_source {a W : C(UnitAddCircle,ℝ)}
    (u : WeakScalarFlux a W sourceAxialPhase) (ha : ∀ t, 0 < a t) : u.value = 0 := by
  obtain ⟨U,f,p,hU,hfEq,hf,hp,hfBloch,hpBloch⟩ := u.exists_classicalBlochFlux ha
  let μ := Complex.exp (sourceAxialPhase*Complex.I)
  let A (t : ℝ) := (((a (t:UnitAddCircle))⁻¹:ℝ):ℂ)
  let B (t : ℝ) := (W (t:UnitAddCircle):ℂ)
  let x (t : ℝ) : AxialState := (f t,p t)
  let y (t : ℝ) : AxialState := (conj (f t),conj (p t))
  have hA : Continuous A := Complex.continuous_ofReal.comp
    ((a.continuous.comp (AddCircle.continuous_mk' 1)).inv₀ (fun t => (ha (t:UnitAddCircle)).ne'))
  have hB : Continuous B := Complex.continuous_ofReal.comp (W.continuous.comp (AddCircle.continuous_mk' 1))
  have hX (t : ℝ) : HasDerivAt x (axialProfileRhs A B t (x t)) t :=
    (hf t).prodMk (hp t)
  have hY (t : ℝ) : HasDerivAt y (axialProfileRhs A B t (y t)) t := by
    have hf' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hf t)
    have hp' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hp t)
    have hFA : HasDerivAt (fun s => conj (f s)) (A t*conj (p t)) t := by
      change HasDerivAt (fun s => conj (f s)) (conj (A t*p t)) t at hf'
      simpa only [A,map_mul,Complex.conj_ofReal] using hf'
    have hPB : HasDerivAt (fun s => conj (p s)) (B t*conj (f t)) t := by
      change HasDerivAt (fun s => conj (p s)) (conj (B t*f t)) t at hp'
      simpa only [B,map_mul,Complex.conj_ofReal] using hp'
    exact hFA.prodMk hPB
  have hxB : x 1 = μ • x 0 := by
    apply Prod.ext
    · change f 1 = μ*f 0
      simpa only [zero_add] using hfBloch 0
    · change p 1 = μ*p 0
      simpa only [zero_add] using hpBloch 0
  have hyB : y 1 = conj μ • y 0 := by
    apply Prod.ext
    · change conj (f 1) = conj μ*conj (f 0)
      rw [← map_mul]
      exact congrArg (fun w : ℂ => conj w) (congrArg Prod.fst hxB)
    · change conj (p 1) = conj μ*conj (p 0)
      rw [← map_mul]
      exact congrArg (fun w : ℂ => conj w) (congrArg Prod.snd hxB)
  by_contra hu0
  have hxNZ : ∃ t ∈ Icc (0:ℝ) 1, x t ≠ 0 := by
    by_contra! h
    have hzero : U = 0 := by
      ext q
      obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico q
      have h0 : f t = 0 := congrArg Prod.fst (h t (Ico_subset_Icc_self ht))
      rw [hfEq] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
    exact hu0 (hU.symm.trans (by rw [hzero,map_zero]))
  have hyNZ : ∃ t ∈ Icc (0:ℝ) 1, y t ≠ 0 := by
    obtain ⟨t,ht,hn⟩ := hxNZ
    refine ⟨t,ht,fun he => hn ?_⟩
    have h := congrArg (fun w : AxialState => (conj w.1,conj w.2)) he
    simpa only [x,y,Prod.fst_zero,Prod.snd_zero,map_zero,Complex.conj_conj,Prod.mk_zero_zero] using h
  exact axialProfile_not_modes_of_mul_ne_one hA.continuousOn hB.continuousOn
    sourceMultiplier_mul_conj_ne_one sourceMultiplier_ne_conj
    ⟨⟨x,hxNZ,fun t _ => (hX t).hasDerivWithinAt,hxB⟩,
      ⟨y,hyNZ,fun t _ => (hY t).hasDerivWithinAt,hyB⟩⟩

end PeriodicAcoustic.Class69
