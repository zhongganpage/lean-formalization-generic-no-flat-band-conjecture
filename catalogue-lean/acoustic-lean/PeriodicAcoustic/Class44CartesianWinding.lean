import PeriodicAcoustic.Class41FastWindingApproximation

/-! A fixed optical Fourier test, pulled back to the Cartesian circle,
has a continuous complex weight. Its integral against a zero-fast-mean
winding profile converges uniformly in the other two circle variables. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class44

open Class41

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem continuous_slow_slice (t z : UnitAddCircle) :
    Continuous (fun u : UnitAddCircle => (![t,u,z] : Cell)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

private theorem continuous_wound_slice (t z : UnitAddCircle) (N : ℕ) :
    Continuous (fun u : UnitAddCircle => fastCirclePoint ![t,u,z] (N • u)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_nsmul N
  · exact (continuous_apply j).comp (continuous_slow_slice t z)

private theorem integral_winding_character_eq_zero (N : ℕ) (n : Fin 4 → ℤ)
    (hn : windingCharacterIndex N n 1 ≠ 0) (t z : UnitAddCircle) (c : ℂ) :
    (∫ u : UnitAddCircle, c*mFourier (windingCharacterIndex N n) ![t,u,z]
      ∂AddCircle.haarAddCircle) = 0 := by
  let k := windingCharacterIndex N n
  let C : ℂ := c*fourier (k 0) t*fourier (k 2) z
  have h (u : UnitAddCircle) : c*mFourier k ![t,u,z] = C*fourier (k 1) u := by
    simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_three]
    change c*(fourier (k 0) t*fourier (k 1) u*fourier (k 2) z) =
      (c*fourier (k 0) t*fourier (k 2) z)*fourier (k 1) u
    ring
  change (∫ u : UnitAddCircle, c*mFourier k ![t,u,z] ∂AddCircle.haarAddCircle) = 0
  simp_rw [h]
  have hFourier := congrFun (fourierCoeff_fourier (T := 1) (k 1)) 0
  have hz : (∫ u : UnitAddCircle, (fourier (k 1) u : ℂ) ∂AddCircle.haarAddCircle) = 0 := by
    have hk : (0:ℤ) ≠ k 1 := Ne.symm hn
    rw [Pi.single_eq_of_ne hk] at hFourier
    simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,one_smul]
      using hFourier
  rw [integral_const_mul,hz,mul_zero]

private theorem eventually_uniform_cartesian_windingIntegral_lt
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t z : UnitAddCircle,
      ‖∫ u : UnitAddCircle, (β (fastCirclePoint ![t,u,z] (N • u)) : ℂ)‖ < ε := by
  obtain ⟨S,a,hS,hApprox⟩ := exists_uniform_winding_character_approximation β hβ hMean
    (half_pos hε)
  obtain ⟨_,_,hFreq⟩ := eventually_linear_windingCharacterIndex_bounds S hS
  filter_upwards [hFreq,eventually_ge_atTop (1:ℕ)] with N hN hN₁
  intro t z
  let f (u : UnitAddCircle) := (β (fastCirclePoint ![t,u,z] (N • u)) : ℂ)
  let g (n : Fin 4 → ℤ) (u : UnitAddCircle) := a n*mFourier (windingCharacterIndex N n) ![t,u,z]
  have hf : Integrable f AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp (hβ.comp (continuous_wound_slice t z N)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg (n : Fin 4 → ℤ) : Integrable (g n) AddCircle.haarAddCircle :=
    (((mFourier (windingCharacterIndex N n)).continuous.comp
      (continuous_slow_slice t z)).const_mul (a n))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ u : UnitAddCircle, ∑ n ∈ S, g n u ∂AddCircle.haarAddCircle) = 0 := by
    rw [integral_finsetSum S (f := g) (fun n _ => hg n)]
    apply Finset.sum_eq_zero
    intro n hn
    apply integral_winding_character_eq_zero
    intro hk
    have hh := (hN n hn).1
    rw [hk, Int.cast_zero, abs_zero] at hh
    have hNpos : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_one.trans_le hN₁)
    linarith
  have hbound (u : UnitAddCircle) : ‖f u-∑ n ∈ S, g n u‖ ≤ ε/2 :=
    (hApprox N ![t,u,z]).le
  have hh := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (Eventually.of_forall hbound)
  rw [integral_sub hf (integrable_finsetSum _ (fun n _ => hg n)),hsum,sub_zero,probReal_univ,mul_one] at hh
  exact hh.trans_lt (by linarith)

private def slowPoint (y : UnitAddTorus (Fin 4)) : Cell := fun i => y i.succ

private theorem continuous_slowPoint : Continuous slowPoint :=
  continuous_pi fun _ => continuous_apply _

/-- Every continuous complex test weight has uniformly vanishing
Cartesian winding integrals. The two slow parameters are held fixed
when each integral over the wound circle is taken. -/
theorem eventually_uniform_weighted_cartesian_windingIntegral_lt
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    (w : Cell → ℂ) (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t z : UnitAddCircle,
      ‖∫ u : UnitAddCircle, w ![t,u,z]*(β (fastCirclePoint ![t,u,z] (N • u)) : ℂ)‖ < ε := by
  let fre (y : UnitAddTorus (Fin 4)) := (w (slowPoint y)).re*β y
  let fim (y : UnitAddTorus (Fin 4)) := (w (slowPoint y)).im*β y
  have hre : Continuous fre := (Complex.continuous_re.comp (hw.comp continuous_slowPoint)).mul hβ
  have him : Continuous fim := (Complex.continuous_im.comp (hw.comp continuous_slowPoint)).mul hβ
  have hMeanRe (x : Cell) : (∫ u : UnitAddCircle, fre (fastCirclePoint x u)) = 0 := by
    change (∫ u : UnitAddCircle, (w x).re * β (fastCirclePoint x u)) = 0
    rw [integral_const_mul,hMean,mul_zero]
  have hMeanIm (x : Cell) : (∫ u : UnitAddCircle, fim (fastCirclePoint x u)) = 0 := by
    change (∫ u : UnitAddCircle, (w x).im * β (fastCirclePoint x u)) = 0
    rw [integral_const_mul,hMean,mul_zero]
  filter_upwards [eventually_uniform_cartesian_windingIntegral_lt fre hre hMeanRe (half_pos hε),
    eventually_uniform_cartesian_windingIntegral_lt fim him hMeanIm (half_pos hε)] with N hNre hNim
  intro t z
  let f (u : UnitAddCircle) := w ![t,u,z]*(β (fastCirclePoint ![t,u,z] (N • u)) : ℂ)
  have hf : Integrable f :=
    ((hw.comp (continuous_slow_slice t z)).mul
      (Complex.continuous_ofReal.comp (hβ.comp (continuous_wound_slice t z N))))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heRe (u : UnitAddCircle) : (f u).re = fre (fastCirclePoint ![t,u,z] (N • u)) := by
    change (w ![t,u,z]*(β (fastCirclePoint ![t,u,z] (N • u)) : ℂ)).re =
      (w ![t,u,z]).re*β (fastCirclePoint ![t,u,z] (N • u))
    simp [Complex.mul_re]
  have heIm (u : UnitAddCircle) : (f u).im = fim (fastCirclePoint ![t,u,z] (N • u)) := by
    change (w ![t,u,z]*(β (fastCirclePoint ![t,u,z] (N • u)) : ℂ)).im =
      (w ![t,u,z]).im*β (fastCirclePoint ![t,u,z] (N • u))
    simp [Complex.mul_im]
  have hRe := hNre t z
  have hIm := hNim t z
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at hRe hIm
  have hIRE : (∫ u, f u).re = ∫ u : UnitAddCircle, fre (fastCirclePoint ![t,u,z] (N • u)) := by
    simpa only [RCLike.re_eq_complex_re,heRe] using (integral_re hf).symm
  have hIIM : (∫ u, f u).im = ∫ u : UnitAddCircle, fim (fastCirclePoint ![t,u,z] (N • u)) := by
    simpa only [RCLike.im_eq_complex_im,heIm] using (integral_im hf).symm
  change ‖∫ u, f u‖ < ε
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [hIRE,hIIM]
  linarith only [hRe,hIm]

end PeriodicAcoustic.Class44
