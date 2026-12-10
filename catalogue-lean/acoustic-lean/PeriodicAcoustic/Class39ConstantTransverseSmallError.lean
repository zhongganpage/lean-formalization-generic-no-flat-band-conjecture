import PeriodicAcoustic.Class39OpticalFamily
import PeriodicAcoustic.Class39OpticalFixedPotential
import PeriodicAcoustic.Class39OpticalC1Input
import PeriodicAcoustic.Class39SmallErrorOptical

/-! Pulling the Class 39 uniform error radius back through the fixed axial
coordinate uses only the four original axial derivative bounds. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem axialDerivativesBounded_zero (N : ℕ) : AxialDerivativesBounded N 0 (0 : Cell → ℝ) := by
  have h (n : ℕ) : (realCoordinateDeriv 0)^[n] (0 : Cell → ℝ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply',ih]
        funext x
        exact deriv_const _ _
  intro n _ x
  rw [h n,Pi.zero_apply,abs_zero]

theorem AxialDerivativesBounded.add {N : ℕ} {A B : ℝ} {u v : Cell → ℝ}
    (hu : AxialDerivativesBounded N A u) (hv : AxialDerivativesBounded N B v)
    (hus : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hvs : SmoothPeriodicScalar (fun x => (v x : ℂ))) :
    AxialDerivativesBounded N (A+B) (u+v) := by
  have hz : SmoothPeriodicScalar (fun _ : Cell => (0 : ℂ)) := contDiff_const
  have hnv : SmoothPeriodicScalar (fun x => (((0 : Cell → ℝ)-v) x : ℂ)) := by
    simp only [Pi.sub_apply,Pi.zero_apply,Complex.ofReal_sub,Complex.ofReal_zero]
    exact hz.sub hvs
  simpa only [zero_add,zero_sub,sub_neg_eq_add] using hu.sub
    ((axialDerivativesBounded_zero N).sub hv hz hvs) hus hnv

set_option maxHeartbeats 2000000 in
/-- A single positive radius in the original axial derivative budget
allows every smooth perturbation of the family. The perturbation may
depend on the family index and need not converge. -/
theorem exists_smallError_radius_with_transversePotential_of_transverse_modes_C1
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (V : Cell → ℝ) (hV : BoundedPotential V) (htrans : TransverseFunction V)
    (hC1 : ∀ q : TransverseIndex,
      TendstoUniformly (fun i (t : ℝ) => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) 0 l ∧
      TendstoUniformly (fun i (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) s) 0 l) :
    ∃ ε > 0, ∀ p : ι → Cell → ℝ,
      (∀ i, SmoothPeriodicScalar (fun x => (p i x : ℂ))) →
      (∀ i, AxialDerivativesBounded 4 ε (p i)) →
      ∀ᶠ i in l, ∀ E : ℝ, ∃ k : Phase,
        ¬ PresentWithPotential (stationaryField (α i+p i) (fun _ => C) 0) (potentialOperator V hV) k E := by
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let f := axialOpticalHalfDensity D.ψ J
  let A (i : ι) := axialOpticalTransportedProfile D.ψ J (α i)
  let β (i : ι) := α i-axialProfile a₀
  let d (i : ι) := axialOpticalTransportedProfile D.ψ J (β i)
  let W₀ := axialDensityCorrection (fun _ => κ) f
  let U (i : ι) := axialDensityCorrection (d i) f
  have hRef : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hβ (i : ι) : SmoothPeriodicScalar (fun x => (β i x : ℂ)) := by
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact (hα i).sub hRef
  have h₀ (q : TransverseIndex) := (tendstoUniformly_optical_circle_iff_real_lift l
    (fun i s => opticalTransverseSliceCoeff (β i) s q)).mpr (hC1 q).1
  have h₁ (q : TransverseIndex) :=
    (tendstoUniformly_opticalTransverseSlice_derivative_iff l β hβ q).mpr (hC1 q).2
  obtain ⟨_,_,B',hB',hκ,_,hW₀s,hFamily,hFourier,_⟩ :=
    prepare_fixedAxialOptical_family l a₀ ha₀ hper hpos α hα ha hB hFloor hBudget h₀ h₁ (fun _ => C)
      (fun _ _ => continuous_const) (fun _ => hCsym)
  have hAs (i : ι) : SmoothPeriodicScalar (fun x => (A i x : ℂ)) := (hFamily i).1
  have hds (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) := (hFamily i).2.1
  have hUs (i : ι) : SmoothPeriodicScalar (fun x => (U i x : ℂ)) := (hFamily i).2.2.1
  have hdx (i : ι) : AxialDerivativesBounded 4 B' (d i) := (hFamily i).2.2.2.2.2.1
  have hUx (i : ι) : AxialDerivativesBounded 2 B' (U i) := fun n hn =>
    (hFamily i).2.2.2.2.2.2 n (hn.trans (by decide))
  have hFin (n : Index) : Fin.cases (n 0) (fun i : Fin 2 => n i.succ) = n := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hAll (n : Index) := hFourier (n 0) (fun i : Fin 2 => n i.succ)
  simp only [hFin] at hAll
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJlift := axialProfile_lift j hjper
  have hJs := axialProfile_smooth j hjper hjs
  have hJsm : SmoothPeriodicScalar (fun x => (J x : ℂ)) := Complex.ofRealCLM.contDiff.comp hJs
  have hJp := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJs hJp
  have hfp := axialOpticalHalfDensity_pos D.ψ J hJp
  obtain ⟨a',ha',hPos⟩ := exists_axialOpticalTransportedProfile_common_floor D.ψ J
    (Complex.continuous_re.comp hJsm.continuous) hJp (show 0 < a/2 by positivity)
  obtain ⟨K,hK,hTransport⟩ := axialOpticalTransportedProfile_axialDerivativesBounded D hJlift hjpos hJsm 4
  obtain ⟨P,hP,hCorrection⟩ := axialDensityCorrection_axialDerivativesBounded 2 f hfs hfp
  let cw₀ : Continuous W₀ := Complex.continuous_re.comp hW₀s.continuous
  let W := axialProfileMultiplier W₀ cw₀
  let Z := potentialOperator V hV
  have hZ : IsSelfAdjoint Z := potentialOperator_isSelfAdjoint V hV
  have hZrow (m : ℤ) (v : CellL2) : axialL2Projection m (Z v) = Z (axialL2Projection m v) :=
    transversePotential_commutes_axial V hV htrans m v
  obtain ⟨ε',hε',homit⟩ := exists_optical_perturbation_radius l C hCsym hc₀ hC ha' hκ
    (show 0 ≤ K*(B+1) by positivity) hB' hB' d U hds hUs hdx hUx
    (fun n => (hAll n).1) (fun n => (hAll n).2)
    W Z (axialProfileMultiplier_isSelfAdjoint W₀ cw₀) hZ hZrow
  let ε := min 1 (min (a/2) (ε'/(1+K+P*K)))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεa : ε ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεScale : ε*(1+K+P*K) ≤ ε' := by
    apply (le_div_iff₀ (show 0 < 1+K+P*K by positivity)).mp
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hεK : K*ε ≤ ε' := by nlinarith only [hεScale,hε.le,mul_nonneg (mul_nonneg hP hK) hε.le]
  have hεP : P*(K*ε) ≤ ε' := by nlinarith only [hεScale,hε.le,mul_nonneg hK hε.le]
  refine ⟨ε,hε,fun p hp hb => ?_⟩
  let α' (i : ι) := α i+p i
  let A' (i : ι) := axialOpticalTransportedProfile D.ψ J (α' i)
  let e (i : ι) := axialOpticalTransportedProfile D.ψ J (p i)
  let w (i : ι) := axialDensityCorrection (e i) f
  have hα's (i : ι) : SmoothPeriodicScalar (fun x => (α' i x : ℂ)) := by
    simp only [α',Pi.add_apply,Complex.ofReal_add]
    exact (hα i).add (hp i)
  have hA's (i : ι) := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J (α' i) hJs (hα's i)
  have hes (i : ι) := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J (p i) hJs (hp i)
  have hws (i : ι) := axialDensityCorrection_smooth (e i) f (hes i) hfs hfp
  have hAp (i : ι) (x : Cell) : a/2 ≤ α' i x := by
    have hpx := (abs_le.mp (hb i 0 (by decide) x)).1
    change -ε ≤ p i x at hpx
    dsimp only [α',Pi.add_apply]
    linarith only [hpx,hFloor i x,hεa]
  have hAbounds (i : ι) : AxialDerivativesBounded 4 (K*(B+1)) (A' i) := by
    intro n hn x
    exact (hTransport (α' i) (hα's i) (add_nonneg hB hε.le)
      ((hBudget i).add (hb i) (hα i) (hp i)) n hn x).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε₁) hK)
  have heBounds (i : ι) : AxialDerivativesBounded 4 (K*ε) (e i) := hTransport (p i) (hp i) hε.le (hb i)
  have heSmall (i : ι) : AxialDerivativesBounded 4 ε' (e i) :=
    fun n hn x => (heBounds i n hn x).trans hεK
  have hwSmall (i : ι) : AxialDerivativesBounded 2 ε' (w i) := by
    intro n hn x
    have he₃ : AxialDerivativesBounded 3 (K*ε) (e i) := fun m hm => heBounds i m (hm.trans (by decide))
    exact (hCorrection (e i) (hes i) (mul_nonneg hK hε.le) he₃ n hn x).trans hεP
  have hAdd (i : ι) : A' i = A i+e i := by
    funext x
    simp only [A',A,e,α',axialOpticalTransportedProfile,Pi.add_apply,mul_add]
  have hSplit (i : ι) (x : Cell) : A' i x = κ+(d i x+e i x) := by
    have hBase : A i x = κ+d i x := ((hFamily i).2.2.2.1 x).2
    rw [hAdd,Pi.add_apply,hBase,add_assoc]
  have hReal := homit A' e w hA's hes hws hSplit (fun i => hPos (α' i) (hAp i)) hAbounds heSmall hwSmall
  filter_upwards [hReal] with i hi
  intro E
  obtain ⟨k,hk⟩ := hi E
  obtain ⟨hCorr,hCorrEq⟩ := fixedAxialOptical_presentWithPotential_iff a₀ ha₀ hper hpos (α' i) (hα's i)
    (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym) V hV htrans
  have hSplitW : axialDensityCorrection (A' i) f = W₀+(U i+w i) := by
    have hδ : A' i-A i = e i := by rw [hAdd,add_sub_cancel_left]
    funext x
    have hsub := axialDensityCorrection_sub (A' i) (A i) f (hA's i) (hAs i) x
    rw [hδ] at hsub
    have hBase := ((fixedAxialOptical_correction_split a₀ ha₀ hper hpos (α i) (hα i)).2 x).2
    change axialDensityCorrection (A i) f x = W₀ x+U i x at hBase
    change axialDensityCorrection (A' i) f x = W₀ x+(U i x+w i x)
    change w i x = axialDensityCorrection (A' i) f x-axialDensityCorrection (A i) f x at hsub
    linarith only [hBase,hsub]
  let cU : Continuous (U i) := Complex.continuous_re.comp (hUs i).continuous
  let cw : Continuous (w i) := Complex.continuous_re.comp (hws i).continuous
  have hPot (hV' : BoundedPotential (W₀+(U i+w i))) :
      potentialOperator (W₀+(U i+w i)) hV' =
        W+(axialProfileMultiplier (U i) cU+axialProfileMultiplier (w i) cw) := by
    calc
      _ = axialProfileMultiplier (W₀+(U i+w i)) (cw₀.add (cU.add cw)) :=
        potentialOperator_eq_axialProfileMultiplier _ hV' (cw₀.add (cU.add cw))
      _ = W+axialProfileMultiplier (U i+w i) (cU.add cw) :=
        axialProfileMultiplier_add W₀ (U i+w i) cw₀ (cU.add cw) (cw₀.add (cU.add cw))
      _ = _ := congrArg (fun Q => W+Q) (axialProfileMultiplier_add (U i) (w i) cU cw (cU.add cw))
  refine ⟨k,fun hv => hk ?_⟩
  have hExact : ∃ hV' : BoundedPotential (axialDensityCorrection (A' i) f),
      PresentWithPotential (stationaryField (A' i) (fun _ => C) 0)
        (potentialOperator (axialDensityCorrection (A' i) f) hV'+Z) k E :=
    ⟨hCorr,(hCorrEq k E).mp hv⟩
  rw [hSplitW] at hExact
  obtain ⟨hV',hState⟩ := hExact
  rwa [hPot hV'] at hState

/-- The zero-potential specialization of the same simultaneous error radius. -/
theorem exists_smallError_radius_noFlatOn_univ_of_transverse_modes_C1
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (hC1 : ∀ q : TransverseIndex,
      TendstoUniformly (fun i (t : ℝ) => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) 0 l ∧
      TendstoUniformly (fun i (s : ℝ) =>
        deriv (fun t : ℝ => opticalTransverseSliceCoeff (α i-axialProfile a₀) (t : UnitAddCircle) q) s) 0 l) :
    ∃ ε > 0, ∀ p : ι → Cell → ℝ,
      (∀ i, SmoothPeriodicScalar (fun x => (p i x : ℂ))) →
      (∀ i, AxialDerivativesBounded 4 ε (p i)) →
      ∀ᶠ i in l, NoFlatOn (stationaryField (α i+p i) (fun _ => C) 0) univ := by
  let V : Cell → ℝ := 0
  let hV := continuous_boundedPotential (show Continuous V from continuous_const)
  have hz : potentialOperator V hV = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply MeasureTheory.Lp.ext
    filter_upwards [potentialOperator_ae V hV u,MeasureTheory.Lp.coeFn_zero (α := Cell) (E := ℂ)
      (p := 2) (μ := MeasureTheory.volume)] with x hVx hx
    simp only [zero_apply, hVx, V, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
    exact hx.symm
  obtain ⟨ε,hε,hfamily⟩ := exists_smallError_radius_with_transversePotential_of_transverse_modes_C1
    l C hCsym hc₀ hC a₀ ha₀ hper hpos α hα ha hB hFloor hBudget V hV (fun _ _ _ => rfl) hC1
  refine ⟨ε,hε,fun p hp hb => ?_⟩
  filter_upwards [hfamily p hp hb] with i hi
  intro E _
  obtain ⟨k,hk⟩ := hi E
  refine ⟨k,fun h => hk ?_⟩
  rw [hz,presentWithPotential_zero]
  exact h

end PeriodicAcoustic.Class39


