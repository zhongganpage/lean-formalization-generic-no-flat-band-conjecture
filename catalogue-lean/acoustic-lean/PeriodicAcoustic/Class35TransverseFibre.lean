import PeriodicAcoustic.Class43StationaryBottom

/-! The actual two-dimensional weak Floquet fibre on the zero axial label. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class35

open PeriodicAcoustic.Class43
attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev TransverseL2 := Lp ℂ 2 (volume : Measure TransverseCell)
abbrev TransverseFrequency := Fin 2 → ℤ

/-- Discarding the unit-mass axial circle preserves the normalized measure. -/
theorem transversePoint_measurePreserving :
    MeasurePreserving transversePoint (volume : Measure Cell) (volume : Measure TransverseCell) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  have he : MeasurePreserving e (volume : Measure Cell)
      ((volume : Measure UnitAddCircle).prod (volume : Measure TransverseCell)) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  exact measurePreserving_snd.comp he

/-- Pullback of a transverse (L²) function as a function constant in the
axial variable. The map is an isometry, since Haar measure has unit mass. -/
def transverseL2Lift : TransverseL2 →ₗᵢ[ℂ] CellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ transversePoint transversePoint_measurePreserving

theorem transverseL2Lift_ae (f : TransverseL2) :
    ∀ᵐ x ∂(volume : Measure Cell), transverseL2Lift f x = f (transversePoint x) :=
  Lp.coeFn_compMeasurePreserving f transversePoint_measurePreserving

/-- Insert the zero axial frequency. -/
def padTransverseFrequency (m : TransverseFrequency) : Index := Fin.cases 0 m

private theorem padTransverseFrequency_injective : Function.Injective padTransverseFrequency := by
  intro m n h
  funext j
  exact congrFun h j.succ

private theorem padTransverseFrequency_of_zero {n : Index} (hn : n 0 = 0) :
    padTransverseFrequency (fun j => n j.succ) = n := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact hn.symm

theorem mFourier_padTransverseFrequency (m : TransverseFrequency) (x : Cell) :
    mFourier (padTransverseFrequency m) x = mFourier m (transversePoint x) := by
  simp [mFourier,padTransverseFrequency,Fin.prod_univ_succ,transversePoint]

theorem transverseL2Lift_basis (m : TransverseFrequency) :
    transverseL2Lift (mFourierBasis (d := Fin 2) m) =
      mFourierBasis (d := Fin 3) (padTransverseFrequency m) := by
  apply Lp.ext
  filter_upwards [transverseL2Lift_ae (mFourierBasis (d := Fin 2) m),
    transversePoint_measurePreserving.quasiMeasurePreserving.ae (coeFn_mFourierLp (d := Fin 2) 2 m),
    coeFn_mFourierLp (d := Fin 3) 2 (padTransverseFrequency m)] with x hx h2 h3
  rw [hx,coe_mFourierBasis,coe_mFourierBasis,h2,h3,mFourier_padTransverseFrequency]

theorem transverseL2Lift_coeff_padding (f : TransverseL2) (m : TransverseFrequency) :
    mFourierCoeff (transverseL2Lift f) (padTransverseFrequency m) = mFourierCoeff f m := by
  calc
    _ = inner ℂ (mFourierBasis (d := Fin 3) (padTransverseFrequency m)) (transverseL2Lift f) := by
      rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
    _ = inner ℂ (mFourierBasis (d := Fin 2) m) f := by
      rw [← transverseL2Lift_basis,transverseL2Lift.inner_map_map]
    _ = _ := by rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]

theorem transverseL2Lift_coeff_off_axial_zero (f : TransverseL2) {n : Index} (hn : n 0 ≠ 0) :
    mFourierCoeff (transverseL2Lift f) n = 0 := by
  let J := transverseL2Lift.toContinuousLinearMap
  have H := ((coefficientCLM n).comp J).hasSum ((mFourierBasis (d := Fin 2)).hasSum_repr f)
  have hzero (m : TransverseFrequency) :
      ((coefficientCLM n).comp J) (((mFourierBasis (d := Fin 2)).repr f m) • mFourierBasis m) = 0 := by
    simp only [map_smul,ContinuousLinearMap.comp_apply,J,LinearIsometry.coe_toContinuousLinearMap,
      transverseL2Lift_basis,coefficientCLM_apply,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
    have hm : n ≠ padTransverseFrequency m := fun h => hn (congrFun h 0)
    rw [Pi.single_eq_of_ne hm,smul_zero]
  simp_rw [hzero] at H
  simpa only [tsum_zero,ContinuousLinearMap.comp_apply,J,LinearIsometry.coe_toContinuousLinearMap,
    coefficientCLM_apply] using H.tsum_eq.symm

private theorem transverseL2_ext {f g : TransverseL2}
    (h : ∀ m, mFourierCoeff f m = mFourierCoeff g m) : f = g := by
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  simpa only [mFourierBasis_repr] using h m

private theorem cellL2_ext {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private def synthesizeTransverse (c : TransverseFrequency → ℂ)
    (hc : Summable (fun m => ‖c m‖^2)) : TransverseL2 :=
  (mFourierBasis (d := Fin 2)).repr.symm ⟨c,memℓp_gen (by simpa using hc)⟩

private theorem synthesizeTransverse_coeff (c : TransverseFrequency → ℂ)
    (hc : Summable (fun m => ‖c m‖^2)) (m : TransverseFrequency) :
    mFourierCoeff (synthesizeTransverse c hc) m = c m := by
  rw [← mFourierBasis_repr,synthesizeTransverse,LinearIsometryEquiv.apply_symm_apply]

/-- Restrict the Fourier basis to the zero axial label and retain its
exact transverse coefficients. -/
def transverseL2Restriction (f : CellL2) : TransverseL2 :=
  synthesizeTransverse (fun m => mFourierCoeff f (padTransverseFrequency m))
    ((hasSum_sq_mFourierCoeff f).summable.comp_injective padTransverseFrequency_injective)

theorem transverseL2Restriction_coeff (f : CellL2) (m : TransverseFrequency) :
    mFourierCoeff (transverseL2Restriction f) m = mFourierCoeff f (padTransverseFrequency m) :=
  synthesizeTransverse_coeff _ _ _

theorem transverseL2Restriction_lift (f : TransverseL2) :
    transverseL2Restriction (transverseL2Lift f) = f := by
  apply transverseL2_ext
  intro m
  rw [transverseL2Restriction_coeff,transverseL2Lift_coeff_padding]

theorem transverseL2Lift_restriction (f : CellL2)
    (hf : ∀ n : Index, n 0 ≠ 0 → mFourierCoeff f n = 0) :
    transverseL2Lift (transverseL2Restriction f) = f := by
  apply cellL2_ext
  intro n
  by_cases hn : n 0 = 0
  · rw [← padTransverseFrequency_of_zero hn,transverseL2Lift_coeff_padding,transverseL2Restriction_coeff]
  · rw [transverseL2Lift_coeff_off_axial_zero _ hn,hf n hn]

/-- The actual two-dimensional shifted momentum at phase `b`. -/
def transverseMomentum (b : Fin 2 → ℝ) (m : TransverseFrequency) (j : Fin 2) : ℝ :=
  2*Real.pi*(m j : ℝ)+b j

/-- The periodic Sobolev form domain on the two-dimensional torus in the
periodic gauge. Each derivative is the L² realization of (D_j+b_j). -/
structure TransverseFormVector (b : Fin 2 → ℝ) where
  val : TransverseL2
  grad : Fin 2 → TransverseL2
  grad_coeff : ∀ j m, mFourierCoeff (grad j) m =
    (transverseMomentum b m j : ℂ)*mFourierCoeff val m

private def transverseCoefficientCLM (m : TransverseFrequency) : TransverseL2 →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : TransverseFrequency => ℂ) 2 m).comp
    (mFourierBasis (d := Fin 2)).repr.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] private theorem transverseCoefficientCLM_apply (m : TransverseFrequency) (u : TransverseL2) :
    transverseCoefficientCLM m u = mFourierCoeff u m := by
  rw [← mFourierBasis_repr]
  rfl

/-- Fourier characterization of periodic (H^1) on the genuine
two-dimensional torus. -/
def TransversePeriodicH1 (f : TransverseL2) : Prop :=
  ∀ j : Fin 2, Summable (fun m : TransverseFrequency =>
    ‖((2*Real.pi*(m j : ℝ) : ℝ) : ℂ)*mFourierCoeff f m‖^2)

theorem transverseFormVector_val_iff_periodicH1 (b : Fin 2 → ℝ) (f : TransverseL2) :
    (∃ u : TransverseFormVector b, u.val = f) ↔ TransversePeriodicH1 f := by
  constructor
  · rintro ⟨u,rfl⟩ j
    let g := u.grad j-(b j : ℂ) • u.val
    have he (m : TransverseFrequency) : mFourierCoeff g m =
        ((2*Real.pi*(m j : ℝ) : ℝ) : ℂ)*mFourierCoeff u.val m := by
      dsimp only [g]
      rw [← transverseCoefficientCLM_apply m,map_sub,map_smul]
      simp only [transverseCoefficientCLM_apply,smul_eq_mul,u.grad_coeff,transverseMomentum,Complex.ofReal_add]
      ring
    simpa only [he] using (hasSum_sq_mFourierCoeff g).summable
  · intro h
    let g (j : Fin 2) := synthesizeTransverse (fun m =>
      ((2*Real.pi*(m j : ℝ) : ℝ) : ℂ)*mFourierCoeff f m) (h j)
    refine ⟨⟨f,fun j => g j+(b j : ℂ) • f,?_⟩,rfl⟩
    intro j m
    rw [← transverseCoefficientCLM_apply m,map_add,map_smul]
    simp only [transverseCoefficientCLM_apply,smul_eq_mul,g,synthesizeTransverse_coeff,
      transverseMomentum,Complex.ofReal_add]
    ring

private theorem linkedMomentum_pad (b : Fin 2 → ℝ) (m : TransverseFrequency) (j : Fin 2) :
    momentum (linkedPhase b 0 0) (padTransverseFrequency m) j.succ = transverseMomentum b m j := by
  simp [momentum,linkedPhase,padTransverseFrequency,transverseMomentum]

/-- Extend a two-dimensional fibre vector by a constant axial profile. -/
def transverseFormLift (b : Fin 2 → ℝ) (u : TransverseFormVector b) : FormVector (linkedPhase b 0 0) where
  val := transverseL2Lift u.val
  grad := Fin.cases 0 (fun j => transverseL2Lift (u.grad j))
  grad_coeff i n := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cases_zero,← coefficientCLM_apply n (0 : CellL2),map_zero]
      by_cases hn : n 0 = 0
      · simp [momentum,hn]
      · rw [transverseL2Lift_coeff_off_axial_zero _ hn,mul_zero]
    · simp only [Fin.cases_succ]
      by_cases hn : n 0 = 0
      · rw [← padTransverseFrequency_of_zero hn,linkedMomentum_pad,transverseL2Lift_coeff_padding,
          transverseL2Lift_coeff_padding,u.grad_coeff]
      · rw [transverseL2Lift_coeff_off_axial_zero _ hn,transverseL2Lift_coeff_off_axial_zero _ hn,mul_zero]

/-- Compress a three-dimensional fibre vector to its axial-zero
component in the two-dimensional Sobolev form domain. -/
def transverseFormRestriction (b : Fin 2 → ℝ) (u : FormVector (linkedPhase b 0 0)) : TransverseFormVector b where
  val := transverseL2Restriction u.val
  grad j := transverseL2Restriction (u.grad j.succ)
  grad_coeff j m := by rw [transverseL2Restriction_coeff,transverseL2Restriction_coeff,u.grad_coeff,linkedMomentum_pad]

theorem formVector_eq_of_val_eq {k : Phase} {v u : FormVector k} (h : v.val = u.val) : v = u := by
  have hg : v.grad = u.grad := by
    funext j
    apply cellL2_ext
    intro n
    rw [v.grad_coeff,u.grad_coeff,h]
  cases v
  cases u
  cases h
  cases hg
  rfl

theorem transverseFormLift_restriction (b : Fin 2 → ℝ) (u : FormVector (linkedPhase b 0 0))
    (hu : ∀ n : Index, n 0 ≠ 0 → mFourierCoeff u.val n = 0) :
    transverseFormLift b (transverseFormRestriction b u) = u := by
  apply formVector_eq_of_val_eq
  exact transverseL2Lift_restriction u.val hu

private theorem fibreChart_fixed_iff_axialZero (b : Fin 2 → ℝ) (u : formGraph 0) :
    passiveMeanGraph {0} 0 u = u ↔
      ∀ n : Index, n 0 ≠ 0 → mFourierCoeff (fibreChart (linkedPhase b 0 0) u).val n = 0 := by
  rw [chart_value]
  have h : passiveMeanGraph {0} 0 u = u ↔
      passiveMeanL2 {0} (formGraphValue 0 u) = formGraphValue 0 u := by
    constructor
    · intro he
      rw [← passiveMeanGraph_value,he]
    · intro he
      apply sub_eq_zero.mp
      apply formGraph_zero_of_value_zero
      rw [map_sub,passiveMeanGraph_value,he,sub_self]
  rw [h,passiveMeanL2_eq_self_iff]
  simp only [passiveMeanMode_axial_iff]

/-- The lifted two-dimensional form domain is exactly the range of the
axial-zero projection after passing to the shifted fibre chart. -/
theorem transverseFibreChart_range (b : Fin 2 → ℝ) (u : formGraph 0) :
    passiveMeanGraph {0} 0 u = u ↔
      ∃ v : TransverseFormVector b, fibreChart (linkedPhase b 0 0) u = transverseFormLift b v := by
  rw [fibreChart_fixed_iff_axialZero]
  constructor
  · intro h
    exact ⟨_,(transverseFormLift_restriction b _ h).symm⟩
  · rintro ⟨v,hv⟩ n hn
    rw [hv]
    exact transverseL2Lift_coeff_off_axial_zero v.val hn

private def transverseMaterialPairing (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (y : TransverseCell) (v u : Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ j, (G y i j : ℂ)*inner ℂ (v i) (u j)

/-- The weak Floquet form on the two-dimensional periodic cell. -/
def transverseWeakForm (G : TransverseCell → Fin 2 → Fin 2 → ℝ) {b : Fin 2 → ℝ}
    (v u : TransverseFormVector b) : ℂ :=
  ∫ y, transverseMaterialPairing G y (fun i => v.grad i y) (fun j => u.grad j y)

private theorem transverseMaterialPairing_integrable (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) {b : Fin 2 → ℝ}
    (v u : TransverseFormVector b) :
    Integrable (fun y => transverseMaterialPairing G y (fun i => v.grad i y) (fun j => u.grad j y)) := by
  unfold transverseMaterialPairing
  refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
  let M : C(TransverseCell,ℂ) := ⟨fun y => (G y i j : ℂ), Complex.continuous_ofReal.comp (hG i j)⟩
  exact (L2.integrable_inner (𝕜 := ℂ) (v.grad i) (u.grad j)).bdd_mul M.continuous.aestronglyMeasurable
    (Eventually.of_forall M.norm_coe_le_norm)

private theorem stationaryField_transverse_pairing (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (x : Cell)
    (v u : Fin 3 → ℂ) :
    pairing (stationaryField (fun _ => 0) G 0) x v u =
      transverseMaterialPairing G (transversePoint x) (fun i => v i.succ) (fun j => u j.succ) := by
  have hA (i j : Fin 3) : stationaryField (fun _ => 0) G 0 x i j =
      Fin.cases 0 (fun l => Fin.cases 0 (fun q => G (transversePoint x) l q) j) i := by
    refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j <;>
      simp [stationaryField,horizontalLift,ite_mul,mul_ite]
  simp [pairing,hA,transverseMaterialPairing,Fin.sum_univ_succ]

/-- The physical weak form of the padded coefficient equals the genuine
two-dimensional weak form under the constant-in-axis lift. -/
theorem transverseWeakForm_lift (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) {b : Fin 2 → ℝ}
    (v u : TransverseFormVector b) :
    weakForm (stationaryField (fun _ => 0) G 0) (transverseFormLift b v) (transverseFormLift b u) =
      transverseWeakForm G v u := by
  let F := fun y => transverseMaterialPairing G y (fun i => v.grad i y) (fun j => u.grad j y)
  have hF : Integrable F := transverseMaterialPairing_integrable G hG v u
  have hp := transversePoint_measurePreserving
  calc
    _ = ∫ x, F (transversePoint x) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => transverseL2Lift_ae (v.grad i)),
        ae_all_iff.mpr (fun j => transverseL2Lift_ae (u.grad j))] with x hv hu
      simp only [stationaryField_transverse_pairing,transverseFormLift,Fin.cases_succ,hv,hu,F]
    _ = ∫ y, F y ∂Measure.map transversePoint volume :=
      (integral_map hp.aemeasurable (by rw [hp.map_eq]; exact hF.aestronglyMeasurable)).symm
    _ = _ := by rw [hp.map_eq]; rfl

/-- Eigenvalue presence for the actual transverse two-dimensional weak
pencil, with every periodic H¹ function available as a test. -/
def TransverseWeakPresent (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (E : ℝ) : Prop :=
  ∃ u : TransverseFormVector b, u.val ≠ 0 ∧ ∀ v : TransverseFormVector b,
    transverseWeakForm G v u = (E : ℂ)*inner ℂ v.val u.val

private theorem transverseFormLift_val_nonzero (b : Fin 2 → ℝ) (u : TransverseFormVector b) :
    (transverseFormLift b u).val ≠ 0 ↔ u.val ≠ 0 := by
  change transverseL2Lift u.val ≠ 0 ↔ u.val ≠ 0
  rw [← map_zero transverseL2Lift]
  exact not_congr transverseL2Lift.injective.eq_iff

/-- The project’s zero-axial weak pencil has exactly the same eigenvalue
presence predicate as the two-dimensional Floquet form. -/
theorem transversePresent_iff_transverseWeakPresent
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (b : Fin 2 → ℝ) (E : ℝ) :
    TransversePresent G b E ↔ TransverseWeakPresent G b E := by
  let k := linkedPhase b 0 0
  constructor
  · rintro ⟨u,hu,hu₀,htest⟩
    obtain ⟨w,hw⟩ := (transverseFibreChart_range b u).mp hu₀
    have hw₀ : w.val ≠ 0 := by
      apply (transverseFormLift_val_nonzero b w).mp
      rw [← hw,chart_value]
      exact fun hv => hu (formGraph_zero_of_value_zero 0 u hv)
    refine ⟨w,hw₀,fun v => ?_⟩
    let v₀ := (fibreChart k).symm (transverseFormLift b v)
    have hv₀ : passiveMeanGraph {0} 0 v₀ = v₀ :=
      (transverseFibreChart_range b v₀).mpr ⟨v,(fibreChart k).apply_symm_apply _⟩
    have hv : fibreChart k v₀ = transverseFormLift b v := (fibreChart k).apply_symm_apply _
    have he := htest v₀ hv₀
    simp only [zero_apply,inner_zero_right,add_zero,one_apply_eq_self] at he
    rw [← chart_value k v₀,← chart_value k u,hv,hw,transverseWeakForm_lift G hG] at he
    exact he.trans (congrArg ((E : ℂ)*·) (transverseL2Lift.inner_map_map v.val w.val))
  · rintro ⟨w,hw,htest⟩
    let u := (fibreChart k).symm (transverseFormLift b w)
    have hu : fibreChart k u = transverseFormLift b w := (fibreChart k).apply_symm_apply _
    have hu₀ : passiveMeanGraph {0} 0 u = u := (transverseFibreChart_range b u).mpr ⟨w,hu⟩
    have hnonzero : u ≠ 0 := by
      intro hz
      apply (transverseFormLift_val_nonzero b w).mpr hw
      rw [← hu,chart_value,hz,map_zero]
    refine ⟨u,hnonzero,hu₀,fun v hv => ?_⟩
    obtain ⟨z,hz⟩ := (transverseFibreChart_range b v).mp hv
    simp only [zero_apply,inner_zero_right,add_zero,one_apply_eq_self]
    rw [← chart_value k v,← chart_value k u,hz,hu,transverseWeakForm_lift G hG]
    exact (htest z).trans (congrArg ((E : ℂ)*·) (transverseL2Lift.inner_map_map z.val w.val).symm)

end PeriodicAcoustic.Class35
