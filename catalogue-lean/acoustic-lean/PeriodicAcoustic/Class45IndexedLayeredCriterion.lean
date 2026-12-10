import PeriodicAcoustic.Class39PhysicalCriterion
import PeriodicAcoustic.Class41LayeredReference
import PeriodicAcoustic.Class41LayeredTraceTails

/-! The layered omission criterion with index-dependent axial references
and stationary optical scalar corrections subject to common bounds. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class45

open Class31 Class35 Class37 Class38 Class39 Class41 Class43

private theorem layered_rowCap_le
    (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (W : CellL2 →L[ℂ] CellL2)
    {M M₁ : ℝ} (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁)
    (hcap : ∀ x, |α x| ≤ M)
    (hmomentum : ∀ x, ‖scalarMomentum 0 (fun y => (α y : ℂ)) x‖ ≤ M₁) :
    smoothAxialRowCap J s α hα hαs W ≤
      M*(2*Real.pi*J+‖s‖)^2+M₁*(2*Real.pi*J+‖s‖)+‖W‖ := by
  unfold smoothAxialRowCap
  refine add_le_add ?_ le_rfl
  exact add_le_add
    (mul_le_mul_of_nonneg_right (axialProfileMultiplier_opNorm_le_cap α hα hM hcap) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (smoothL2Mul_opNorm_le_of_pointwise _ _ hM₁ hmomentum)
      (by positivity))

set_option maxHeartbeats 1600000 in
/-- Uniform shell clearance implies real omission while the axial reference
and its bounded stationary correction may both vary with the family index. -/
theorem eventually_exists_realOmission_of_indexedLayeredReference
    {ι : Type*} (l : Filter ι) (S : ι → Set ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (α : ι → Cell → ℝ) (hα : ∀ j, Continuous (α j))
    (hαs : ∀ j, SmoothPeriodicScalar (fun x => (α j x : ℂ)))
    (αref : ι → Cell → ℝ) (hαref : ∀ j, Continuous (αref j))
    (hαrefs : ∀ j, SmoothPeriodicScalar (fun x => (αref j x : ℂ)))
    {a a₀ A A₁ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀) (hA₀ : 0 ≤ A) (hA₁₀ : 0 ≤ A₁)
    (hFloor : ∀ j x, a ≤ α j x) (hFloorRef : ∀ j x, a₀ ≤ αref j x)
    (hCap : ∀ j x, |α j x| ≤ A) (hCapRef : ∀ j x, |αref j x| ≤ A)
    (hDerivative : ∀ j x, ‖scalarMomentum 0 (fun y => (α j y : ℂ)) x‖ ≤ A₁)
    (hDerivativeRef : ∀ j x, ‖scalarMomentum 0 (fun y => (αref j y : ℂ)) x‖ ≤ A₁)
    (e : ℤ → ℝ) (he : ∀ k, 0 ≤ e k) (hMoment : Summable (fun k : ℤ => |(k:ℝ)|^2*e k))
    (hLag : ∀ j r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier (α j) (hα j) u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (N : ℕ) (hN : axialSameSignError N e ≤ a) (hRadius : a₀ ≤ a*((N:ℝ)+1)-A)
    (hA : ∀ j, BoundedField (stationaryField (α j) G 0))
    (hAref : ∀ j, BoundedField (stationaryField (αref j) G 0))
    (hB₀ : BoundedField (stationaryField 0 G 0))
    (W : ι → CellL2 →L[ℂ] CellL2) (V : ι → CellL2 →L[ℂ] CellL2)
    (hW : ∀ j, IsSelfAdjoint (W j)) (hV : ∀ j, IsSelfAdjoint (V j))
    {Wmax Vmax : ℝ} (hWmax₀ : 0 ≤ Wmax) (hVmax₀ : 0 ≤ Vmax)
    (hWmax : ∀ j, ‖W j‖ ≤ Wmax) (hVmax : ∀ j, ‖V j‖ ≤ Vmax)
    {τ : ℝ} (hτ : 0 < τ)
    (Ω : ι → ℤ → ℤ → CellL2 →L[ℂ] CellL2)
    (q : ℤ → ℝ) (hq : ∀ k, 0 ≤ q k) (hqs : Summable q)
    (Q₀ : ι → CellL2 →L[ℂ] CellL2) :
    let ρ := (τ*(2*Real.pi*a₀))⁻¹
    (∀ j k r, r ∈ omittedAxialLagRows N k → ‖projectedAxialBlock (Ω j) r (r-k)‖ ≤ q k) →
    (∀ j, 4*ρ*‖Q₀ j‖ ≤ 1/4) →
    (∀ j E (b : TransversePhase) (v u : formGraph 0),
      let Tout := complexPencilWithPotential (stationaryField (α j) G 0) (hA j) E (W j+V j)
        (halfShiftPhase b τ)
      let Tin := complexPencilWithPotential (stationaryField (αref j) G 0) (hAref j) E (V j) (halfShiftPhase b τ)
      inner ℂ v (Tout u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
        inner ℂ (formGraphValue 0 v)
          (omittedAxialOperator N (Ω j) (formGraphValue 0 u)+Q₀ j (formGraphValue 0 u))) →
    (∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
      ∀ᶠ j in l, ∀ E ∈ S j, ∃ (b : TransversePhase) (ap : ℝ)
        (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
      let χ := finitePaddedShellProjection rows
        (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
      ‖χ.comp ((finiteOmittedAxialMatrix N rows (Ω j)).comp χ)‖ ≤ δ) →
    ∀ᶠ j in l, ∀ E ∈ S j, ∃ k : Phase,
      ¬ PresentWithPotential (stationaryField (α j) G 0) (W j+V j) k E := by
  dsimp only
  intro hΩ hQ₀ hCross hClear
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  let ρ := (τ*(2*Real.pi*a₀))⁻¹
  let η := (16*ρ)⁻¹
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨M,hM⟩ := exists_uniform_finiteOmittedAxialMatrix_tail_lt N q hq hqs hη
  let rows := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
  let J := N+M
  have hRows (r : ℤ) (hr : r ∈ rows) : |r| ≤ (J:ℤ) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hr
    apply abs_le.mpr
    simp only [J,Nat.cast_add]
    omega
  let K (j : ι) := finiteOmittedAxialMatrix N rows (Ω j)
  let Q (j : ι) := omittedAxialOperator N (Ω j)-K j+Q₀ j
  let P := finiteAxialTrace rows
  let B := ∑' k, q k
  have hB : 0 ≤ B := tsum_nonneg hq
  have hK (j : ι) : ‖K j‖ ≤ B ∧ P.comp ((K j).comp P) = K j :=
    finiteOmittedAxialMatrix_bound_supported N rows (Ω j) q hq hqs (hΩ j)
  have hQ (j : ι) : 4*ρ*‖Q j‖ ≤ 1/2 := by
    have ht : ‖omittedAxialOperator N (Ω j)-K j‖ < η := hM (Ω j) (hΩ j)
    have hηρ : (4*ρ)*η = 1/4 := by dsimp only [η]; field_simp [hρ.ne']; ring
    calc
      _ ≤ 4*ρ*(‖omittedAxialOperator N (Ω j)-K j‖+‖Q₀ j‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ 4*ρ*(η+‖Q₀ j‖) :=
        mul_le_mul_of_nonneg_left (add_le_add ht.le le_rfl) (by positivity)
      _ = 1/4+4*ρ*‖Q₀ j‖ := by rw [mul_add,hηρ]
      _ ≤ _ := by linarith only [hQ₀ j]
  let D := A*(2*Real.pi*J+‖s‖)^2+A₁*(2*Real.pi*J+‖s‖)+Wmax+Vmax
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let H₀ := Real.sqrt (rows.card:ℝ)*(1+D*ρ)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  obtain ⟨L,hL,δ,hδ,hInject⟩ := exists_shell_threshold_for_halfShiftReference_injective hρ hB hH₀
  filter_upwards [hClear rows hL hδ] with j hj
  intro E hES
  obtain ⟨b,ap,hell,hb⟩ := hj E hES
  let Qshell (r : ℤ) := (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection
  let χ := finitePaddedShellProjection rows Qshell
  have hχNorm : ‖χ‖ ≤ 1 := by
    apply finitePaddedShellProjection_norm_le
    intro r _
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [one_mul] using Submodule.norm_starProjection_apply_le _ u
  have hχK : ‖χ.comp ((K j).comp χ)‖ ≤ δ := hb
  obtain ⟨Y,Y',hY,_,hR,hRAdj,hRow,hRow'⟩ :=
    exists_layeredHalfShiftReferenceInverse (α j) (αref j) (hα j) (hαref j) ha ha₀ (hFloor j) (hCap j)
      (hFloorRef j) e he hMoment (hLag j) G hG hGsym hGpos b (hA j) (hAref j) hB₀ E hτ (W j) (V j)
      (hW j) (hV j) hN hRadius
  let R := (formGraphValue 0).comp Y
  let R' := (formGraphValue 0).comp Y'
  have hs' : conj s = (Real.pi:ℂ)+((-τ:ℝ):ℂ)*Complex.I := by
    simp only [s,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  have htails := layeredHalfShiftReference_bothTails_opNorm_le (α j) (αref j) (hα j) (hαref j)
    (hαs j) (hαrefs j) G hG hGsym b 0 (hA j) (hAref j) hB₀ E s (W j) (V j) N rows hRows ap hap₀ hell
    hρ.le hL R R' hRAdj hRow (by rw [hs']; exact hRow')
  have hCapOut : smoothAxialRowCap J s (α j) (hα j) (hαs j) (W j+V j) ≤ D := by
    refine (layered_rowCap_le J s (α j) (hα j) (hαs j) (W j+V j) hA₀ hA₁₀
      (hCap j) (hDerivative j)).trans ?_
    unfold D
    rw [add_assoc _ Wmax]
    exact add_le_add le_rfl ((norm_add_le (W j) (V j)).trans (add_le_add (hWmax j) (hVmax j)))
  have hCapIn : smoothAxialRowCap J s (αref j) (hαref j) (hαrefs j) (V j) ≤ D := by
    refine (layered_rowCap_le J s (αref j) (hαref j) (hαrefs j) (V j) hA₀ hA₁₀
      (hCapRef j) (hDerivativeRef j)).trans ?_
    unfold D
    linarith only [hWmax₀,hVmax j]
  have hBound : Real.sqrt (rows.card:ℝ)*
      (1+max (smoothAxialRowCap J s (α j) (hα j) (hαs j) (W j+V j))
        (smoothAxialRowCap J s (αref j) (hαref j) (hαrefs j) (V j))*ρ)/L ≤ H₀/L := by
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (max_le hCapOut hCapIn) hρ.le))
      (Real.sqrt_nonneg _)
  let Tout := complexPencilWithPotential (stationaryField (α j) G 0) (hA j)
    E (W j+V j) (halfShiftPhase b τ)
  let Tin := complexPencilWithPotential (stationaryField (αref j) G 0) (hAref j) E (V j) (halfShiftPhase b τ)
  have hIdentity (v u : formGraph 0) :
      inner ℂ v (Tout u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
        inner ℂ (formGraphValue 0 v) (K j (formGraphValue 0 u)+Q j (formGraphValue 0 u)) := by
    have heq : K j (formGraphValue 0 u)+Q j (formGraphValue 0 u) =
        omittedAxialOperator N (Ω j) (formGraphValue 0 u)+Q₀ j (formGraphValue 0 u) := by
      simp only [Q,add_apply,sub_apply]
      abel
    rw [heq]
    exact hCross j E b v u
  have hinjective : Function.Injective Tout := hInject hY (K j) P χ (Q j)
    hR (hK j).1 (finiteAxialTrace_norm_le rows) hχNorm (hK j).2 hχK
    (htails.2.trans hBound) (htails.1.trans hBound) (hQ j) hIdentity
  have hc := stationaryField_continuous (α j) G 0 (hα j) hG
  obtain ⟨a',ha',hell'⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive (α j) G 0 (fun x => ha.trans_le (hFloor j x)) hGpos)
  exact exists_real_omission_of_complexPotential_injective _ (hA j) ha' hell'
    (W j+V j) E (halfShiftPhase b τ) hinjective

end PeriodicAcoustic.Class45
