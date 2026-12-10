import PeriodicAcoustic.Class44OmittedRowLevels

/-! Bounds and first-mode limits of optical-coordinate profiles transfer
to every exact omitted matrix row through axial averaging. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class44

open Class37 Class39 Class43

private theorem omittedPairLevel_bound (N : ℕ) (s : ℂ) (f g : C(Cell, ℂ)) (r m : ℤ)
    {Bf Bg : ℝ} (hf : ∀ x, ‖f x‖ ≤ Bf) (hg : ∀ x, ‖g x‖ ≤ Bg)
    (z : UnitAddCircle × UnitAddCircle) :
    ‖omittedPairLevel N s f g r m z‖ ≤
      ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖*Bf+Bg := by
  let c := class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m
  let w : C(UnitAddCircle,ℂ) := fourier (-(r-m))
  have hBf : 0 ≤ Bf := (norm_nonneg _).trans (hf 0)
  have hBg : 0 ≤ Bg := (norm_nonneg _).trans (hg 0)
  have hw : ‖w‖ = 1 := fourier_norm _
  unfold omittedPairLevel
  split_ifs
  · change ‖c * axialWeightedRow w f z + axialWeightedRow w g z‖ ≤ ‖c‖*Bf+Bg
    calc
      _ ≤ ‖c * axialWeightedRow w f z‖ + ‖axialWeightedRow w g z‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        have hf' : ‖axialWeightedRow w f z‖ ≤ Bf := by
          simpa only [hw,one_mul] using norm_axialWeightedRow_le w f hf z
        have hg' : ‖axialWeightedRow w g z‖ ≤ Bg := by
          simpa only [hw,one_mul] using norm_axialWeightedRow_le w g hg z
        exact add_le_add (mul_le_mul_of_nonneg_left hf' (norm_nonneg _)) hg'
  · simp only [ContinuousMap.zero_apply,norm_zero]
    positivity

private theorem omittedPairLevel_hasDerivAt (N : ℕ) (s : ℂ)
    (f f' g g' : C(Cell, ℂ)) (r m : ℤ)
    (hf : ∀ (u X : UnitAddCircle) (t : ℝ), HasDerivAt
      (fun v : ℝ => f ![u,X,(v : UnitAddCircle)]) (f' ![u,X,(t : UnitAddCircle)]) t)
    (hg : ∀ (u X : UnitAddCircle) (t : ℝ), HasDerivAt
      (fun v : ℝ => g ![u,X,(v : UnitAddCircle)]) (g' ![u,X,(t : UnitAddCircle)]) t)
    (X : UnitAddCircle) (t : ℝ) :
    HasDerivAt (fun v : ℝ => omittedPairLevel N s f g r m (X,(v : UnitAddCircle)))
      (omittedPairLevel N s f' g' r m (X,(t : UnitAddCircle))) t := by
  by_cases h : IsOmittedAxialPair N r m
  · simp only [omittedPairLevel,ite_eq_left h,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact ((axialWeightedRow_hasDerivAt _ f f' hf X t).const_mul _).add
      (axialWeightedRow_hasDerivAt _ g g' hg X t)
  · simpa only [omittedPairLevel,ite_eq_right h,ContinuousMap.zero_apply] using (hasDerivAt_const t (0:ℂ))

private theorem fourierCoeff_row_add_smul (e f : C(UnitAddCircle × UnitAddCircle,ℂ))
    (c : ℂ) (h : ℤ) (z : UnitAddCircle) :
    rowFourierCoefficient (c • e + f) h z = c * rowFourierCoefficient e h z + rowFourierCoefficient f h z := by
  let E (X : UnitAddCircle) := e (X,z)
  let F (X : UnitAddCircle) := f (X,z)
  have hE : Continuous (c • E) := (e.continuous.comp (continuous_id.prodMk continuous_const)).const_smul _
  have hF : Continuous F := f.continuous.comp (continuous_id.prodMk continuous_const)
  let μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)
  have hEi : Integrable (c • E) μ := hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFi : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [rowFourierCoefficient_apply]
  change fourierCoeff (c • E + F) h = c * fourierCoeff E h + fourierCoeff F h
  rw [fourierCoeff.add hEi hFi]
  simp only [Pi.add_apply, fourierCoeff.const_smul, smul_eq_mul]

private theorem omittedPairLevel_mode_tendstoUniformly {ι : Type*} (l : Filter ι)
    (N : ℕ) (s : ℂ) (f g : ι → C(Cell,ℂ)) (r m h : ℤ)
    (hf : TendstoUniformly (fun j p => firstTransverseMode (f j) h p) 0 l)
    (hg : TendstoUniformly (fun j p => firstTransverseMode (g j) h p) 0 l) :
    TendstoUniformly (fun j z => rowFourierCoefficient (omittedPairLevel N s (f j) (g j) r m) h z) 0 l := by
  by_cases ho : IsOmittedAxialPair N r m
  · let c := class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m
    let w : C(UnitAddCircle,ℂ) := fourier (-(r-m))
    have hF := tendstoUniformly_rowFourierCoefficient_axialWeightedRow l w f h hf
    have hG := tendstoUniformly_rowFourierCoefficient_axialWeightedRow l w g h hg
    simp only [omittedPairLevel,ite_eq_left ho,fourierCoeff_row_add_smul]
    change TendstoUniformly (fun j z => c * rowFourierCoefficient (axialWeightedRow w (f j)) h z +
      rowFourierCoefficient (axialWeightedRow w (g j)) h z) 0 l
    rw [Metric.tendstoUniformly_iff] at hF hG ⊢
    intro ε hε
    let A := ‖c‖+1
    have hA : 0 < A := by dsimp [A]; positivity
    let η := ε/(2*A)
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [hF η hη,hG η hη] with j hj hj'
    intro z
    specialize hj z
    specialize hj' z
    simp only [Pi.zero_apply,dist_zero_left] at hj hj' ⊢
    calc
      _ ≤ ‖c * rowFourierCoefficient (axialWeightedRow w (f j)) h z‖ +
          ‖rowFourierCoefficient (axialWeightedRow w (g j)) h z‖ := norm_add_le _ _
      _ ≤ ‖c‖*η+η := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hj.le (norm_nonneg _)) hj'.le
      _ = A*η := by dsimp [A]; ring
      _ < ε := by
        dsimp [η]
        calc
          A * (ε/(2*A)) = ε/2 := by field_simp
          _ < ε := by linarith
  · have hz (j : ι) (z : UnitAddCircle) :
        rowFourierCoefficient (omittedPairLevel N s (f j) (g j) r m) h z = 0 := by
      simp only [omittedPairLevel,ite_eq_right ho,rowFourierCoefficient_apply,ContinuousMap.zero_apply]
      simp [fourierCoeff]
    simp_rw [hz]
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ => by simpa using hε

/-- Supremum caps and uniform fixed-mode cancellation of the complex
axial profiles supply the four derivative rows required by the common
physical shell phase selection. -/
theorem exists_layeredOmittedPairRow_levels_of_axialProfiles {ι : Type*} (l : Filter ι)
    (N : ℕ) (s : ℂ) (rows : Finset ℤ)
    (d U : ι → Cell → ℝ) (hd : ∀ j, Continuous (d j)) (hU : ∀ j, Continuous (U j))
    (f g : ι → Fin 4 → C(Cell,ℂ)) (Bf Bg : Fin 4 → ℝ)
    (hf₀ : ∀ i x, f i 0 x = (d i x : ℂ)) (hg₀ : ∀ i x, g i 0 x = (U i x : ℂ))
    (hfD : ∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun v : ℝ => f i k.castSucc ![u,X,(v : UnitAddCircle)])
        (f i k.succ ![u,X,(t : UnitAddCircle)]) t)
    (hgD : ∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun v : ℝ => g i k.castSucc ![u,X,(v : UnitAddCircle)])
        (g i k.succ ![u,X,(t : UnitAddCircle)]) t)
    (hfB : ∀ i k x, ‖f i k x‖ ≤ Bf k) (hgB : ∀ i k x, ‖g i k x‖ ≤ Bg k)
    (hfVan : ∀ h (k : Fin 3), TendstoUniformly
      (fun i p => firstTransverseMode (f i k.castSucc) h p) 0 l)
    (hgVan : ∀ h (k : Fin 3), TendstoUniformly
      (fun i p => firstTransverseMode (g i k.castSucc) h p) 0 l) :
    ∃ (e : ι → (↥rows × ↥rows) → Fin 4 → UnitAddCircle × UnitAddCircle → ℂ)
      (M : (↥rows × ↥rows) → Fin 4 → ℝ),
      (∀ i r k, Continuous (e i r k)) ∧
      (∀ i r (z X : UnitAddCircle), e i r 0 (z,X) =
        layeredOmittedPairRow N s (d i) (U i) (hd i) (hU i) r.1.val r.2.val (X,z)) ∧
      (∀ i r (k : Fin 3) (t : ℝ) (X : UnitAddCircle),
        HasDerivAt (fun v : ℝ => e i r k.castSucc ((v : UnitAddCircle),X))
          (e i r k.succ ((t : UnitAddCircle),X)) t) ∧
      (∀ i r k z X, ‖e i r k (z,X)‖ ≤ M r k) ∧
      (∀ r h (k : Fin 3), TendstoUniformly
        (fun i z => fourierCoeff (fun X => e i r k.castSucc (z,X)) h) 0 l) := by
  refine ⟨fun i r k p => omittedPairLevel N s (f i k) (g i k) r.1.val r.2.val (p.2,p.1),
    fun r k => ‖class39ShiftedAxialMomentum s r.1.val * class39ShiftedAxialMomentum s r.2.val‖*Bf k+Bg k,
    fun i r k => (omittedPairLevel N s (f i k) (g i k) r.1.val r.2.val).continuous.comp continuous_swap,
    ?_,?_,?_,?_⟩
  · intro i r z X
    have hf : f i 0 = ⟨fun x => (d i x : ℂ),Complex.continuous_ofReal.comp (hd i)⟩ :=
      ContinuousMap.ext (hf₀ i)
    have hg : g i 0 = ⟨fun x => (U i x : ℂ),Complex.continuous_ofReal.comp (hU i)⟩ :=
      ContinuousMap.ext (hg₀ i)
    change omittedPairLevel N s (f i 0) (g i 0) _ _ (X,z) = _
    rw [layeredOmittedPairRow_eq_omittedPairLevel,hf,hg]
  · intro i r k t X
    exact omittedPairLevel_hasDerivAt N s _ _ _ _ _ _ (hfD i k) (hgD i k) X t
  · intro i r k z X
    exact omittedPairLevel_bound N s _ _ _ _ (hfB i k) (hgB i k) (X,z)
  · intro r h k
    simpa only [rowFourierCoefficient_apply] using
      omittedPairLevel_mode_tendstoUniformly l N s (fun i => f i k.castSucc) (fun i => g i k.castSucc)
        r.1.val r.2.val h (hfVan h k) (hgVan h k)

end PeriodicAcoustic.Class44
