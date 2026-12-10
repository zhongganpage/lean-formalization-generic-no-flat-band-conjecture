import PeriodicAcoustic.Class44AxialRowAverage

/-! A fixed change of the axial circle coordinate preserves vertical
derivatives and the first transverse Fourier mode at every level. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class44

attribute [local instance] circleHaarMeasureSpace

/-- Change only the axial circle coordinate and multiply by a fixed
weight in that coordinate. -/
def axialWeightedPullback (w : C(UnitAddCircle,ℂ))
    (q : C(UnitAddCircle,UnitAddCircle)) (f : C(Cell,ℂ)) : C(Cell,ℂ) := by
  let P (x : Cell) : Cell := ![q (x 0), x 1, x 2]
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact q.continuous.comp (continuous_apply 0)
    · exact continuous_apply 1
    · exact continuous_apply 2
  exact ⟨fun x => w (x 0) * f (P x),
    (w.continuous.comp (continuous_apply 0)).mul (f.continuous.comp hP)⟩

@[simp]
theorem axialWeightedPullback_apply (w : C(UnitAddCircle,ℂ))
    (q : C(UnitAddCircle,UnitAddCircle)) (f : C(Cell,ℂ)) (x : Cell) :
    axialWeightedPullback w q f x = w (x 0) * f ![q (x 0), x 1, x 2] := rfl

/-- The compact-circle sup norm of the weight multiplies any uniform
pointwise cap for the input. -/
theorem norm_axialWeightedPullback_le (w : C(UnitAddCircle,ℂ))
    (q : C(UnitAddCircle,UnitAddCircle)) (f : C(Cell,ℂ))
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (x : Cell) :
    ‖axialWeightedPullback w q f x‖ ≤ ‖w‖*B := by
  rw [axialWeightedPullback_apply,norm_mul]
  exact mul_le_mul (w.norm_coe_le_norm _) (hB _) (norm_nonneg _) (norm_nonneg _)

/-- In particular the whole pullback is bounded in the compact sup
norm by the product of the weight and input sup norms. -/
theorem norm_axialWeightedPullback_sup_le (w : C(UnitAddCircle,ℂ))
    (q : C(UnitAddCircle,UnitAddCircle)) (f : C(Cell,ℂ)) :
    ‖axialWeightedPullback w q f‖ ≤ ‖w‖*‖f‖ := by
  exact (ContinuousMap.norm_le (axialWeightedPullback w q f) (by positivity)).mpr
    (norm_axialWeightedPullback_le w q f f.norm_coe_le_norm)

/-- The axial pullback and weight act on each first transverse mode
with the same change of axial coordinate and scalar factor. -/
theorem firstTransverseMode_axialWeightedPullback (w : C(UnitAddCircle,ℂ))
    (q : C(UnitAddCircle,UnitAddCircle)) (f : C(Cell,ℂ))
    (h : ℤ) (p : UnitAddCircle × UnitAddCircle) :
    firstTransverseMode (axialWeightedPullback w q f) h p =
      w p.1 * firstTransverseMode f h (q p.1,p.2) := by
  unfold firstTransverseMode
  change fourierCoeff (w p.1 • (fun X : UnitAddCircle => f ![q p.1,X,p.2])) h =
    w p.1 * fourierCoeff (fun X : UnitAddCircle => f ![q p.1,X,p.2]) h
  rw [fourierCoeff.const_smul]
  rfl

/-- Vertical differentiation leaves the axial multiplier and changed
axial coordinate fixed. -/
theorem axialWeightedPullback_hasDerivAt (w : C(UnitAddCircle,ℂ))
    (q : C(UnitAddCircle,UnitAddCircle)) (f g : C(Cell,ℂ))
    (hfg : ∀ (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun s : ℝ => f ![u,X,(s : UnitAddCircle)]) (g ![u,X,(t : UnitAddCircle)]) t)
    (u X : UnitAddCircle) (t : ℝ) :
    HasDerivAt (fun s : ℝ => axialWeightedPullback w q f ![u,X,(s : UnitAddCircle)])
      (axialWeightedPullback w q g ![u,X,(t : UnitAddCircle)]) t := by
  exact (hfg (q u) X t).const_mul (w u)

/-- Uniform cancellation of a fixed first mode is preserved by the
fixed axial weighted pullback. -/
theorem tendstoUniformly_firstTransverseMode_axialWeightedPullback {ι : Type*}
    (l : Filter ι) (w : C(UnitAddCircle,ℂ)) (q : C(UnitAddCircle,UnitAddCircle))
    (f : ι → C(Cell,ℂ)) (h : ℤ)
    (hVan : TendstoUniformly (fun i p => firstTransverseMode (f i) h p) 0 l) :
    TendstoUniformly (fun i p => firstTransverseMode (axialWeightedPullback w q (f i)) h p) 0 l := by
  rw [Metric.tendstoUniformly_iff] at hVan ⊢
  intro ε hε
  let A := ‖w‖+1
  have hA : 0 < A := by dsimp only [A]; positivity
  let δ := ε/(2*A)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hVan δ hδ] with i hi
  intro p
  rw [Pi.zero_apply,dist_zero_left,firstTransverseMode_axialWeightedPullback,norm_mul]
  have hm : ‖firstTransverseMode (f i) h (q p.1,p.2)‖ ≤ δ := by
    simpa only [Pi.zero_apply,dist_zero_left] using (hi (q p.1,p.2)).le
  have hw : ‖w p.1‖ ≤ A := (w.norm_coe_le_norm _).trans (by dsimp only [A]; linarith)
  refine (mul_le_mul hw hm (norm_nonneg _) hA.le).trans_lt ?_
  have he : A*δ = ε/2 := by dsimp only [δ]; field_simp
  exact he.trans_lt (half_lt_self hε)

/-- The weighted pullback transfers the four vertical snapshots and
their first-mode limits in the exact shape needed for omitted rows. -/
theorem axialWeightedPullback_profiles {ι : Type*} (l : Filter ι)
    (w : C(UnitAddCircle,ℂ)) (q : C(UnitAddCircle,UnitAddCircle))
    (f : ι → Fin 4 → C(Cell,ℂ)) (B : Fin 4 → ℝ)
    (hfD : ∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun v : ℝ => f i k.castSucc ![u,X,(v : UnitAddCircle)])
        (f i k.succ ![u,X,(t : UnitAddCircle)]) t)
    (hfB : ∀ i k x, ‖f i k x‖ ≤ B k)
    (hfVan : ∀ h (k : Fin 3), TendstoUniformly
      (fun i p => firstTransverseMode (f i k.castSucc) h p) 0 l) :
    let g (i : ι) (k : Fin 4) := axialWeightedPullback w q (f i k)
    (∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun v : ℝ => g i k.castSucc ![u,X,(v : UnitAddCircle)])
        (g i k.succ ![u,X,(t : UnitAddCircle)]) t) ∧
    (∀ i k x, ‖g i k x‖ ≤ ‖w‖*B k) ∧
    (∀ h (k : Fin 3), TendstoUniformly
      (fun i p => firstTransverseMode (g i k.castSucc) h p) 0 l) :=
  ⟨fun i k => axialWeightedPullback_hasDerivAt w q _ _ (hfD i k),
    fun i k => norm_axialWeightedPullback_le w q _ (hfB i k),
    fun h k => tendstoUniformly_firstTransverseMode_axialWeightedPullback l w q _ h (hfVan h k)⟩


/-- First transverse extraction is additive on continuous profiles. -/
theorem firstTransverseMode_add (f g : C(Cell,ℂ)) (h : ℤ)
    (p : UnitAddCircle × UnitAddCircle) :
    firstTransverseMode (f+g) h p = firstTransverseMode f h p+firstTransverseMode g h p := by
  let P (X : UnitAddCircle) : Cell := ![p.1,X,p.2]
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  let F := f ∘ P
  let G := g ∘ P
  let μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)
  have hF : Integrable F μ := (f.continuous.comp hP).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hG : Integrable G μ := (g.continuous.comp hP).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change fourierCoeff (F+G) h = fourierCoeff F h+fourierCoeff G h
  exact congrFun (fourierCoeff.add hF hG) h

/-- Uniform cancellation at a fixed first mode is additive. -/
theorem tendstoUniformly_firstTransverseMode_add {ι : Type*} (l : Filter ι)
    (f g : ι → C(Cell,ℂ)) (h : ℤ)
    (hf : TendstoUniformly (fun i p => firstTransverseMode (f i) h p) 0 l)
    (hg : TendstoUniformly (fun i p => firstTransverseMode (g i) h p) 0 l) :
    TendstoUniformly (fun i p => firstTransverseMode (f i+g i) h p) 0 l := by
  simp_rw [firstTransverseMode_add]
  rw [Metric.tendstoUniformly_iff] at hf hg ⊢
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with i hi₁ hi₂
  intro p
  specialize hi₁ p
  specialize hi₂ p
  simp only [Pi.zero_apply,dist_zero_left] at hi₁ hi₂ ⊢
  exact (norm_add_le _ _).trans_lt (by linarith only [hi₁,hi₂])

/-- The sum of two fixed weighted axial pullbacks has the summed
vertical caps and converges uniformly in every fixed first mode. -/
theorem axialWeightedPullback_profiles_add {ι : Type*} (l : Filter ι)
    (w₁ w₂ : C(UnitAddCircle,ℂ)) (q₁ q₂ : C(UnitAddCircle,UnitAddCircle))
    (f₁ f₂ : ι → Fin 4 → C(Cell,ℂ)) (B₁ B₂ : Fin 4 → ℝ)
    (hfD₁ : ∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun v : ℝ => f₁ i k.castSucc ![u,X,(v : UnitAddCircle)])
        (f₁ i k.succ ![u,X,(t : UnitAddCircle)]) t)
    (hfD₂ : ∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun v : ℝ => f₂ i k.castSucc ![u,X,(v : UnitAddCircle)])
        (f₂ i k.succ ![u,X,(t : UnitAddCircle)]) t)
    (hfB₁ : ∀ i k x, ‖f₁ i k x‖ ≤ B₁ k) (hfB₂ : ∀ i k x, ‖f₂ i k x‖ ≤ B₂ k)
    (hfVan₁ : ∀ h (k : Fin 3), TendstoUniformly
      (fun i p => firstTransverseMode (f₁ i k.castSucc) h p) 0 l)
    (hfVan₂ : ∀ h (k : Fin 3), TendstoUniformly
      (fun i p => firstTransverseMode (f₂ i k.castSucc) h p) 0 l) :
    let g (i : ι) (k : Fin 4) :=
      axialWeightedPullback w₁ q₁ (f₁ i k)+axialWeightedPullback w₂ q₂ (f₂ i k)
    (∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun v : ℝ => g i k.castSucc ![u,X,(v : UnitAddCircle)])
        (g i k.succ ![u,X,(t : UnitAddCircle)]) t) ∧
    (∀ i k x, ‖g i k x‖ ≤ ‖w₁‖*B₁ k+‖w₂‖*B₂ k) ∧
    (∀ h (k : Fin 3), TendstoUniformly
      (fun i p => firstTransverseMode (g i k.castSucc) h p) 0 l) := by
  obtain ⟨hD₁,hB₁,hVan₁⟩ := axialWeightedPullback_profiles l w₁ q₁ f₁ B₁ hfD₁ hfB₁ hfVan₁
  obtain ⟨hD₂,hB₂,hVan₂⟩ := axialWeightedPullback_profiles l w₂ q₂ f₂ B₂ hfD₂ hfB₂ hfVan₂
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i k u X t
    change HasDerivAt
      ((fun v : ℝ => axialWeightedPullback w₁ q₁ (f₁ i k.castSucc) ![u,X,(v : UnitAddCircle)]) +
       (fun v : ℝ => axialWeightedPullback w₂ q₂ (f₂ i k.castSucc) ![u,X,(v : UnitAddCircle)])) _ t
    exact (hD₁ i k u X t).add (hD₂ i k u X t)
  · intro i k x
    exact (norm_add_le _ _).trans (add_le_add (hB₁ i k x) (hB₂ i k x))
  · intro h k
    exact tendstoUniformly_firstTransverseMode_add l _ _ h (hVan₁ h k) (hVan₂ h k)

end PeriodicAcoustic.Class44
