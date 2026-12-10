import PeriodicAcoustic.Class44ProductOmission
import PeriodicAcoustic.Class44AverageMatrixLevels
import PeriodicAcoustic.Class44OmittedRowSnapshots

/-! Passing normalized vertical profiles to the original-coordinate
shell clearance in the product transverse geometry. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class39 Class41 Class43

/-- Four successive vertical levels, with common pointwise bounds and
fixed first-transverse modes tending uniformly to zero through level two. -/
structure ProfileVerticalLevels {ι : Type*} (l : Filter ι) (a : ι → Cell → ℝ) where
  profile : ι → Fin 4 → C(Cell,ℂ)
  bound : Fin 4 → ℝ
  level_zero : ∀ i x, profile i 0 x = (a i x : ℂ)
  hasDerivAt : ∀ i (k : Fin 3) (u X : UnitAddCircle) (t : ℝ),
    HasDerivAt (fun v : ℝ => profile i k.castSucc ![u,X,(v : UnitAddCircle)])
      (profile i k.succ ![u,X,(t : UnitAddCircle)]) t
  norm_le : ∀ i k x, ‖profile i k x‖ ≤ bound k
  mode_zero : ∀ h (k : Fin 3), TendstoUniformly
    (fun i p => firstTransverseMode (profile i k.castSucc) h p) 0 l

/-- Normalized profile levels yield the full product-optical shell
clearance with one admissible padding floor, uniformly in energy. -/
theorem exists_productTransverseOpticalShellClearance_of_verticalLevels
    {ι : Type*} (l : Filter ι) (d B F : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (hdpos : ∀ x, 0 < d x) (hBpos : ∀ x, 0 < B x) (hFpos : ∀ x, 0 < F x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (ha₀pos : ∀ t, 0 < a₀ t) (β : ι → Cell → ℝ)
    (hData :
      let C := firstTransverseOpticalChart d hd hdpos
      let T := fixedAxialOpticalDisplacement a₀ ha₀ hper ha₀pos
      let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
      let g (i : ι) := axialOpticalTransportedProfile T.ψ J (firstOpticalTransport C (β i))
      let U (i : ι) := axialDensityCorrection (g i) (axialOpticalHalfDensity T.ψ J)
      (∀ i, SmoothPeriodicScalar (fun x => (g i x : ℂ))) ∧
      (∀ i, SmoothPeriodicScalar (fun x => (U i x : ℂ))) ∧
      Nonempty (ProfileVerticalLevels l g × ProfileVerticalLevels l U)) :
    ∃ ap₀ : ℝ, ∃ hap₀ : 0 < ap₀,
      ProductTransverseOpticalShellClearance l d B F hd hBs hFs hdpos a₀ ha₀ hper ha₀pos β hap₀ := by
  let B' (z : UnitAddCircle) := layeredOpticalStrength d * B z
  have hc : 0 < layeredOpticalStrength d := one_div_pos.mpr
    (sq_pos_of_pos (opticalLength_pos (fun t : ℝ => d (t : UnitAddCircle)) (fun _ => 1)
      hd.continuous continuous_const (fun t => hdpos t) (fun _ => zero_lt_one)))
  have hB's : ContDiff ℝ ∞ (fun z : ℝ => B' (z : UnitAddCircle)) := contDiff_const.mul hBs
  let hB' := continuous_of_smooth_circle hB's
  let hF := continuous_of_smooth_circle hFs
  obtain ⟨ap₀,hap₀,hBa,hFa⟩ := exists_layeredTransverse_common_floor B' F hB's hFs
    (fun z => mul_pos hc (hBpos z)) hFpos
  obtain ⟨Bmax,hBmax⟩ := isCompact_univ.bddAbove_image hB'.continuousOn
  obtain ⟨Fmax,hFmax⟩ := isCompact_univ.bddAbove_image hF.continuousOn
  have hBb (z : UnitAddCircle) : ap₀ ≤ B' z ∧ B' z ≤ Bmax :=
    ⟨hBa z,hBmax (mem_image_of_mem B' (mem_univ z))⟩
  have hFb (z : UnitAddCircle) : ap₀ ≤ F z ∧ F z ≤ Fmax :=
    ⟨hFa z,hFmax (mem_image_of_mem F (mem_univ z))⟩
  let hG := layeredTransverseMatrix_continuous B' 0 F hB' continuous_const hF
  let hGsym := layeredTransverseMatrix_symmetric B' 0 F
  let hG₀ := layeredTransverseMatrix_zeroCross_nonnegative_of_floor B' F hap₀ hBa hFa
  let C := firstTransverseOpticalChart d hd hdpos
  let T := fixedAxialOpticalDisplacement a₀ ha₀ hper ha₀pos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let g (i : ι) := axialOpticalTransportedProfile T.ψ J (firstOpticalTransport C (β i))
  let U (i : ι) := axialDensityCorrection (g i) (axialOpticalHalfDensity T.ψ J)
  obtain ⟨hg,hU,⟨f,u⟩⟩ := hData
  refine ⟨ap₀,hap₀,?_⟩
  intro cg cU cutoff τ _hτ rows L δ hL hδ
  let s := (Real.pi : ℂ)+(τ : ℂ)*Complex.I
  refine eventually_exists_layeredOmittedMatrix_clearance_of_rowLevels
    F B' hF hB' hFs hB's hap₀ hFb hap₀ hBb hap₀ hBa hFa hG hGsym hG₀
    l (fun _ => Ici 0) (fun _ => Subset.rfl) cutoff s rows hL.le hδ g U cg cU ?_ ?_
  · intro i r
    exact layeredOmittedPairRow_smooth cutoff s (g i) (U i) (cg i) (cU i) r.1.val r.2.val (hg i) (hU i)
  · exact exists_layeredOmittedPairRow_levels_of_axialProfiles l cutoff s rows g U cg cU
      f.profile u.profile f.bound u.bound f.level_zero u.level_zero f.hasDerivAt u.hasDerivAt
      f.norm_le u.norm_le f.mode_zero u.mode_zero

end PeriodicAcoustic.Class44
