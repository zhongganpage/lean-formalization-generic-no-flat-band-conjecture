import PeriodicAcoustic.Class44CartesianProductOmission
import PeriodicAcoustic.Class44AverageMatrixPhase
import PeriodicAcoustic.Class44LiteralWindingBudget
import PeriodicAcoustic.Class44OmittedRowLevels

/-! All-energy omission for a literal Cartesian axial winding in the
product transverse metric of Class 44. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 4000000 in
/-- A single axial perturbation radius and a single winding threshold
work for all energies in the literal Class 44 Cartesian family. -/
theorem exists_class44_cartesian_noFlatOn_univ
    (d B F a₀ a₁ : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (ha₀ : ContDiff ℝ ∞ (fun x : ℝ => a₀ (x : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun x : ℝ => a₁ (x : UnitAddCircle)))
    (hdpos : ∀ x, 0 < d x) (hBpos : ∀ x, 0 < B x) (hFpos : ∀ x, 0 < F x)
    (ha₀pos : ∀ x, 0 < a₀ x) (ha₁pos : ∀ x, 0 < a₁ x)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      a ≤ a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (productTransverseWindingField d B F a₀ a₁ β N p) univ := by
  classical
  let dR (t : ℝ) := d (t : UnitAddCircle)
  let a₀R (t : ℝ) := a₀ (t : UnitAddCircle)
  have hper : Function.Periodic a₀R 1 := fun x => by
    change a₀ ((x+1 : ℝ) : UnitAddCircle) = a₀ (x : UnitAddCircle)
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hdper : Function.Periodic dR 1 := fun x => by
    change d ((x+1 : ℝ) : UnitAddCircle) = d (x : UnitAddCircle)
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let C := firstTransverseOpticalChart d hd hdpos
  let jx := opticalJacobian dR (fun _ => 1)
  have hjxper : Function.Periodic jx 1 := opticalJacobian_periodic _ _ hdper (fun _ => rfl)
  have hjxc : Continuous jx :=
    (opticalJacobian_smooth _ _ hd contDiff_const (fun t => hdpos t) (fun _ => zero_lt_one)).continuous
  have hjxp : ∀ t, 0 < jx t :=
    opticalJacobian_pos _ _ hd.continuous continuous_const (fun t => hdpos t) (fun _ => zero_lt_one)
  let B' (z : UnitAddCircle) := layeredOpticalStrength d * B z
  have hκ : 0 < layeredOpticalStrength d := one_div_pos.mpr
    (sq_pos_of_pos (opticalLength_pos dR _ hd.continuous continuous_const
      (fun t => hdpos t) (fun _ => zero_lt_one)))
  have hB's : ContDiff ℝ ∞ (fun z : ℝ => B' (z : UnitAddCircle)) :=
    contDiff_const.mul hBs
  let hB' := continuous_of_smooth_circle hB's
  let hF := continuous_of_smooth_circle hFs
  obtain ⟨ap₀,hap₀,hBa,hFa⟩ := exists_layeredTransverse_common_floor B' F hB's hFs
    (fun z => mul_pos hκ (hBpos z)) hFpos
  obtain ⟨Bmax,hBmax⟩ := isCompact_univ.bddAbove_image hB'.continuousOn
  obtain ⟨Fmax,hFmax⟩ := isCompact_univ.bddAbove_image hF.continuousOn
  have hBb (z : UnitAddCircle) : ap₀ ≤ B' z ∧ B' z ≤ Bmax :=
    ⟨hBa z,hBmax (mem_image_of_mem B' (mem_univ z))⟩
  have hFb (z : UnitAddCircle) : ap₀ ≤ F z ∧ F z ≤ Fmax :=
    ⟨hFa z,hFmax (mem_image_of_mem F (mem_univ z))⟩
  let hG := layeredTransverseMatrix_continuous B' 0 F hB' continuous_const hF
  let hGsym := layeredTransverseMatrix_symmetric B' 0 F
  let hG₀ := layeredTransverseMatrix_zeroCross_nonnegative_of_floor B' F hap₀ hBa hFa
  let βN (N : ℕ) (x : Cell) := β (fastCirclePoint x (N • x 1))
  let T := fixedAxialOpticalDisplacement a₀R ha₀ hper (fun t => ha₀pos t)
  let J := axialProfile (opticalJacobian a₀R (fun _ => 1))
  let g (N : ℕ) := axialOpticalTransportedProfile T.ψ J (firstOpticalTransport C (βN N))
  let U (N : ℕ) := axialDensityCorrection (g N) (axialOpticalHalfDensity T.ψ J)
  obtain ⟨βA,βU,hβA,hβU,_,_,hProfiles⟩ :=
    exists_doubleOpticalWinding_fastProfiles C a₀R ha₀ hper (fun t => ha₀pos t) β hβ hMean
  have hg (N : ℕ) : SmoothPeriodicScalar (fun x => (g N x : ℂ)) := by
    have hEq : firstOpticalTransport C (fun x : Cell => βA (fastCirclePoint x (N • x 1))) = g N :=
      (hProfiles N).1
    rw [← hEq]
    exact firstOpticalTransport_smooth C (fastWinding_smooth hβA N)
  have hU (N : ℕ) : SmoothPeriodicScalar (fun x => (U N x : ℂ)) := by
    have hEq : firstOpticalTransport C (fun x : Cell => βU (fastCirclePoint x (N • x 1))) = U N :=
      (hProfiles N).2
    rw [← hEq]
    exact firstOpticalTransport_smooth C (fastWinding_smooth hβU N)
  have hShell : ProductTransverseOpticalShellClearance (atTop : Filter ℕ) d B F hd hBs hFs hdpos
      a₀R ha₀ hper (fun t => ha₀pos t) βN hap₀ := by
    intro cg cU cutoff τ _hτ rows L δ hL hδ
    let s := (Real.pi : ℂ)+(τ : ℂ)*Complex.I
    let R := ↥rows × ↥rows
    obtain ⟨cap,mass,M,hM,hcap₀,h₀,h₁,hm₀,hcap,hSum,hMass,hvan⟩ :=
      exists_doubleOpticalWinding_omittedRowPhaseBudget C hjxper hjxc hjxp
        a₀R ha₀ hper (fun t => ha₀pos t) β hβ hMean (R := R) cutoff s
        (fun r => r.1.val) (fun r => r.2.val) g U cg cU (fun _ => ⟨rfl,rfl⟩)
    let cap' (i : ℕ) (r m n : ℤ) := if hr : r ∈ rows then
      if hm : m ∈ rows then cap i (⟨r,hr⟩,⟨m,hm⟩) n else 0 else 0
    refine eventually_exists_layeredOmittedMatrix_clearance_of_rowBudget F B' hF hB' hFs hB's
      hap₀ hFb hap₀ hBb hap₀ hBa hFa hG hGsym hG₀ atTop (fun _ => Ici 0) (fun _ => Subset.rfl)
      cutoff s rows hL.le hδ g U cg cU cap' mass hM ?_ ?_ ?_ ?_ hm₀ ?_ hSum hMass hvan
    · intro N r _ m _
      exact layeredOmittedPairRow_smooth cutoff s (g N) (U N) (cg N) (cU N) r m (hg N) (hU N)
    · intro i r hr m hm n
      simpa only [cap', dite_eq_left hr, dite_eq_left hm] using hcap₀ i (⟨r,hr⟩,⟨m,hm⟩) n
    · intro i r hr m hm n x
      simpa only [cap', dite_eq_left hr, dite_eq_left hm, layeredOmittedPairRow] using
        h₀ i (⟨r,hr⟩,⟨m,hm⟩) n x
    · intro i r hr m hm n x
      simpa only [cap', dite_eq_left hr, dite_eq_left hm, layeredOmittedPairRow] using
        h₁ i (⟨r,hr⟩,⟨m,hm⟩) n x
    · intro i r hr m hm n
      simpa only [cap', dite_eq_left hr, dite_eq_left hm] using hcap i (⟨r,hr⟩,⟨m,hm⟩) n
  obtain ⟨ε,hε,hOmit⟩ := eventually_class44_cartesian_noFlatOn_of_shell_clearance d B F a₀ a₁
    hd hBs hFs ha₀ ha₁ hdpos hBpos hFpos ha₀pos ha₁pos β hβ hMean ha hFloor hap₀ hShell
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hOmit
  exact ⟨ε,hε,N₀,hN₀⟩

/-- The unperturbed Cartesian winding has all-energy omission. -/
theorem eventually_class44_cartesian_noFlatOn_univ
    (d B F a₀ a₁ : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (ha₀ : ContDiff ℝ ∞ (fun x : ℝ => a₀ (x : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun x : ℝ => a₁ (x : UnitAddCircle)))
    (hdpos : ∀ x, 0 < d x) (hBpos : ∀ x, 0 < B x) (hFpos : ∀ x, 0 < F x)
    (ha₀pos : ∀ x, 0 < a₀ x) (ha₁pos : ∀ x, 0 < a₁ x)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      a ≤ a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, NoFlatOn (productTransverseWindingField d B F a₀ a₁ β N 0) univ := by
  obtain ⟨ε,hε,N₀,hN₀⟩ := exists_class44_cartesian_noFlatOn_univ d B F a₀ a₁
    hd hBs hFs ha₀ ha₁ hdpos hBpos hFpos ha₀pos ha₁pos β hβ hMean ha hFloor
  have hz (n : ℕ) : (realCoordinateDeriv 0)^[n] (0 : Cell → ℝ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      exact deriv_const _ _
  refine ⟨N₀,fun N hN => hN₀ N hN 0 ?_ (fun n _ x => ?_)⟩
  · change ContDiff ℝ ∞ (fun x : Phase => ((0 : Cell → ℝ) (torusProjection x) : ℂ))
    simpa only [Pi.zero_apply,Complex.ofReal_zero] using
      (contDiff_const (c := (0:ℂ)) : ContDiff ℝ ∞ (fun _ : Phase => (0:ℂ)))
  · rw [hz n,Pi.zero_apply,abs_zero]
    exact hε.le

end PeriodicAcoustic.Class44
