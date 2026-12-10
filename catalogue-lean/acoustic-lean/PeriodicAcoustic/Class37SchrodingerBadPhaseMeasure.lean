import PeriodicAcoustic.Class37CompactEnergyMeasure
import PeriodicAcoustic.Class37LowerEdge
import PeriodicAcoustic.Class37PaddedTransversePotential
import PeriodicAcoustic.Class37PotentialIncidence
import PeriodicAcoustic.Class37PotentialSliceNullity
import PeriodicAcoustic.Class37SchrodingerHighEnergy

/-! The thin-window phase measure tends to zero uniformly over the
entire energy axis for the constant-principal transverse Schrödinger
fibre. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Topology
namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem transverseQuadratic_pos_of_floor (M : Matrix (Fin 2) (Fin 2) ℝ)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (x : TransversePhase) (hx : x ≠ 0) : 0 < transverseQuadratic M x := by
  have hs : 0 < x 0^2+x 1^2 := by
    by_contra! h
    have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    apply hx
    funext i
    fin_cases i <;> assumption
  exact (mul_pos ha hs).trans_le (hell x)

private theorem continuous_linkedPhase_zero : Continuous fun b : TransversePhase => linkedPhase b 0 0 := by
  apply continuous_pi
  refine Fin.cases continuous_const (fun j => ?_)
  change Continuous fun b : TransversePhase => b j - (0 : TransversePhase) j * 0
  exact (continuous_apply j).sub continuous_const

/-- Closed joint incidence for the actual two-dimensional weak fibre.
Near each energy, choose the padding so its first nonzero axial
energy lies above that neighborhood. -/
theorem isClosed_transverseSchrodingerPresent
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) :
    IsClosed {p : TransversePhase × ℝ | TransverseSchrodingerPresent M V hV p.1 p.2} := by
  let S := {p : TransversePhase × ℝ | TransverseSchrodingerPresent M V hV p.1 p.2}
  change IsClosed S
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let d := (2*Real.pi)^2
  let a₀ := (|p.2|+1)/d
  have hd : 0 < d := by unfold d; positivity
  have ha₀ : 0 < a₀ := div_pos (by positivity) hd
  have hbelow : p.2 < a₀*d := by
    dsimp only [a₀]
    rw [div_mul_cancel₀ _ hd.ne']
    linarith only [le_abs_self p.2]
  have hnonneg (x : TransversePhase) : 0 ≤ transverseQuadratic M x :=
    (mul_nonneg ha.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hell x)
  let T := constantTensor (paddedTransverseMatrix a₀ M) (paddedTransverseMatrix_symm a₀ M hMsym)
  let W := paddedTransversePotential V hV
  let P := {q : TransversePhase × ℝ | PresentWithPotential T.field W (linkedPhase q.1 0 0) q.2}
  obtain ⟨γ,hγ,hT⟩ := exists_paddedTransverseMatrix_elliptic a₀ M ha₀ hMsym
    (transverseQuadratic_pos_of_floor M ha hell)
  have hclosed : IsClosed P :=
    isClosed_presentWithPotential_along T.field (continuous_boundedField T.field_continuous)
      hγ hT W _ continuous_linkedPhase_zero
  have hP : p ∈ Pᶜ := fun hw =>
    hp ((paddedTransversePotential_present_iff_below a₀ M ha₀ hMsym hnonneg V hV p.1 hbelow).mp hw)
  have hnear : {q : TransversePhase × ℝ | q.2 < a₀*d} ∈ 𝓝 p :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds hbelow
  refine Filter.mem_of_superset (inter_mem hnear (hclosed.isOpen_compl.mem_nhds hP)) ?_
  rintro q ⟨hq,hout⟩ hs
  exact hout ((paddedTransversePotential_present_iff_below a₀ M ha₀ hMsym hnonneg V hV q.1 hq).mpr hs)

/-- Inactive boundary representatives of the phase square can be removed
after projecting a compact joint incidence set. -/
theorem schrodingerBadPhases_measurable
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) (e g : ℝ) :
    MeasurableSet (schrodingerBadPhases M V hV e g) := by
  let S := {p : TransversePhase × ℝ | TransverseSchrodingerPresent M V hV p.1 p.2}
  let B := Icc (0 : TransversePhase) (fun _ => 2*Real.pi)
  have hC : IsCompact (bandIncidence S B e g) :=
    bandIncidence_isCompact (isClosed_transverseSchrodingerPresent M hMsym ha hell V hV) isCompact_Icc e g
  have heq : schrodingerBadPhases M V hV e g =
      transversePhaseBox (2*Real.pi) ∩ bandIncidence S B e g := by
    ext b
    constructor
    · rintro ⟨hb,E,hE,hp⟩
      exact ⟨hb,⟨fun i => (hb i).1.le,fun i => (hb i).2⟩,E,hE,hp⟩
    · rintro ⟨hb,_,E,hE,hp⟩
      exact ⟨hb,E,hE,hp⟩
  rw [heq]
  exact (transversePhaseBox_measurable _).inter hC.isClosed.measurableSet

/-- Uniform smallness of the phase set whose actual weak fibre spectrum
meets a closed energy window. The radius is independent of the center. -/
theorem exists_uniform_schrodingerBadPhases_measure_lt
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) {ε : ℝ} (hε : 0 < ε) :
    ∃ g₀ > 0, ∀ e : ℝ, ∀ g ∈ Icc (0 : ℝ) g₀,
      volume (schrodingerBadPhases M V hV e g) < ENNReal.ofReal ε := by
  obtain ⟨hdiag,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos M hMsym ha hell
  obtain ⟨gH,hgH,htop⟩ := exists_highEnergy_small_schrodingerBadPhases M hMsym hdiag hdet ha hell V hV hε
  obtain ⟨H,hH⟩ := eventually_atTop.mp htop
  let K := ‖transversePotential V hV‖
  let B := Icc (0 : TransversePhase) (fun _ => 2*Real.pi)
  let P := paddedTransverseMatrix 1 M
  let hP := paddedTransverseMatrix_symm 1 M hMsym
  let T := constantTensor P hP
  let W := paddedTransversePotential V hV
  let S := {p : TransversePhase × ℝ | PresentWithPotential T.field W (linkedPhase p.1 0 0) p.2}
  obtain ⟨γ,hγ,hT⟩ := exists_paddedTransverseMatrix_elliptic 1 M one_pos hMsym
    (transverseQuadratic_pos_of_floor M ha hell)
  have hS : IsClosed S :=
    isClosed_presentWithPotential_along T.field (continuous_boundedField T.field_continuous)
      hγ hT W _ continuous_linkedPhase_zero
  have hP₀ : 0 < P 0 0 := by simpa only [P,paddedTransverseMatrix_zero_zero] using (one_pos : (0 : ℝ) < 1)
  have hPblock (j : Fin 3) (hj : j ≠ 0) : P 0 j = 0 := by
    refine Fin.cases (fun h => (h rfl).elim) (fun i _ => paddedTransverseMatrix_zero_succ 1 M i) j hj
  have hnull (e : ℝ) : volume {b ∈ B | (b,e) ∈ S} = 0 :=
    measure_mono_null (fun _ h => h.2)
      (volume_transverse_potential_incidence_eq_zero_of_constant_block P hP hP₀ hPblock hγ hT W e)
  have hB : IsCompact B := isCompact_Icc
  obtain ⟨gC,hgC,hC⟩ := exists_uniform_bandIncidence_measure_lt (volume : Measure TransversePhase)
    hS hB hB.measure_lt_top.ne (isCompact_Icc (a := -K-1) (b := H))
    (fun e _ => hnull e) (ENNReal.ofReal_pos.mpr hε)
  have hnonneg (x : TransversePhase) : 0 ≤ transverseQuadratic M x :=
    (mul_nonneg ha.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hell x)
  refine ⟨min 1 (min gH gC),lt_min one_pos (lt_min hgH hgC),fun e g hg => ?_⟩
  have hg₁ := hg.2.trans (min_le_left _ _)
  have hgH' := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgC' := hg.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases heH : H ≤ e
  · exact hH e heH g ⟨hg.1,hgH'⟩
  by_cases heK : -K-1 ≤ e
  · apply lt_of_le_of_lt (measure_mono ?_) (hC e ⟨heK,(lt_of_not_ge heH).le⟩ g ⟨hg.1,hgC'⟩)
    rintro b ⟨hb,E,hE,hp⟩
    refine ⟨?_,E,hE,paddedTransversePotential_present_of_transverse 1 M hMsym V hV b E hp⟩
    exact ⟨fun i => (hb i).1.le,fun i => (hb i).2⟩
  · have hlow : e+g < -K := by linarith only [hg₁,lt_of_not_ge heK]
    have hEmpty : schrodingerBadPhases M V hV e g = ∅ :=
      schrodingerBadPhases_eq_empty_below_norm M hMsym hnonneg V hV e g hlow
    rw [hEmpty,measure_empty]
    exact ENNReal.ofReal_pos.mpr hε

/-- The source's normalized bad-phase mass, with the stronger choice of
closed energy windows. -/
def normalizedSchrodingerBadMass (M : Matrix (Fin 2) (Fin 2) ℝ) (V : TransverseCell → ℝ)
    (hV : Continuous V) (g : ℝ) : ℝ≥0∞ :=
  (⨆ e : ℝ, volume (schrodingerBadPhases M V hV e g)) / ENNReal.ofReal ((2*Real.pi)^2)

theorem tendsto_normalizedSchrodingerBadMass_zero
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) :
    Tendsto (normalizedSchrodingerBadMass M V hV) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun g => ⨆ e : ℝ, volume (schrodingerBadPhases M V hV e g)) (𝓝[>] 0) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨r,hr,hu⟩ := exists_uniform_schrodingerBadPhases_measure_lt M hMsym ha hell V hV
      (ENNReal.toReal_pos hδ.ne' hδtop)
    have hr' : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g < r :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hr)
    have hpos : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
    filter_upwards [hr',hpos] with g hg₁ hg₀
    apply le_trans (iSup_le fun e => (hu e g ⟨hg₀.le,hg₁.le⟩).le)
    rw [ENNReal.ofReal_toReal hδtop]
    exact min_le_left _ _
  have harea : ENNReal.ofReal ((2*Real.pi)^2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  unfold normalizedSchrodingerBadMass
  simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const h (Or.inr harea)

end PeriodicAcoustic.Class37
