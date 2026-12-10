import PeriodicAcoustic.Class37DiagonalResidual
import PeriodicAcoustic.Class37PotentialApproximation
import PeriodicAcoustic.Class37TransversePotential

/-! High-energy exceptional phase control for the actual two-dimensional
Schrödinger weak fibre with constant principal coefficient. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Topology

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Phases whose physical weak spectrum meets the indicated closed
energy interval. The phase square uses ordinary Lebesgue measure. -/
def schrodingerBadPhases (M : Matrix (Fin 2) (Fin 2) ℝ) (V : TransverseCell → ℝ)
    (hV : Continuous V) (e g : ℝ) : Set TransversePhase :=
  {b ∈ transversePhaseBox (2*Real.pi) |
    ∃ E ∈ Icc (e-g) (e+g), TransverseSchrodingerPresent M V hV b E}

private theorem meanCoeff_real (W : TransverseCell → ℝ) :
    mFourierCoeff (fun x => (W x : ℂ)) 0 = Complex.ofReal (∫ x : TransverseCell, W x) := by
  simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul,integral_complex_ofReal]

private theorem freeTransverseShift_quadratic_pos (M : Matrix (Fin 2) (Fin 2) ℝ)
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    {m : TransverseIndex} (hm : m ≠ 0) :
    0 < transverseQuadratic M (transverseLatticeShift p m) := by
  let x := transverseLatticeShift p m
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have hxi : x i ≠ 0 := mul_ne_zero hp.ne' (by exact_mod_cast hi)
  have hs : 0 < x 0^2+x 1^2 := by
    have hs := sq_pos_of_ne_zero hxi
    fin_cases i
    · exact add_pos_of_pos_of_nonneg hs (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) hs
  exact (mul_pos ha hs).trans_le (hell x)

/-- Outside the geometric overlap phases, any actual eigenvalue within
`g` of the center forces a retained free energy plus the mean potential
within `3g` of that center. -/
theorem exists_nearFreeEnergy_of_schrodingerPresent
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V V₀ : TransverseCell → ℝ) (hV : Continuous V) (hV₀ : Continuous V₀)
    (J : Finset TransverseIndex) (hJ : ∀ j : TransverseIndex, j ≠ 0 → j ∉ J →
      mFourierCoeff (fun x => (V₀ x : ℂ)) j = 0)
    {g : ℝ} (hg : 0 < g) (herr : ∀ x, |V x - V₀ x| ≤ g)
    (b : TransversePhase) (hb : b ∈ transversePhaseBox (2*Real.pi)) (e E : ℝ)
    (hE : E ∈ Icc (e-g) (e+g))
    (hbad : b ∉ finiteShellBadPhases M (2*Real.pi) e
      (‖transversePotential V hV‖+(‖transversePotential V hV‖^2+1)/g+g) (fun _ : J => 0)
        (fun j : J => transverseLatticeShift (2*Real.pi) j.1))
    (hpres : TransverseSchrodingerPresent M V hV b E) :
    ∃ m : TransverseIndex, |freeTransverseEnergy M (2*Real.pi) b m+(∫ x : TransverseCell, V₀ x)-e| < 3*g := by
  classical
  let p := 2*Real.pi
  let K := ‖transversePotential V hV‖
  let D := K+(K^2+1)/g
  let L := D+g
  have hp : 0 < p := by unfold p; positivity
  have hD : K < D := lt_add_of_pos_right _ (by positivity)
  have hK : K^2/(D-K) < g := by
    apply (div_lt_iff₀ (sub_pos.mpr hD)).mpr
    have hcalc : g*(D-K) = K^2+1 := by
      unfold D
      field_simp [hg.ne']
      ring
    rw [hcalc]
    linarith
  have hFE : |E-e| ≤ g := abs_le.mpr ⟨by linarith only [hE.1],by linarith only [hE.2]⟩
  have hmargin : K^2/(D-K) < 3*g-|E-e|-g := by linarith only [hK,hFE]
  obtain ⟨S,hS⟩ := (freeTransverseShell_finite M ha hp hell e L b).exists_finset_coe
  have hOff (n : TransverseIndex) (hn : n ∉ S) : D ≤ |freeTransverseEnergy M p b n-E| := by
    have hnot : L < |freeTransverseEnergy M p b n-e| := by
      have hnot : n ∉ freeTransverseShell M p e L b := by
        rw [← hS]
        exact hn
      exact lt_of_not_ge hnot
    have htriangle := abs_add_le (freeTransverseEnergy M p b n-E) (E-e)
    rw [sub_add_sub_cancel] at htriangle
    unfold L at hnot
    linarith only [hFE,htriangle,hnot]
  have hDiag (m : TransverseIndex) (hm : m ∈ S) (n : TransverseIndex) (hn : n ∈ S) :
      (mFourierBasis (d := Fin 2)).repr (transversePotential V₀ hV₀ (mFourierBasis n)) m =
        if m = n then Complex.ofReal (∫ x : TransverseCell, V₀ x) else 0 := by
    rw [transversePotential_mode_entry]
    by_cases h : m = n
    · subst n
      rw [sub_self,ite_eq_left (rfl : m = m),meanCoeff_real]
    · rw [ite_eq_right h]
      apply hJ _ (sub_ne_zero.mpr h)
      have hm' : m ∈ freeTransverseShell M p e L b := by rw [← hS]; exact hm
      have hn' : n ∈ freeTransverseShell M p e L b := by rw [← hS]; exact hn
      exact sub_notMem_of_notMem_latticeShellBadPhases M p e L J hb hbad hn' hm'
  obtain ⟨u,hu,heq⟩ := transverseSchrodingerPresent_has_diagonal_residual M hMsym V hV b E hpres
  obtain ⟨m,_,hm⟩ := exists_mem_shell_of_diagonal_residual (mFourierBasis (d := Fin 2)) S
    (freeTransverseEnergy M p b) (transversePotential V hV) (transversePotential V₀ hV₀) u
    (c := ∫ x : TransverseCell, V₀ x)
    hu heq hOff (le_rfl : ‖transversePotential V hV‖ ≤ K)
    (transversePotential_sub_norm_le V V₀ hV hV₀ hg.le herr) hDiag hD hmargin
  exact ⟨m,hm⟩

/-- Uniformly at large energy, a sufficiently narrow spectral window
has arbitrarily small bad-phase measure for any continuous real
transverse potential. -/
theorem exists_highEnergy_small_schrodingerBadPhases
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM : 0 < M 0 0) (hdet : 0 < M.det) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) {ε : ℝ} (hε : 0 < ε) :
    ∃ g₀ > 0, ∀ᶠ e : ℝ in atTop, ∀ g ∈ Icc (0 : ℝ) g₀,
      volume (schrodingerBadPhases M V hV e g) < ENNReal.ofReal ε := by
  let p := 2*Real.pi
  let g₀ := ε*Real.sqrt M.det/(12*Real.pi)
  have hp : 0 < p := by unfold p; positivity
  have hg₀ : 0 < g₀ := by unfold g₀; positivity
  have hdet' : Real.sqrt M.det ≠ 0 := (Real.sqrt_pos.2 hdet).ne'
  have hwidth : 2*Real.pi*(3*g₀)/Real.sqrt M.det = ε/2 := by
    unfold g₀
    field_simp [Real.pi_ne_zero,hdet']
    ring
  obtain ⟨V₀,J,hV₀,herr,hJ₀,hJ⟩ := exists_real_trigonometric_approximation (d := Fin 2) V hV hg₀
  let K := ‖transversePotential V hV‖
  let L := K+(K^2+1)/g₀+g₀
  have hL : 0 ≤ L := by unfold L K; positivity
  have hJpos (j : J) : 0 < transverseQuadratic M (transverseLatticeShift p j.1) :=
    freeTransverseShift_quadratic_pos M ha hp hell (fun hj => hJ₀ (hj ▸ j.2))
  have hres := eventually_volume_finiteShellBadPhases_lt (ι := J) M hMsym hM hdet
    hp hL (fun j : J => transverseLatticeShift p j.1) hJpos (by positivity : 0 < ε/2)
  refine ⟨g₀,hg₀,?_⟩
  filter_upwards [hres] with e he
  intro g hg
  let R := finiteShellBadPhases M p e L (fun _ : J => 0) (fun j : J => transverseLatticeShift p j.1)
  let A := transversePeriodizedSet p 0 (transverseEnergyShell M (e-∫ x : TransverseCell, V₀ x) (3*g₀))
  have hA : volume A ≤ ENNReal.ofReal (ε/2) := by
    simpa only [hwidth] using volume_periodized_transverseEnergyShell_le M hMsym hM hdet hp 0
      (e-∫ x : TransverseCell, V₀ x) (show 0 ≤ 3*g₀ by positivity)
  have hsub : schrodingerBadPhases M V hV e g ⊆ A ∪ R := by
    intro b hb
    by_cases hR : b ∈ R
    · exact Or.inr hR
    · obtain ⟨hbox,E,hE,hpres⟩ := hb
      have hE₀ : E ∈ Icc (e-g₀) (e+g₀) := ⟨by linarith only [hE.1,hg.2],by linarith only [hE.2,hg.2]⟩
      obtain ⟨m,hm⟩ := exists_nearFreeEnergy_of_schrodingerPresent M hMsym ha hell V V₀ hV hV₀ J hJ
        hg₀ (fun x => (herr x).le) b hbox e E hE₀ hR hpres
      apply Or.inl
      refine ⟨hbox,mem_iUnion.mpr ⟨m,?_⟩⟩
      change |transverseQuadratic M (b+(0+transverseLatticeShift p m))-(e-∫ x : TransverseCell, V₀ x)| < 3*g₀
      rw [zero_add]
      convert hm using 2
      unfold freeTransverseEnergy p
      ring
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  have hε' : ENNReal.ofReal (ε/2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hsum : ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε/2) (by positivity)]
    congr 1
    ring
  rw [← hsum]
  exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hε' hA) hA (he fun _ => 0)

end PeriodicAcoustic.Class37
