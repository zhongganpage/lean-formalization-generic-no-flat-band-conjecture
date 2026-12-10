import PeriodicAcoustic.Class43EllipseCounting

/-! A uniform real-phase gap for finitely many free transverse blocks.
The area estimate is independent of the tested energies, and of the
shifts coupling a transverse phase to axial labels. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal Matrix BigOperators

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- Real momenta with energy within the strict spectral tolerance. -/
def transverseEnergyShell (M : Matrix (Fin 2) (Fin 2) ℝ) (e g : ℝ) : Set TransversePhase :=
  {x | |transverseQuadratic M x-e| < g}

theorem transverseEnergyShell_measurable (M : Matrix (Fin 2) (Fin 2) ℝ) (e g : ℝ) :
    MeasurableSet (transverseEnergyShell M e g) :=
  (isOpen_lt (((transverseQuadratic_continuous M).sub continuous_const).abs) continuous_const).measurableSet

/-- The free transverse shell occupies area at most (2pi g/sqrt{det M})
at every real energy, including shells meeting zero. -/
theorem transverseEnergyShell_volume_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    (e : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    volume (transverseEnergyShell M e g) ≤ ENNReal.ofReal (2*Real.pi*g/Real.sqrt M.det) := by
  let a := transverseEllipse M (e-g)
  let b := transverseEllipse M (e+g)
  have hab : a ⊆ b := fun x hx => (show transverseQuadratic M x ≤ e-g from hx).trans (by linarith)
  have hsub : transverseEnergyShell M e g ⊆ b \ a := by
    intro x hx
    change |transverseQuadratic M x-e| < g at hx
    have h := abs_lt.mp hx
    change transverseQuadratic M x ≤ e+g ∧ ¬ transverseQuadratic M x ≤ e-g
    exact ⟨by linarith only [h.2],by linarith only [h.1]⟩
  refine (measure_mono hsub).trans ?_
  have hav : volume a = ENNReal.ofReal (Real.pi*max (e-g) 0/Real.sqrt M.det) :=
    transverseEllipse_volume M hMsym hM hdet _
  have hbv : volume b = ENNReal.ofReal (Real.pi*max (e+g) 0/Real.sqrt M.det) :=
    transverseEllipse_volume M hMsym hM hdet _
  rw [measure_sdiff hab (transverseEllipse_measurable M _).nullMeasurableSet (hav.trans_ne ENNReal.ofReal_ne_top),
    hav,hbv,← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc : 0 < Real.sqrt M.det := Real.sqrt_pos.2 hdet
  have h₁ : e+g ≤ max (e-g) 0+2*g := by
    have h := le_max_left (e-g) 0
    linarith
  have h₂ : 0 ≤ max (e-g) 0+2*g := by positivity
  rw [← sub_div]
  apply (div_le_div_iff_of_pos_right hc).mpr
  have hm := mul_le_mul_of_nonneg_left (max_le h₁ h₂) Real.pi_pos.le
  linarith only [hm]

/-- After periodization the planar area estimate bounds all lattice
momenta at once in a single phase square. -/
theorem volume_periodized_transverseEnergyShell_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {p : ℝ} (hp : 0 < p) (s : TransversePhase) (e : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    volume (transversePeriodizedSet p s (transverseEnergyShell M e g)) ≤
      ENNReal.ofReal (2*Real.pi*g/Real.sqrt M.det) :=
  (transversePeriodizedSet_volume_le hp s (transverseEnergyShell_measurable M e g)).trans
    (transverseEnergyShell_volume_le M hMsym hM hdet e hg)

/-- One real phase gives a common free spectral gap for a finite set of
blocks. The shifts and the centers of the tested energy windows can be
different in every block. -/
theorem exists_phase_transverseEnergy_gap {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM : 0 < M 0 0) (hdet : 0 < M.det) {p g : ℝ} (hp : 0 < p) (hg : 0 ≤ g)
    (s : ι → TransversePhase) (e : ι → ℝ)
    (hsmall : (Fintype.card ι : ℝ)*(2*Real.pi*g/Real.sqrt M.det) < p^2) :
    ∃ b ∈ transversePhaseBox p, ∀ i m,
      g ≤ |transverseQuadratic M (b+(s i+transverseLatticeShift p m))-e i| := by
  classical
  let W (i : ι) := transversePeriodizedSet p (s i) (transverseEnergyShell M (e i) g)
  have hU := measure_iUnion_fintype_le (volume : Measure TransversePhase) W
  have hV (i : ι) : volume (W i) ≤ ENNReal.ofReal (2*Real.pi*g/Real.sqrt M.det) :=
    volume_periodized_transverseEnergyShell_le M hMsym hM hdet hp (s i) (e i) hg
  have hsum : (∑ i : ι, volume (W i)) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ)*(2*Real.pi*g/Real.sqrt M.det)) := by
    calc
      _ ≤ ∑ _ : ι, ENNReal.ofReal (2*Real.pi*g/Real.sqrt M.det) :=
        Finset.sum_le_sum (fun i _ => hV i)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  have hlt : volume (⋃ i, W i) < volume (transversePhaseBox p) := by
    rw [transversePhaseBox_volume hp.le]
    exact (hU.trans hsum).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsmall)
  have hn : ¬ transversePhaseBox p ⊆ ⋃ i, W i :=
    fun h => hlt.not_ge (measure_mono h)
  obtain ⟨b,hb,hW⟩ := not_subset.mp hn
  refine ⟨b,hb,fun i m => le_of_not_gt fun hm => hW ?_⟩
  exact mem_iUnion.mpr ⟨i,hb,mem_iUnion.mpr ⟨m,hm⟩⟩

/-- The transverse part of a constant three-dimensional block has the
literal free quadratic dispersion. The unused axial floor can be chosen
above the energy under test. -/
theorem constant_transversePresent_iff (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ z : TransversePhase, 0 ≤ transverseQuadratic M z) (b : TransversePhase) (E : ℝ) :
    TransversePresent (fun _ => M) b E ↔
      ∃ m : TransverseIndex, transverseQuadratic M (b+transverseLatticeShift (2*Real.pi) m) = E := by
  let a := (max E 0+1)/(2*Real.pi)^2
  have hν : 0 < (2*Real.pi)^2 := by positivity
  have ha : 0 < a := div_pos (by have h := le_max_right E 0; linarith) hν
  have hE : E < a*(2*Real.pi)^2 := by
    dsimp [a]
    rw [div_mul_cancel₀ _ hν.ne']
    have h := le_max_left E 0
    linarith
  let B : Fin 3 → Fin 3 → ℝ := stationaryField (fun _ => a) (fun _ => M) 0 0
  have hB : ∀ i j, B i j = B j i :=
    stationaryField_symmetric (fun _ => a) (fun _ => M) 0 (fun _ => hMsym) 0
  have hfield : (constantTensor B hB).field = stationaryField (fun _ => a) (fun _ => M) 0 := by
    funext x i j
    rw [constantTensor_field]
    rfl
  have hbridge := stationaryField_present_iff_transverse_below (fun _ => a) (fun _ => M) b 0
    continuous_const (fun _ => ha.le) (fun _ _ => continuous_const) (fun _ => hMsym)
    (fun _ z => hM₀ z) (axialSliceThreshold_ge continuous_const ha.le (fun _ => le_rfl)) hE
  rw [← hbridge,← hfield,constantTensor_present_iff]
  have hsplit (n : Index) :
      constantModeEnergy B (linkedPhase b 0 0) n =
        a*(2*Real.pi*(n 0 : ℝ))^2 +
          transverseQuadratic M (b+transverseLatticeShift (2*Real.pi) (fun j => n j.succ)) := by
    have h₁ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h₂ : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    simp only [B,constantModeEnergy,stationaryField,horizontalLift,transverseQuadratic,
      transverseLatticeShift,Fin.sum_univ_three,Fin.sum_univ_two,h₁,h₂,
      Fin.cases_zero,Fin.cases_succ,linkedPhase,momentum,Pi.add_apply,Pi.zero_apply,
      zero_mul,mul_zero,add_zero,sub_zero]
    simp
    all_goals ring
  constructor
  · rintro ⟨n,hn⟩
    rw [hsplit] at hn
    have hn₀ : n 0 = 0 := by
      by_contra hne
      have hZ : 1 ≤ |n 0| := Int.one_le_abs hne
      have hnr : (1 : ℝ) ≤ |(n 0 : ℝ)| := by exact_mod_cast hZ
      have hn₂ : (1 : ℝ) ≤ (n 0 : ℝ)^2 := by
        simpa only [one_pow,sq_abs] using (pow_le_pow_left₀ zero_le_one hnr 2)
      have hlow := mul_le_mul_of_nonneg_left hn₂ (show 0 ≤ a*(2*Real.pi)^2 by positivity)
      have hrest := hM₀ (b+transverseLatticeShift (2*Real.pi) (fun j => n j.succ))
      rw [mul_one] at hlow
      rw [mul_pow,← mul_assoc] at hn
      linarith only [hn,hE,hlow,hrest]
    exact ⟨fun j => n j.succ,by simpa [hn₀] using hn⟩
  · rintro ⟨m,hm⟩
    refine ⟨Fin.cases 0 m,?_⟩
    rw [hsplit]
    simpa using hm

end PeriodicAcoustic.Class37
