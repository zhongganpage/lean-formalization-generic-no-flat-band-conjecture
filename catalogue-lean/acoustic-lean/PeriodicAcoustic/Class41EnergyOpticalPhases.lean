import PeriodicAcoustic.Class41EnergyOpticalChart
import PeriodicAcoustic.Class37ShellGeometry

/-! Folding a free square-energy window to the marked one-dimensional
phase interval preserves the high-energy measure bound. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class41

open Class37

/-- Each unfolded copy of a marked phase interval contributes a disjoint
part of the full-line set. Counting copies therefore bounds the folded
set by the original measure. -/
theorem volume_foldedPhaseSet_le {p : ℝ} (hp : 0 < p)
    (S : Set ℝ) (hS : MeasurableSet S) :
    volume {b ∈ Ioc (0 : ℝ) p | ∃ j : ℤ, b+p*(j : ℝ) ∈ S} ≤ volume S := by
  let U (j : ℤ) := Ioc (p*(j : ℝ)) (p*((j : ℝ)+1)) ∩ S
  let T (j : ℤ) : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (p*(j : ℝ))
  have hTapply (j : ℤ) (b : ℝ) : T j b = b+p*(j : ℝ) := rfl
  have hU (j : ℤ) : MeasurableSet (U j) := measurableSet_Ioc.inter hS
  have hDis : Pairwise (fun j l : ℤ => Disjoint (U j) (U l)) := by
    intro j l hjl
    apply disjoint_left.mpr
    intro x hx hy
    have hx' := hx.1
    have hy' := hy.1
    rcases lt_or_gt_of_ne hjl with h | h
    · have hjl' : (j : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast (show j+1 ≤ l by omega)
      exact (not_lt_of_ge (hx'.2.trans (mul_le_mul_of_nonneg_left hjl' hp.le))) hy'.1
    · have hlj' : (l : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show l+1 ≤ j by omega)
      exact (not_lt_of_ge (hy'.2.trans (mul_le_mul_of_nonneg_left hlj' hp.le))) hx'.1
  have hEq : {b ∈ Ioc (0 : ℝ) p | ∃ j : ℤ, b+p*(j : ℝ) ∈ S} = ⋃ j, T j ⁻¹' U j := by
    ext b
    simp only [mem_ofPred_eq,mem_iUnion,mem_preimage,U,mem_inter_iff,hTapply]
    constructor
    · rintro ⟨hb,j,hj⟩
      refine ⟨j,⟨?_,?_⟩,hj⟩
      · linarith only [hb.1]
      · rw [mul_add,mul_one]
        linarith only [hb.2]
    · rintro ⟨j,hb,hj⟩
      refine ⟨⟨?_,?_⟩,j,hj⟩
      · linarith only [hb.1]
      · have hu := hb.2
        rw [mul_add,mul_one] at hu
        linarith
  rw [hEq]
  refine (measure_iUnion_le _).trans ?_
  have hT (j : ℤ) : MeasurePreserving (T j) volume volume :=
    measurePreserving_add_right volume (p*(j : ℝ))
  simp_rw [fun j => (hT j).measure_preimage (hU j).nullMeasurableSet]
  rw [← measure_iUnion hDis hU]
  exact measure_mono (iUnion_subset fun j => inter_subset_right)

/-- For the high-energy chart the free resonant phase set has measure
at most a fixed multiple of (L/sqrt E). The bound is uniform in all
channels satisfying (q^2 B_{max} le E/2). -/
theorem volume_layeredEnergy_freePhases_le (F B : ℝ → ℝ) {Bmax Flo Fhi p L q E : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hp : 0 < p)
    (hL : 0 ≤ L) (hE : 0 < E) (hq : q^2*Bmax ≤ E/2) (hLarge : 4*Fhi*L ≤ E) :
    let e := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
    volume {b ∈ Ioc (0 : ℝ) p | ∃ j : ℤ, |(b+p*(j : ℝ))^2-e| ≤ L} ≤
      ENNReal.ofReal (2*L/Real.sqrt (E/(4*Fhi))) := by
  dsimp only
  let r := q^2/E
  let ℓ := opticalLength F (layeredEnergyWeight B r)
  let e := E*ℓ^2
  have hFhi : 0 < Fhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  have hr0 : 0 ≤ r := div_nonneg (sq_nonneg _) hE.le
  have hrmax : r*Bmax ≤ 1/2 := by
    dsimp only [r]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hE).mpr
    linarith
  have hℓlo := (layeredEnergyOpticalLength_bounds F B hF hB hFlo hFbounds hr0 hB0 hBmax hrmax).1
  have hs : (1/2)/Fhi ≤ ℓ^2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (1/2)/Fhi)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hℓlo 2
  have hEL : L ≤ E/(4*Fhi) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*Fhi)).mpr
    linarith
  have he : E/(4*Fhi) ≤ e-L := by
    have hm := mul_le_mul_of_nonneg_left hs hE.le
    have hscale : E*((1/2)/Fhi) = 2*(E/(4*Fhi)) := by
      field_simp
      all_goals ring
    rw [hscale] at hm
    dsimp only [e]
    linarith
  have hS : MeasurableSet (squaredBand e L) :=
    (isClosed_le (by fun_prop : Continuous fun q : ℝ => |q^2-e|) continuous_const).measurableSet
  refine (volume_foldedPhaseSet_le hp (squaredBand e L) hS).trans
    ((volume_squaredBand_le e hL).trans (ENNReal.ofReal_le_ofReal ?_))
  change 2*(Real.sqrt (e+L)-Real.sqrt (e-L)) ≤ 2*L/Real.sqrt (E/(4*Fhi))
  let a := Real.sqrt (e-L)
  let b := Real.sqrt (e+L)
  let t := Real.sqrt (E/(4*Fhi))
  have ht₀ : 0 < E/(4*Fhi) := by positivity
  have ht : 0 < t := Real.sqrt_pos.mpr ht₀
  have ha : t ≤ a := Real.sqrt_le_sqrt he
  have hb : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha₂ : a^2 = e-L := Real.sq_sqrt (ht₀.le.trans he)
  have hb₂ : b^2 = e+L := Real.sq_sqrt (by linarith only [he,hL,ht₀])
  have hprod := mul_le_mul_of_nonneg_right (show 2*t ≤ b+a by linarith) (sub_nonneg.mpr hb)
  apply (le_div_iff₀ ht).mpr
  nlinarith only [hprod,ha₂,hb₂]

end PeriodicAcoustic.Class41
