import PeriodicAcoustic.Class69MassTransportEllipticity
import PeriodicAcoustic.PencilInvertibility

/-! Real omission and ellipticity yield an invertible physical fibre
with a nonreal axial Bloch phase. -/

noncomputable section

open Set Metric
open scoped Topology

namespace PeriodicAcoustic.Class69

def complexAxialPerturbation (k : Phase) (t : ℝ) : Fin 3 → ℂ :=
  fun i => (k i:ℂ)+(if i = 0 then (t:ℂ)*Complex.I else 0)

@[simp] theorem complexAxialPerturbation_im (k : Phase) (t : ℝ) :
    (complexAxialPerturbation k t 0).im = t := by
  simp [complexAxialPerturbation,Complex.mul_im]

theorem exists_complexAxial_isUnit_of_omitted (A : Field) (hA : BoundedField A) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k : Phase) (hk : ¬ Present A k E) :
    ∃ t : ℝ, 0 < t ∧ IsUnit (complexFormPencil A hA E (complexAxialPerturbation k t)) := by
  let P := complexFormPencil A hA E ∘ complexAxialPerturbation k
  have hContinuous : Continuous P := by
    apply (continuous_iff_continuousAt.mpr (fun z => (analyticAt_complexFormPencil A hA E z).continuousAt)).comp
    apply continuous_pi
    intro i
    change Continuous (fun t : ℝ => (k i:ℂ)+(if i = 0 then (t:ℂ)*Complex.I else 0))
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    · simp only [ite_eq_right hi,add_zero]
      exact continuous_const
  have h₀ : P 0 = formPencil A hA E k := by
    rw [formPencil_eq_complexFormPencil]
    change complexFormPencil A hA E (complexAxialPerturbation k 0) = _
    congr 1
    funext i
    simp [complexAxialPerturbation]
  have hUnit : IsUnit (P 0) := h₀.symm ▸ (isUnit_formPencil_iff_omitted A hA a ha hell E k).mpr hk
  have hOpen : IsOpen {t : ℝ | IsUnit (P t)} :=
    (Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)).preimage hContinuous
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hUnit)
  have ht : 0 < ε/2 := half_pos hε
  refine ⟨ε/2,ht,hB ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact half_lt_self hε

theorem exists_complexAxial_isUnit_of_noFlatOn (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (h : NoFlatOn A univ) :
    ∀ E : ℝ, ∃ (k : Phase) (t : ℝ), 0 < t ∧
      IsUnit (complexFormPencil A hA E (complexAxialPerturbation k t)) := by
  intro E
  obtain ⟨k,hk⟩ := h E (mem_univ E)
  obtain ⟨t,ht,hP⟩ := exists_complexAxial_isUnit_of_omitted A hA ha hell E k hk
  exact ⟨k,t,ht,hP⟩

end PeriodicAcoustic.Class69

