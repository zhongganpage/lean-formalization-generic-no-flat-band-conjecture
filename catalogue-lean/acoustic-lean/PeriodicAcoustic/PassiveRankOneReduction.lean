import PeriodicAcoustic.PassiveSolenoidalReduction

/-! The exact rank-one active restriction can be tested inside the
scalar extension of its only active stiffness entry. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The passive coordinates when exactly the marked coordinate is active. -/
def passiveExcept (j : Fin 3) : Finset (Fin 3) := Finset.univ.erase j

@[simp] theorem mem_passiveExcept {j i : Fin 3} : i ∈ passiveExcept j ↔ i ≠ j := by
  simp [passiveExcept]

/-- Real phase supported on one active coordinate. -/
def rankOnePhase (j : Fin 3) (t : ℝ) : Phase := fun i => if i = j then t else 0

theorem rankOnePhase_passive_zero (j : Fin 3) (t : ℝ) :
    ∀ i ∈ passiveExcept j, rankOnePhase j t i = 0 := by
  intro i hi
  simp [rankOnePhase,(mem_passiveExcept.mp hi)]

/-- The scalar extension of the rank-one active entry, still literally a
finite Fourier tensor. -/
def TrigTensor.scalarActiveTensor (A : TrigTensor) (j : Fin 3) : TrigTensor where
  frequencies := A.frequencies
  background i l := if i = l then A.background j j else 0
  amplitude g i l := if i = l then A.amplitude g j j else 0
  background_symm i l := by simp only [eq_comm (a := i) (b := l)]
  amplitude_symm _ _ i l := by simp only [eq_comm (a := i) (b := l)]

theorem TrigTensor.scalarActiveTensor_field (A : TrigTensor) (j : Fin 3)
    (x : Cell) (i l : Fin 3) :
    (A.scalarActiveTensor j).field x i l = if i = l then A.field x j j else 0 := by
  by_cases h : i = l <;> simp [scalarActiveTensor,TrigTensor.field,h]

theorem TrigTensor.scalarActiveTensor_coefficient (A : TrigTensor) (j : Fin 3)
    (g : Index) (i l : Fin 3) :
    (A.scalarActiveTensor j).coefficient g i l = if i = l then A.coefficient g j j else 0 := by
  by_cases h : i = l <;> simp [scalarActiveTensor,TrigTensor.coefficient,h]

theorem TrigTensor.scalarActiveTensor_solenoidal {A : TrigTensor} {j : Fin 3}
    (hA : A.PassiveSolenoidalData (passiveExcept j)) :
    (A.scalarActiveTensor j).PassiveSolenoidalData (passiveExcept j) := by
  constructor
  · intro g hg i l hi hl
    rw [A.scalarActiveTensor_coefficient]
    by_cases h : i = l
    · rw [ite_eq_left h]
      exact hA.activeBlock g hg j j (by simp) (by simp)
    · rw [ite_eq_right h]
  · intro g l hl
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ l := fun h => hl (h ▸ hi)
    rw [A.scalarActiveTensor_coefficient,ite_eq_right hne,mul_zero]

theorem TrigTensor.weakForm_rankOne_eq_scalar (A : TrigTensor) (j : Fin 3) (t : ℝ)
    {v u : formGraph 0} (hv : passiveMeanGraph (passiveExcept j) 0 v = v)
    (hu : passiveMeanGraph (passiveExcept j) 0 u = u) :
    weakForm A.field (fibreChart (rankOnePhase j t) v) (fibreChart (rankOnePhase j t) u) =
      weakForm (A.scalarActiveTensor j).field (fibreChart (rankOnePhase j t) v)
        (fibreChart (rankOnePhase j t) u) := by
  have hk := rankOnePhase_passive_zero j t
  rw [weakForm_passiveMean_eq_activeBlock A.field hk hv hu,
    weakForm_passiveMean_eq_activeBlock (A.scalarActiveTensor j).field hk hv hu]
  congr 1
  funext x i l
  by_cases h : i ∈ passiveExcept j ∨ l ∈ passiveExcept j
  · rw [ite_eq_left h,ite_eq_left h]
  · have he : i = j ∧ l = j := by simpa using h
    obtain ⟨rfl,rfl⟩ := he
    simp [A.scalarActiveTensor_field]

/-- A weak eigenvector of the active restriction is a genuine weak
eigenvector of the full scalar extension at the same phase and energy. -/
theorem TrigTensor.present_scalarActiveTensor_of_presentOnPassiveMean {A : TrigTensor} {j : Fin 3}
    (hA : A.PassiveSolenoidalData (passiveExcept j)) (t E : ℝ) (W M : CellL2 →L[ℂ] CellL2)
    (hW : ∀ f, passiveMeanL2 (passiveExcept j) (W f) = W (passiveMeanL2 (passiveExcept j) f))
    (hM : ∀ f, passiveMeanL2 (passiveExcept j) (M f) = M (passiveMeanL2 (passiveExcept j) f))
    (h : PresentOnPassiveMean A.field W M (passiveExcept j) (rankOnePhase j t) E) :
    PresentWithPotentialAndMass (A.scalarActiveTensor j).field W M (rankOnePhase j t) E := by
  let P := passiveExcept j
  let k := rankOnePhase j t
  let B := A.scalarActiveTensor j
  let Q := passiveMeanGraph P 0
  let L := complexPencilWithPotential B.field B.boundedField 0 (W-(E : ℂ) • M)
    (fun i => (k i : ℂ))
  have hcomm (u : formGraph 0) : L (Q u) = Q (L u) := B.weightedPencil_passiveMean_reduce
    (A.scalarActiveTensor_solenoidal hA) (rankOnePhase_passive_zero j t) W M E hW hM u
  rw [presentWithPotentialAndMass_iff,presentWithPotential_iff_real_pencil _ B.boundedField]
  change ∃ u, u ≠ 0 ∧ L u = 0
  obtain ⟨u,hu,hfixed,htest⟩ := h
  have hfixed' : Q u = u := hfixed
  have hLfixed : Q (L u) = L u := by rw [← hcomm,hfixed']
  have htest' := htest (L u) hLfixed
  rw [A.weakForm_rankOne_eq_scalar j t hLfixed hfixed] at htest'
  have hzero := sub_eq_zero.mpr htest'
  rw [← inner_weightedPencil_realPhase B.field B.boundedField W M k E (L u) u] at hzero
  exact ⟨u,hu,inner_self_eq_zero.mp hzero⟩

end PeriodicAcoustic
