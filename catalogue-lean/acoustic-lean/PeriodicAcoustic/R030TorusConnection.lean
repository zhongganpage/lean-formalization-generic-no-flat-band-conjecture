import PeriodicAcoustic.R030PeriodicConnection
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Matrix

/-! Quotient realization of the projector, local frame, and Bloch factors. -/

noncomputable section

namespace PeriodicAcoustic.Remark030

abbrev MagneticTorus := UnitAddCircle × UnitAddCircle

def magneticProjection : Position → MagneticTorus :=
  Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)

private theorem magneticProjection_isQuotientMap : Topology.IsQuotientMap magneticProjection := by
  have h : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (h.prodMap h).isQuotientMap

private theorem unitCircle_eq_integer_translate {x y : ℝ}
    (h : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    ∃ n : ℤ, x + n = y := by
  have hzero : ((y-x : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
  have hn' : (n : ℝ) = y-x := by simpa using hn
  exact ⟨n, by linarith⟩

private theorem latticePeriodic_factorsThrough {V : Type*} {f : Position → V}
    (hf : LatticePeriodic f) : Function.FactorsThrough f magneticProjection := by
  intro p q h
  have h₁ : (p.1 : UnitAddCircle) = (q.1 : UnitAddCircle) := congrArg Prod.fst h
  have h₂ : (p.2 : UnitAddCircle) = (q.2 : UnitAddCircle) := congrArg Prod.snd h
  obtain ⟨m,hm⟩ := unitCircle_eq_integer_translate h₁
  obtain ⟨n,hn⟩ := unitCircle_eq_integer_translate h₂
  have he : (p.1 + m,p.2 + n) = q := Prod.ext hm hn
  rw [← he]
  exact (hf p m n).symm

private def magneticProjectionMap : C(Position, MagneticTorus) :=
  ⟨magneticProjection, magneticProjection_isQuotientMap.continuous⟩

def magneticDescend {V : Type*} [TopologicalSpace V] (f : Position → V)
    (hcont : Continuous f) (hper : LatticePeriodic f) : C(MagneticTorus,V) :=
  magneticProjection_isQuotientMap.lift (f := magneticProjectionMap) ⟨f,hcont⟩ (latticePeriodic_factorsThrough hper)

@[simp]
theorem magneticDescend_projection {V : Type*} [TopologicalSpace V] (f : Position → V)
    (hcont : Continuous f) (hper : LatticePeriodic f) (p : Position) :
    magneticDescend f hcont hper (magneticProjection p) = f p := by
  have h := magneticProjection_isQuotientMap.lift_comp (f := magneticProjectionMap) (⟨f,hcont⟩ : C(Position,V))
    (latticePeriodic_factorsThrough hper)
  exact congrArg (fun g : C(Position,V) => g p) h

private theorem projector_continuous : Continuous (fun p : Position => projector p.1 p.2) :=
  continuous_pi fun i => continuous_pi fun l => (projector_component_smooth i l).continuous

def magneticTorusProjector : C(MagneticTorus, MagneticMatrix) :=
  magneticDescend _ projector_continuous projector_latticePeriodic

@[simp]
theorem magneticTorusProjector_projection (p : Position) :
    magneticTorusProjector (magneticProjection p) = projector p.1 p.2 :=
  magneticDescend_projection _ _ _ p

theorem magneticTorusProjector_line (p : MagneticTorus) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
      (magneticTorusProjector p).mulVec v = v ↔ ∃ z : ℂ, v = z • w := by
  obtain ⟨x,rfl⟩ := magneticProjection_isQuotientMap.surjective p
  exact (magneticTorusProjector_projection x).symm ▸ projector_has_line_image x

private theorem northSection_continuous : Continuous northSection := by
  have h (i : Fin 3) : Continuous (fun p : Position => (normalizedTexture p.1 p.2 i : ℂ)) :=
    Complex.continuous_ofReal.comp (normalizedTexture_smooth i).continuous
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : Position => 1 + (normalizedTexture p.1 p.2 2 : ℂ))
    fun_prop
  · change Continuous (fun p : Position => (normalizedTexture p.1 p.2 0 : ℂ) +
      Complex.I * (normalizedTexture p.1 p.2 1 : ℂ))
    fun_prop

def magneticTorusNorthSection : C(MagneticTorus, Fin 2 → ℂ) :=
  magneticDescend northSection northSection_continuous northSection_latticePeriodic

theorem magneticTorusNorthSection_zero_iff (t : MagneticTorus) :
    magneticTorusNorthSection t = 0 ↔ t = magneticProjection southPreimage := by
  let x := AddCircle.equivIco (1 : ℝ) 0 t.1
  let y := AddCircle.equivIco (1 : ℝ) 0 t.2
  let p : Position := (x,y)
  have hp : p ∈ fundamentalSquare :=
    ⟨by simpa [p] using x.property, by simpa [p] using y.property⟩
  have he : magneticProjection p = t :=
    Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco
  constructor
  · intro h
    have hzero : northSection p = 0 := by
      rw [← h, ← he]
      exact (magneticDescend_projection northSection northSection_continuous northSection_latticePeriodic p).symm
    have hz : p ∈ ({southPreimage} : Set Position) := by
      rw [← northSection_zero_set_in_fundamentalSquare]
      exact ⟨hp,hzero⟩
    rw [← he, Set.mem_singleton_iff.mp hz]
  · rintro rfl
    rw [magneticTorusNorthSection, magneticDescend_projection]
    have hz : southPreimage ∈ {p ∈ fundamentalSquare | northSection p = 0} := by
      rw [northSection_zero_set_in_fundamentalSquare]
      rfl
    exact hz.2

def magneticTorusConnection (j : Fin 2) : C(MagneticTorus, MagneticMatrix) :=
  magneticDescend (magneticConnection j)
    (continuous_pi fun i => continuous_pi fun l => (magneticConnection_component_smooth j i l).continuous)
    (magneticConnection_latticePeriodic j)

def magneticTorusBlochFactor (sign : ℂ) (k : Fin 2 → ℂ) (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (hper : LatticePeriodic u) :
    C(MagneticTorus, Fin 2 → ℂ) :=
  magneticDescend (magneticBlochFactor sign k u)
    (continuous_pi fun i => (magneticBlochFactor_component_smooth sign k hu i).continuous)
    (magneticBlochFactor_latticePeriodic sign k hper)

@[simp]
theorem magneticTorusBlochFactor_projection (sign : ℂ) (k : Fin 2 → ℂ) (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (hper : LatticePeriodic u) (p : Position) :
    magneticTorusBlochFactor sign k u hu hper (magneticProjection p) = magneticBlochFactor sign k u p :=
  magneticDescend_projection _ _ _ p

end PeriodicAcoustic.Remark030
