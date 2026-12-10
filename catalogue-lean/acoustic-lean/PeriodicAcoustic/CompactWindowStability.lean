import PeriodicAcoustic.PencilInvertibility
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.GDelta.Basic

/-! Openness on compact energy windows and the Gδ part of no-flat-band
genericity for norm-continuous coefficient families. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

variable {X : Type*} [TopologicalSpace X]

private theorem isOpen_units_on_graph :
    IsOpen {T : formGraph 0 →L[ℂ] formGraph 0 | IsUnit T} :=
  Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)

/-- Bounded multiplication operators for the entries suffice to control the
full pencil, jointly in the coefficient parameter and in real energy. -/
theorem continuous_parametric_formPencil (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j)) (k : Phase) :
    Continuous (fun p : X × ℝ => formPencil (A p.1) (hA p.1) p.2 k) := by
  unfold formPencil
  refine Continuous.sub (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_) ?_
  · exact continuous_const.clm_comp (((hc i j).comp continuous_fst).clm_comp continuous_const)
  · exact (Complex.continuous_ofReal.comp continuous_snd).smul continuous_const

/-- In an operator-norm continuous family, a compact window on which the
base tensor has no flat energy retains that property under small changes. -/
theorem eventually_noFlatOn_of_compact (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    (x₀ : X) (a : ℝ) (ha : 0 < a) (hell : RealElliptic (A x₀) a)
    (I : Set ℝ) (hI : IsCompact I) (hflat : NoFlatOn (A x₀) I) :
    ∀ᶠ x in 𝓝 x₀, NoFlatOn (A x) I := by
  apply hI.eventually_forall_of_forall_eventually
  intro E hE
  obtain ⟨k, hk⟩ := hflat E hE
  have hunit := (isUnit_formPencil_iff_omitted (A x₀) (hA x₀) a ha hell E k).mpr hk
  let P := fun p : X × ℝ => formPencil (A p.1) (hA p.1) p.2 k
  have hOpen : IsOpen (P ⁻¹' {T | IsUnit T}) := isOpen_units_on_graph.preimage
    (continuous_parametric_formPencil A hA hc k)
  have hnear : ∀ᶠ p : X × ℝ in 𝓝 (x₀, E), IsUnit (formPencil (A p.1) (hA p.1) p.2 k) :=
    hOpen.mem_nhds (show (x₀, E) ∈ P ⁻¹' {T | IsUnit T} from hunit)
  filter_upwards [hnear] with p hp
  refine ⟨k, fun h => ?_⟩
  obtain ⟨u, hu, hz⟩ := (present_iff_formPencil_kernel (A p.1) (hA p.1) p.2 k).mp h
  exact hu ((ContinuousLinearMap.isUnit_iff_bijective.mp hp).1
    (hz.trans ((formPencil (A p.1) (hA p.1) p.2 k).map_zero.symm)))

theorem isOpen_noFlatOn_of_compact (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    (hell : ∀ x, ∃ a > 0, RealElliptic (A x) a) (I : Set ℝ) (hI : IsCompact I) :
    IsOpen {x | NoFlatOn (A x) I} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨a, ha, he⟩ := hell x
  exact eventually_noFlatOn_of_compact A hA hc x a ha he I hI hx

/-- All-energy omission is a Gδ condition for continuous families of
pointwise uniformly elliptic conductivities. Density is a separate claim. -/
theorem isGδ_noFlatOn_univ (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    (hell : ∀ x, ∃ a > 0, RealElliptic (A x) a) :
    IsGδ {x | NoFlatOn (A x) univ} := by
  have hEq : {x | NoFlatOn (A x) univ} =
      ⋂ n : ℕ, {x | NoFlatOn (A x) (Icc (-(n : ℝ)) (n : ℝ))} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun h n E _ => h E (mem_univ _)
    · intro h E _
      obtain ⟨n, hn⟩ := exists_nat_gt |E|
      exact h n E (abs_le.mp hn.le)
  rw [hEq]
  exact IsGδ.iInter_of_isOpen fun _ => isOpen_noFlatOn_of_compact A hA hc hell _ isCompact_Icc

/-- A real affine line of material coefficients. -/
def affineField (A B : Field) (s : ℝ) : Field := fun x i j => A x i j + s * B x i j

theorem affineField_bounded (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (s : ℝ) :
    BoundedField (affineField A B s) := by
  constructor
  · intro i j
    exact (hA.measurable i j).add (aestronglyMeasurable_const.mul (hB.measurable i j))
  · obtain ⟨a, ha⟩ := hA.bound
    obtain ⟨b, hb⟩ := hB.bound
    refine ⟨a + |s| * b, fun i j => ?_⟩
    filter_upwards [ha i j, hb i j] with x hx hy
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg s)))

theorem fieldEntryCLM_affine (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (s : ℝ) (i j : Fin 3) :
    fieldEntryCLM (affineField A B s) (affineField_bounded A B hA hB s) i j =
      fieldEntryCLM A hA i j + (s : ℂ) • fieldEntryCLM B hB i j := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [add_apply, smul_apply]
  apply Lp.ext
  let U := fieldEntryCLM A hA i j u
  let W := fieldEntryCLM B hB i j u
  filter_upwards [fieldEntryCLM_ae _ _ i j u, fieldEntryCLM_ae A hA i j u, fieldEntryCLM_ae B hB i j u,
    Lp.coeFn_add U ((s : ℂ) • W), Lp.coeFn_smul (s : ℂ) W] with x h hx hy ha hs
  change _ = (U + (s : ℂ) • W) x
  rw [h, ha]
  simp only [Pi.add_apply, hs, U, W, Pi.smul_apply, smul_eq_mul, hx, hy, affineField,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem isGδ_affine_noFlatOn_univ (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (J : Set ℝ) (hell : ∀ s ∈ J, ∃ a > 0, RealElliptic (affineField A B s) a) :
    IsGδ {s : J | NoFlatOn (affineField A B s) univ} := by
  apply isGδ_noFlatOn_univ (fun s : J => affineField A B s) (fun s => affineField_bounded A B hA hB s)
  · intro i j
    have hfun : (fun s : J => fieldEntryCLM (affineField A B s)
        (affineField_bounded A B hA hB s) i j) =
        (fun s : J => fieldEntryCLM A hA i j + ((s : ℝ) : ℂ) • fieldEntryCLM B hB i j) :=
      funext fun s => fieldEntryCLM_affine A B hA hB s i j
    change Continuous (fun s : J => fieldEntryCLM (affineField A B s) (affineField_bounded A B hA hB s) i j)
    rw [hfun]
    exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
  · exact fun s => hell s s.2

/-- A countable exceptional set on one continuous path through each point
suffices for density of the good parameter set. The local path condition is
the precise input needed from a one-parameter theorem. -/
theorem dense_of_locally_countable_bad_paths (good : Set X)
    (hpath : ∀ x : X, ∃ p : ℝ → X, ContinuousAt p 0 ∧ p 0 = x ∧
      ∃ J ∈ 𝓝 (0 : ℝ), {s ∈ J | p s ∉ good}.Countable) : Dense good := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp, hp₀, J, hJ, hcount⟩ := hpath x
  have hpre : p ⁻¹' U ∈ 𝓝 (0 : ℝ) := hp.tendsto (hU.mem_nhds (hp₀.symm ▸ hx))
  obtain ⟨s, hs, hne⟩ := (hcount.dense_compl ℝ).inter_nhds_nonempty (inter_mem hpre hJ)
  exact ⟨p s, hne.1, by
    by_contra hbad
    exact hs ⟨hne.2, hbad⟩⟩

end PeriodicAcoustic
