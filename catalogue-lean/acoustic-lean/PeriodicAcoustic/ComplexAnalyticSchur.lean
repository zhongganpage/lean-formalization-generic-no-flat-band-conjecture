import PeriodicAcoustic.AnalyticSchur
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A finite holomorphic determinant for a complex block pencil and analytic
continuation along a complex line from its real trace. -/

noncomputable section
open Set
open scoped BigOperators Topology

namespace PeriodicAcoustic.Schur

variable {V X Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem analyticAt_comp_complex {f : V → (Y →L[ℂ] Z)} {g : V → (X →L[ℂ] Y)} {x : V}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y).comp (g y)) x :=
  ((ContinuousLinearMap.compL ℂ X Y Z).analyticAt_bilinear (f x, g x)).comp
    (f := fun y => (f y, g y)) (hf.prod hg)

theorem analyticOnNhd_complex_det {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set V}
    (M : V → Matrix ι ι ℂ) (hM : ∀ i j, AnalyticOnNhd ℂ (fun y => M y i j) U) :
    AnalyticOnNhd ℂ (fun y => (M y).det) U := by
  intro x hx
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hM (σ i) i x hx))

/-- Invertibility of the exterior block at the center gives a connected
open chart on which a holomorphic determinant detects the full kernel. -/
theorem exists_local_complex_det [CompleteSpace Y] [FiniteDimensional ℂ X]
    (A : V → (X →L[ℂ] X)) (B : V → (Y →L[ℂ] X))
    (C : V → (X →L[ℂ] Y)) (D : V → (Y →L[ℂ] Y))
    (hA : ∀ x, AnalyticAt ℂ A x) (hB : ∀ x, AnalyticAt ℂ B x)
    (hC : ∀ x, AnalyticAt ℂ C x) (hD : ∀ x, AnalyticAt ℂ D x)
    (x : V) (hx : IsUnit (D x)) :
    ∃ U : Set V, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : V → ℂ, AnalyticOnNhd ℂ f U ∧ ∀ y ∈ U,
        ((∃ v : X × Y, v ≠ 0 ∧
          (A y v.1 + B y v.2, C y v.1 + D y v.2) = 0) ↔ f y = 0) := by
  classical
  let := NormedSpace.restrictScalars ℝ ℂ V
  change x ∈ D ⁻¹' {d | IsUnit d} at hx
  have hOpen : IsOpen (D ⁻¹' {d | IsUnit d}) :=
    Units.isOpen.preimage (continuous_iff_continuousAt.mpr fun y => (hD y).continuousAt)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hOpen x hx
  let F (y : V) : X →L[ℂ] X := A y - (B y).comp ((Ring.inverse (D y)).comp (C y))
  let b := Module.finBasis ℂ X
  let M (y : V) := LinearMap.toMatrix b b (F y).toLinearMap
  refine ⟨Metric.ball x r, Metric.mem_ball_self hr, Metric.isOpen_ball,
    (convex_ball x r).isPreconnected, fun y => (M y).det, ?_, ?_⟩
  · apply analyticOnNhd_complex_det
    intro i j y hy
    have hinv : AnalyticAt ℂ (fun z => Ring.inverse (D z)) y :=
      ((analyticOnNhd_inverse (𝕜 := ℂ) (A := Y →L[ℂ] Y)) _ (hb hy)).comp (hD y)
    have hF : AnalyticAt ℂ F y :=
      (hA y).sub (analyticAt_comp_complex (hB y) (analyticAt_comp_complex hinv (hC y)))
    let fi := (b.coord i).toContinuousLinearMap
    let ev := ContinuousLinearMap.apply ℂ X (b j)
    convert (fi.analyticAt _).comp ((ev.analyticAt _).comp hF) using 1
    ext z
    simp [M, LinearMap.toMatrix_apply, fi, ev, Module.Basis.coord_apply]
  · intro y hy
    let d := (hb hy : IsUnit (D y)).unit
    have hd : (d : Y →L[ℂ] Y) = D y := (hb hy : IsUnit (D y)).unit_spec
    let e := ContinuousLinearEquiv.ofUnit d
    change _ ↔ (LinearMap.toMatrix b b (F y).toLinearMap).det = 0
    rw [LinearMap.det_toMatrix]
    have he : (F y).toLinearMap =
        Schur.complement (A y).toLinearMap (B y).toLinearMap (C y).toLinearMap e.toLinearEquiv := by
      unfold F
      rw [← hd, Ring.inverse_unit]
      rfl
    rw [he, ← hd]
    exact Schur.exists_nonzero_solution_iff_det_eq_zero (A y).toLinearMap
      (B y).toLinearMap (C y).toLinearMap e.toLinearEquiv

end PeriodicAcoustic.Schur

namespace PeriodicAcoustic

/-- Local holomorphic equations for membership in a set. The functions and
neighborhoods can be chosen separately at every point. -/
def HasLocalHolomorphicTests {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : Set V) : Prop :=
  ∀ x : V, ∃ U : Set V, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
    ∃ f : V → ℂ, AnalyticOnNhd ℂ f U ∧ ∀ y ∈ U, (y ∈ P ↔ f y = 0)

/-- On a complex line, real-axis membership forces membership everywhere.
The first chart uses accumulation on the real axis; the rest uses connectedness. -/
theorem complex_line_locus_eq_univ {P : Set ℂ} (hP : HasLocalHolomorphicTests P)
    (hreal : ∀ r : ℝ, (r : ℂ) ∈ P) : P = Set.univ := by
  apply analytic_zero_locus_of_nonempty_interior P
  · intro x
    obtain ⟨U, hx, ho, hc, f, hf, htest⟩ := hP x
    exact ⟨U, hx, ho, hc, f, hf.restrictScalars (𝕜 := ℝ), htest⟩
  · obtain ⟨U, hzero, ho, _, f, hf, htest⟩ := hP 0
    have ht : Filter.Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      intro r hr
      simpa using hr
    have ho' : U ∈ 𝓝[≠] (0 : ℂ) := nhdsWithin_le_nhds (ho.mem_nhds hzero)
    have hrU : ∀ᶠ r : ℝ in 𝓝[≠] 0, (r : ℂ) ∈ U := ht ho'
    have hz : ∀ᶠ r : ℝ in 𝓝[≠] 0, f (r : ℂ) = 0 :=
      hrU.mono fun r hr => (htest _ hr).mp (hreal r)
    have hfz := (hf 0 hzero).frequently_zero_iff_eventually_zero.mp (ht.frequently hz.frequently)
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ho.mem_nhds hzero, hfz] with y hy hfy
    exact (htest y hy).mpr hfy

/-- Holomorphic one-dimensional restrictions inherit local scalar tests.
Taking a ball inside the inverse image preserves a connected chart. -/
theorem HasLocalHolomorphicTests.preimage_line {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {P : Set V} (hP : HasLocalHolomorphicTests P)
    (g : ℂ → V) (hg : ∀ t, AnalyticAt ℂ g t) : HasLocalHolomorphicTests (g ⁻¹' P) := by
  intro t
  obtain ⟨U, ht, hU, _, f, hf, htest⟩ := hP (g t)
  have ho : IsOpen (g ⁻¹' U) :=
    hU.preimage (continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho t ht
  exact ⟨Metric.ball t r, Metric.mem_ball_self hr, Metric.isOpen_ball,
    (convex_ball t r).isPreconnected, f ∘ g, fun u hu => (hf (g u) (hb hu)).comp (hg u),
    fun u hu => htest (g u) (hb hu)⟩

/-- Real-phase persistence reaches every complex phase by restricting to
the line Re z + t Im z; the value t=i gives the prescribed complex point. -/
theorem complex_phase_locus_eq_univ {P : Set (Fin 3 → ℂ)} (hP : HasLocalHolomorphicTests P)
    (hreal : ∀ q : Phase, (fun j => (q j : ℂ)) ∈ P) : P = Set.univ := by
  apply eq_univ_of_forall
  intro z
  let g (t : ℂ) (j : Fin 3) := ((z j).re : ℂ) + t * ((z j).im : ℂ)
  have hg (t : ℂ) : AnalyticAt ℂ g t :=
    AnalyticAt.pi fun j => analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  have htrace (r : ℝ) : g (r : ℂ) ∈ P := by
    simpa [g] using hreal (fun j => (z j).re + r * (z j).im)
  have hall := complex_line_locus_eq_univ (hP.preimage_line g hg) htrace
  have hI : g Complex.I ∈ P := (Set.eq_univ_iff_forall.mp hall) Complex.I
  have heq : g Complex.I = z := by
    funext j
    simpa only [g, mul_comm Complex.I] using (Complex.re_add_im (z j))
  rwa [heq] at hI

end PeriodicAcoustic
