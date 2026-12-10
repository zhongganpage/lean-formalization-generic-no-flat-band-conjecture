import PeriodicAcoustic.BlochDensityOfStates
import PeriodicAcoustic.Class43ShellAbsorption

/-! The finite shell of a real weak Bloch fibre is the orthogonal sum
of its actual energy eigenspaces. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

section Shell

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ)

/-- The actual real weak eigenvalues in the closed energy shell. -/
def realFibreShellEnergies : Finset ℝ :=
  ((finite_bounded_weak_energies A hA hs a ha hell k hi).subset
    (t := {E | E ∈ Icc lo hi ∧ Present A k E}) (fun _ h => ⟨h.1.2,h.2⟩)).toFinset

theorem mem_realFibreShellEnergies (E : ℝ) :
    E ∈ realFibreShellEnergies A hA a ha hell hs k lo hi ↔ E ∈ Icc lo hi ∧ Present A k E :=
  Set.Finite.mem_toFinset _

private abbrev ShellEnergy :=
  {E // E ∈ realFibreShellEnergies A hA a ha hell hs k lo hi}

private abbrev ShellComponents :=
  (E : ShellEnergy A hA a ha hell hs k lo hi) →
    (fibreEigenTest A hA a ha hell E.1 k).ker

private def realFibreShellSum :
    ShellComponents A hA a ha hell hs k lo hi →ₗ[ℂ] CellL2 where
  toFun u := ∑ E : ShellEnergy A hA a ha hell hs k lo hi, (u E : CellL2)
  map_add' u v := by simp only [Pi.add_apply,Submodule.coe_add,Finset.sum_add_distrib]
  map_smul' c u := by simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,Finset.smul_sum]

/-- The physical L² subspace of sums of eigenvectors whose energies
belong to the shell. -/
def realFibreSpectralShell : Submodule ℂ CellL2 :=
  (realFibreShellSum A hA a ha hell hs k lo hi).range

instance realFibreSpectralShell_finiteDimensional :
    FiniteDimensional ℂ (realFibreSpectralShell A hA a ha hell hs k lo hi) := by
  let : ∀ E : ShellEnergy A hA a ha hell hs k lo hi,
      FiniteDimensional ℂ (fibreEigenTest A hA a ha hell E.1 k).ker :=
    fun E => finiteDimensional_fibreEigenTest_ker A hA a ha hell E.1 k
  exact LinearMap.finiteDimensional_range (realFibreShellSum A hA a ha hell hs k lo hi)

theorem realFibreSpectralShell_isClosed :
    IsClosed (realFibreSpectralShell A hA a ha hell hs k lo hi : Set CellL2) :=
  (realFibreSpectralShell A hA a ha hell hs k lo hi).closed_of_finiteDimensional

/-- The orthogonal projection onto the actual finite real fibre shell. -/
def realFibreSpectralShellProjection : CellL2 →L[ℂ] CellL2 :=
  (realFibreSpectralShell A hA a ha hell hs k lo hi).starProjection

private theorem shellComponent_weak (E : ShellEnergy A hA a ha hell hs k lo hi)
    (x : (fibreEigenTest A hA a ha hell E.1 k).ker) :
    ∃ u : FormVector k, u.val = (x : CellL2) ∧
      ∀ v : FormVector k, weakForm A v u = (E.1 : ℂ)*inner ℂ v.val u.val := by
  have hx := (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E.1 k (x : CellL2)).mp x.property
  obtain ⟨u,hu,hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hx
  exact ⟨u,hu,fun v => by rw [hw,inner_smul_right,hu]⟩

private theorem shellComponent_orthogonal
    (u : ShellComponents A hA a ha hell hs k lo hi)
    {E F : ShellEnergy A hA a ha hell hs k lo hi} (hEF : E ≠ F) :
    inner ℂ (u E : CellL2) (u F : CellL2) = 0 := by
  obtain ⟨v,hv,hev⟩ := shellComponent_weak A hA a ha hell hs k lo hi E (u E)
  obtain ⟨w,hw,hew⟩ := shellComponent_weak A hA a ha hell hs k lo hi F (u F)
  rw [← hv,← hw]
  exact inner_zero_of_distinct_weak_energies hs
    (fun h => hEF (Subtype.ext h)) v w hev hew

private theorem shellSum_graph (u : ShellComponents A hA a ha hell hs k lo hi) :
    (realFibreShellSum A hA a ha hell hs k lo hi u,
      ∑ E : ShellEnergy A hA a ha hell hs k lo hi, (E.1 : ℂ) • (u E : CellL2)) ∈
      (realFibreOperator A hA a ha hell k).graph := by
  have hg (E : ShellEnergy A hA a ha hell hs k lo hi) :
      ((u E : CellL2),(E.1 : ℂ) • (u E : CellL2)) ∈
        (realFibreOperator A hA a ha hell k).graph :=
    (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E.1 k (u E : CellL2)).mp (u E).property
  let p (E : ShellEnergy A hA a ha hell hs k lo hi) : CellL2 × CellL2 :=
    ((u E : CellL2),(E.1 : ℂ) • (u E : CellL2))
  have hsum : (∑ E, p E) ∈ (realFibreOperator A hA a ha hell k).graph :=
    (realFibreOperator A hA a ha hell k).graph.sum_mem (fun E _ => hg E)
  have he : (∑ E, p E) = (realFibreShellSum A hA a ha hell hs k lo hi u,
      ∑ E : ShellEnergy A hA a ha hell hs k lo hi, (E.1 : ℂ) • (u E : CellL2)) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
  rwa [he] at hsum

/-- The squared L² norm of a shell expansion is the sum of its squared
component norms. -/
private theorem shellSum_inner_smul
    (u : ShellComponents A hA a ha hell hs k lo hi)
    (c d : ShellEnergy A hA a ha hell hs k lo hi → ℂ) :
    inner ℂ (∑ E, c E • (u E : CellL2)) (∑ E, d E • (u E : CellL2)) =
      ∑ E, (conj (c E) * d E) * (‖(u E : CellL2)‖ : ℂ)^2 := by
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_eq_single E]
  · rw [inner_self_eq_norm_sq_to_K]
    ring_nf
    rfl
  · intro F _ hFE
    rw [shellComponent_orthogonal A hA a ha hell hs k lo hi u hFE.symm,mul_zero,mul_zero]
  · simp

private theorem shellSum_norm_sq (u : ShellComponents A hA a ha hell hs k lo hi) :
    ‖realFibreShellSum A hA a ha hell hs k lo hi u‖^2 = ∑ E, ‖(u E : CellL2)‖^2 := by
  have h := shellSum_inner_smul A hA a ha hell hs k lo hi u (fun _ => 1) (fun _ => 1)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]
  have h' := congrArg Complex.re h
  simpa only [one_smul,map_one,one_mul,Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re,
    realFibreShellSum,LinearMap.coe_mk,AddHom.coe_mk] using h'

/-- Every shell vector has a weak lift whose Rayleigh quotient is between
the two energy endpoints. -/
theorem realFibreSpectralShell_weak_rayleigh
    {x : CellL2} (hx : x ∈ realFibreSpectralShell A hA a ha hell hs k lo hi) :
    ∃ u : FormVector k, u.val = x ∧
      lo*‖x‖^2 ≤ (weakForm A u u).re ∧ (weakForm A u u).re ≤ hi*‖x‖^2 := by
  obtain ⟨c,hc⟩ := hx
  let y := ∑ E : ShellEnergy A hA a ha hell hs k lo hi, (E.1 : ℂ) • (c E : CellL2)
  have hg : (x,y) ∈ (realFibreOperator A hA a ha hell k).graph := by
    rw [← hc]
    exact shellSum_graph A hA a ha hell hs k lo hi c
  obtain ⟨u,hu,hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hg
  have hnorm : ‖x‖^2 = ∑ E, ‖(c E : CellL2)‖^2 :=
    (congrArg (fun x : CellL2 => ‖x‖^2) hc).symm.trans
      (shellSum_norm_sq A hA a ha hell hs k lo hi c)
  have henergy : (weakForm A u u).re =
      ∑ E : ShellEnergy A hA a ha hell hs k lo hi, E.1 * ‖(c E : CellL2)‖^2 := by
    rw [hw u,hu,← hc]
    have h := congrArg Complex.re
      (shellSum_inner_smul A hA a ha hell hs k lo hi c (fun _ => 1) (fun E => (E.1 : ℂ)))
    simpa only [one_smul,map_one,one_mul,Complex.re_sum,← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.ofReal_re,realFibreShellSum,LinearMap.coe_mk,AddHom.coe_mk,y] using h
  refine ⟨u,hu,?_,?_⟩
  · rw [henergy,hnorm,Finset.mul_sum]
    exact Finset.sum_le_sum fun E _ =>
      mul_le_mul_of_nonneg_right ((mem_realFibreShellEnergies A hA a ha hell hs k lo hi E.1).mp E.2).1.1
        (sq_nonneg _)
  · rw [henergy,hnorm,Finset.mul_sum]
    exact Finset.sum_le_sum fun E _ =>
      mul_le_mul_of_nonneg_right ((mem_realFibreShellEnergies A hA a ha hell hs k lo hi E.1).mp E.2).1.2
        (sq_nonneg _)

/-- The exact finite shell supplies the Rayleigh hypothesis used in the
fast shell comparison. -/
theorem realFibreSpectralShell_rayleighCeiling :
    FibreRayleighCeiling A k hi (realFibreSpectralShell A hA a ha hell hs k lo hi) := by
  intro x hx
  obtain ⟨u,hu,_,hupper⟩ := realFibreSpectralShell_weak_rayleigh A hA a ha hell hs k lo hi hx
  exact ⟨u,hu,hu.symm ▸ hupper⟩

/-- Each actual eigenspace in the energy shell is contained in the shell. -/
theorem fibreEigenTest_ker_le_realFibreSpectralShell {E : ℝ}
    (hE : E ∈ Icc lo hi) (hp : Present A k E) :
    (fibreEigenTest A hA a ha hell E k).ker ≤
      realFibreSpectralShell A hA a ha hell hs k lo hi := by
  classical
  intro x hx
  let j : ShellEnergy A hA a ha hell hs k lo hi :=
    ⟨E,(mem_realFibreShellEnergies A hA a ha hell hs k lo hi E).mpr ⟨hE,hp⟩⟩
  let c : ShellComponents A hA a ha hell hs k lo hi :=
    Function.update (fun _ => 0) j ⟨x,hx⟩
  refine ⟨c,?_⟩
  change ∑ i, (c i : CellL2) = x
  rw [Finset.sum_eq_single j]
  · simp [c]
  · intro i _ hij
    simp [c,Function.update_of_ne hij]
  · simp

/-- In the orthogonal complement of the shell, an actual fibre
eigenvector at an energy inside the shell must vanish. -/
theorem eq_zero_of_mem_realFibreSpectralShell_orthogonal_of_eigen
    {E : ℝ} (hE : E ∈ Icc lo hi) (hp : Present A k E)
    {x : CellL2} (hx : x ∈ (fibreEigenTest A hA a ha hell E k).ker)
    (hxO : x ∈ (realFibreSpectralShell A hA a ha hell hs k lo hi)ᗮ) : x = 0 :=
  (Submodule.disjoint_def.mp (realFibreSpectralShell A hA a ha hell hs k lo hi).orthogonal_disjoint)
    x (fibreEigenTest_ker_le_realFibreSpectralShell A hA a ha hell hs k lo hi hE hp hx) hxO

omit lo hi in
/-- Centering the physical fibre operator at the center of a shell of
radius `L` bounds its graph residual by `L`. -/
theorem realFibreSpectralShell_centeredResidual (E L : ℝ) (hL : 0 ≤ L)
    {x : CellL2} (hx : x ∈ realFibreSpectralShell A hA a ha hell hs k (E-L) (E+L)) :
    ∃ y, (x,y) ∈ (realFibreOperator A hA a ha hell k).graph ∧
      ‖y-(E : ℂ) • x‖ ≤ L * ‖x‖ := by
  obtain ⟨c,hc⟩ := hx
  let y := ∑ ρ : ShellEnergy A hA a ha hell hs k (E-L) (E+L), (ρ.1 : ℂ) • (c ρ : CellL2)
  let d (ρ : ShellEnergy A hA a ha hell hs k (E-L) (E+L)) : ℂ := ((ρ.1-E : ℝ) : ℂ)
  refine ⟨y,?_,?_⟩
  · rw [← hc]
    exact shellSum_graph A hA a ha hell hs k (E-L) (E+L) c
  have hresidual : y - (E : ℂ) • x = ∑ ρ, d ρ • (c ρ : CellL2) := by
    rw [← hc]
    change (∑ ρ, (ρ.1 : ℂ) • (c ρ : CellL2)) -
      (E : ℂ) • (∑ ρ, (c ρ : CellL2)) = _
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [d,Complex.ofReal_sub,sub_smul]
  have hnorm : ‖y - (E : ℂ) • x‖^2 =
      ∑ ρ : ShellEnergy A hA a ha hell hs k (E-L) (E+L), (ρ.1-E)^2 * ‖(c ρ : CellL2)‖^2 := by
    rw [hresidual,norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
    have h := congrArg Complex.re (shellSum_inner_smul A hA a ha hell hs k (E-L) (E+L) c d d)
    simpa only [d,Complex.conj_ofReal,Complex.re_sum,← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.ofReal_re,pow_two] using h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  rw [hnorm,mul_pow,← hc,shellSum_norm_sq,Finset.mul_sum]
  exact Finset.sum_le_sum fun ρ _ => by
    have hρ := ((mem_realFibreShellEnergies A hA a ha hell hs k (E-L) (E+L) ρ.1).mp ρ.2).1
    have habs : |ρ.1-E| ≤ L := abs_le.mpr ⟨by linarith [hρ.1],by linarith [hρ.2]⟩
    have hsq := (sq_le_sq₀ (abs_nonneg (ρ.1-E)) hL).mpr habs
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end Shell

end PeriodicAcoustic.Class43