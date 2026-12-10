import PeriodicAcoustic.HermitianBoundaryPencil
import PeriodicAcoustic.ReflectedBoundaryGluing
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The Green identity compresses the reflected boundary problem to a
Hermitian pencil on the orthogonal complement of the Dirichlet obstruction.
The fluxes in this abstract theorem are Hilbert-space representatives of
the conormal functionals on the trace space. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.ReflectedBoundaryTraces

variable {S H : Type*} [AddCommGroup S] [Module ℂ S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : ReflectedBoundaryTraces (S := S) (H := H))

/-- Green's identity on homogeneous solutions, with outward flux signs. -/
def GreenIdentity : Prop :=
  ∀ p q, inner ℂ (D.leftFlux p) (D.leftValue q) + inner ℂ (D.rightFlux p) (D.rightValue q) =
    inner ℂ (D.leftValue p) (D.leftFlux q) + inner ℂ (D.rightValue p) (D.rightFlux q)

omit [CompleteSpace H] in
theorem matching_leftValue_mem_orthogonal (hGreen : D.GreenIdentity)
    {z : ℂ} (hz : z ^ 2 ≠ 1) {u : S} (hu : D.rightValue u = z • D.leftValue u) :
    D.leftValue u ∈ D.obstructionᗮ := by
  have hzc : (conj z) ^ 2 ≠ 1 := by
    intro he
    apply hz
    have h := congrArg (conj : ℂ → ℂ) he
    simpa only [map_pow, Complex.conj_conj,map_one] using h
  apply (D.obstruction.mem_orthogonal _).mpr
  intro v hv
  rw [← D.matchingFlux_map_dirichlet (conj z) hzc] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  obtain ⟨hw₁,hw₂⟩ := (D.mem_dirichlet w).mp hw
  have he := hGreen (D.reflect w) u
  rw [D.value_reflect, D.rightValue_reflect, D.flux_reflect,D.rightFlux_reflect,
    hw₁,hw₂,inner_zero_left,inner_zero_left,add_zero,hu,inner_smul_right] at he
  simpa only [matchingFlux,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,
    inner_smul_left,Complex.conj_conj] using he

omit [CompleteSpace H] in
theorem matching_dirichlet_eq_zero
    (hCauchy : ∀ u, D.rightValue u = 0 → D.rightFlux u = 0 → u = 0)
    {z : ℂ} (hz : z ^ 2 ≠ 1) {u : S} (hu : u ∈ D.dirichlet) (hf : D.matchingFlux z u = 0) :
    u = 0 := by
  obtain ⟨hl,hr⟩ := (D.mem_dirichlet _).mp hu
  have h := hCauchy (u+z • D.reflect u)
    (by rw [map_add,map_smul,D.rightValue_reflect,hl,hr,smul_zero,add_zero])
    (by simpa only [matchingFlux,LinearMap.add_apply,LinearMap.smul_apply,map_add,
      map_smul,D.rightFlux_reflect] using hf)
  have hJ := congrArg D.reflect h
  rw [map_add,map_smul,map_zero,D.reflect_twice u] at hJ
  have hcomb : (1 - z^2) • u = 0 := by
    calc
      _ = (u + z • D.reflect u) - z • (D.reflect u + z • u) := by module
      _ = _ := by rw [h,hJ,smul_zero,sub_zero]
  exact (smul_eq_zero.mp hcomb).resolve_left (sub_ne_zero.mpr (Ne.symm hz))

variable [D.obstruction.HasOrthogonalProjection]

/-- The two projected conormal traces of a one-face Poisson lift. -/
def compressedTrace (flux : S →ₗ[ℂ] H)
    (P : D.obstructionᗮ →ₗ[ℂ] S) : D.obstructionᗮ →ₗ[ℂ] D.obstructionᗮ :=
  D.obstructionᗮ.orthogonalProjectionOnto.toLinearMap.comp (flux.comp P)

omit [CompleteSpace H] in
theorem compressedTrace_left_symmetric (P : D.obstructionᗮ →ₗ[ℂ] S)
    (hl : ∀ a, D.leftValue (P a) = (a : H)) (hr : ∀ a, D.rightValue (P a) = 0)
    (hGreen : D.GreenIdentity) : (D.compressedTrace D.leftFlux P).IsSymmetric := by
  intro a b
  have he := hGreen (P a) (P b)
  rw [hl,hl,hr,hr,inner_zero_right,inner_zero_left,add_zero,add_zero] at he
  simpa only [compressedTrace,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using he

omit [CompleteSpace H] in
theorem compressedTrace_right_symmetric (P : D.obstructionᗮ →ₗ[ℂ] S)
    (hl : ∀ a, D.leftValue (P a) = (a : H)) (hr : ∀ a, D.rightValue (P a) = 0)
    (hGreen : D.GreenIdentity) : (D.compressedTrace D.rightFlux P).IsSymmetric := by
  intro a b
  have he := hGreen (P a) (D.reflect (P b))
  rw [D.value_reflect,D.rightValue_reflect,D.flux_reflect,D.rightFlux_reflect,
    hl,hl,hr,hr,inner_zero_right,inner_zero_left,zero_add,add_zero] at he
  simpa only [compressedTrace,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using he

omit [CompleteSpace H] in
theorem compressedTrace_right_injective (P : D.obstructionᗮ →ₗ[ℂ] S)
    (hl : ∀ a, D.leftValue (P a) = (a : H)) (hr : ∀ a, D.rightValue (P a) = 0)
    (hCauchy : ∀ u, D.rightValue u = 0 → D.rightFlux u = 0 → u = 0) :
    Function.Injective (D.compressedTrace D.rightFlux P) := by
  intro a b hab
  have hé : D.compressedTrace D.rightFlux P (a-b) = 0 := by rw [map_sub,hab,sub_self]
  change D.obstructionᗮ.orthogonalProjectionOnto (D.rightFlux (P (a-b))) = 0 at hé
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,D.obstruction.orthogonal_orthogonal] at hé
  have hd := D.eq_zero_of_crossFlux_mem_obstruction hCauchy (P (a-b)) (hr _) hé
  have hz := (D.mem_dirichlet _).mp hd |>.1
  rw [hl] at hz
  exact sub_eq_zero.mp (Subtype.ext hz)

omit [CompleteSpace H] in
/-- Kernel vectors of the homogeneous matching problem give nonzero kernel
vectors for the compressed linear pencil, with the exact parameter change. -/
theorem matching_implies_compressed_pencil (P : D.obstructionᗮ →ₗ[ℂ] S)
    (hl : ∀ a, D.leftValue (P a) = (a : H)) (hr : ∀ a, D.rightValue (P a) = 0)
    (hGreen : D.GreenIdentity)
    (hCauchy : ∀ u, D.rightValue u = 0 → D.rightFlux u = 0 → u = 0)
    {z : ℂ} (hz₀ : z ≠ 0) (hz : z ^ 2 ≠ 1) {u : S} (hnu : u ≠ 0)
    (hv : D.rightValue u = z • D.leftValue u) (hf : D.matchingFlux z u = 0) :
    BoundaryPencilPresent (D.compressedTrace D.leftFlux P) (D.compressedTrace D.rightFlux P)
      ((1+z^2)/(2*z)) := by
  let a : D.obstructionᗮ := ⟨D.leftValue u,D.matching_leftValue_mem_orthogonal hGreen hz hv⟩
  have hna : a ≠ 0 := by
    intro e
    apply hnu
    have he : D.leftValue u = 0 := congrArg Subtype.val e
    have hd : u ∈ D.dirichlet := (D.mem_dirichlet _).mpr ⟨he,by rw [hv,he,smul_zero]⟩
    exact D.matching_dirichlet_eq_zero hCauchy hz hd hf
  have hmem := (D.reflected_boundary_matching_iff z hz (P a) (hr _)).mp
    ⟨u, by rw [hl], by rw [hl]; exact hv, hf⟩
  have hQ := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hmem
  let A := D.compressedTrace D.leftFlux P
  let B := D.compressedTrace D.rightFlux P
  change BoundaryPencilPresent A B _
  refine ⟨a,hna,?_⟩
  have hz₂ : 2*z ≠ 0 := mul_ne_zero (by norm_num) hz₀
  have hfac : (2*z)*((1+z^2)/(2*z)) = 1+z^2 := by field_simp
  have hc : (2*z) • (A a + ((1+z^2)/(2*z)) • B a) = 0 := by
    simp only [map_add,map_smul] at hQ
    rw [smul_add,smul_smul,hfac]
    exact hQ
  exact (smul_eq_zero.mp hc).resolve_left hz₂

private theorem exists_multiplier (w : ℂ) (hw : 0 < w.im) :
    ∃ z : ℂ, z ≠ 0 ∧ z^2 ≠ 1 ∧ (1+z^2)/(2*z) = w := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (w^2-1) (by decide : 0 < (2 : ℕ))
  let z := w+c
  have hroot : z^2 - (2*w)*z + 1 = 0 := by
    dsimp [z]
    linear_combination hc
  have h0 : z ≠ 0 := by
    intro e
    simp [e] at hroot
  have h2 : z^2 ≠ 1 := by
    intro e
    have hp : w*z = 1 := by linear_combination (-1/2 : ℂ)*hroot + (1/2 : ℂ)*e
    have hwp : w^2 = 1^2 := calc
      _ = w^2*z^2 := by rw [e,mul_one]
      _ = (w*z)^2 := by rw [mul_pow]
      _ = _ := by rw [hp]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwp with h | h <;> simp [h] at hw
  refine ⟨z,h0,h2,(div_eq_iff (mul_ne_zero (by norm_num) h0)).mpr ?_⟩
  linear_combination hroot

omit [CompleteSpace H] in
/-- Conditional on the cylinder trace, Poisson, Cauchy uniqueness, and
finite-index inputs, some nonzero complex multiplier has only the trivial
homogeneous matching solution. -/
theorem exists_omitting_matching_multiplier (P : D.obstructionᗮ →ₗ[ℂ] S)
    (hl : ∀ a, D.leftValue (P a) = (a : H)) (hr : ∀ a, D.rightValue (P a) = 0)
    (hGreen : D.GreenIdentity)
    (hCauchy : ∀ u, D.rightValue u = 0 → D.rightFlux u = 0 → u = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (Q : D.obstructionᗮ →ₗ[ℂ] V)
    (hQ : ∀ a ≠ 0, Q a = 0 → 0 < (inner ℂ a (D.compressedTrace D.leftFlux P a)).re) :
    ∃ z : ℂ, z ≠ 0 ∧ z^2 ≠ 1 ∧
      ∀ u : S, D.rightValue u = z • D.leftValue u → D.matchingFlux z u = 0 → u = 0 := by
  let A := D.compressedTrace D.leftFlux P
  let B := D.compressedTrace D.rightFlux P
  let U := Set.range (fun n : ℕ => (n : ℂ) + Complex.I)
  have hInf : U.Infinite := by
    apply Set.infinite_range_of_injective
    intro n m he
    exact_mod_cast (show (n : ℝ) = m by simpa using congrArg Complex.re he)
  have hU : ∀ z ∈ U, 0 < z.im := by
    rintro _ ⟨n,rfl⟩
    simp
  obtain ⟨w,hw,hnw⟩ := boundaryPencil_omitted_in_upper A B
    (D.compressedTrace_left_symmetric P hl hr hGreen)
    (D.compressedTrace_right_symmetric P hl hr hGreen)
    (D.compressedTrace_right_injective P hl hr hCauchy) Q hQ U hInf hU
  obtain ⟨z,hz₀,hz,hzw⟩ := exists_multiplier w (hU w hw)
  refine ⟨z,hz₀,hz,fun u hv hf => ?_⟩
  by_contra hnu
  apply hnw
  rw [← hzw]
  exact D.matching_implies_compressed_pencil P hl hr hGreen hCauchy hz₀ hz hnu hv hf

end PeriodicAcoustic.ReflectedBoundaryTraces
