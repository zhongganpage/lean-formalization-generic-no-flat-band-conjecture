import PeriodicAcoustic.Class43FibreSpectralShell
import PeriodicAcoustic.PhysicalFibreGap

/-! The exact orthogonal complement of a real fibre shell has a bounded
inverse at the shell center. The radius is a lower bound for its gap. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

theorem exists_bounded_centerInverse
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (S : X →L[ℂ] X) (hS : IsSelfAdjoint S) (E L : ℝ) (hL : 0 < L)
    (hgap : ∀ {r : ℝ}, r ∈ spectrum ℝ S → r ≠ 0 → L ≤ |r⁻¹-1-E|) :
    ∃ T : X →L[ℂ] X, ‖T‖ ≤ L⁻¹ ∧
      ((1-(E+1) • S)*T = S) ∧ (T*(1-(E+1) • S) = S) := by
  let d : ℝ := E + 1
  let den (r : ℝ) : ℝ := 1-d*r
  let g (r : ℝ) : ℝ := r / den r
  have hfactor {r : ℝ} (hr₀ : r ≠ 0) : den r = r * (r⁻¹-1-E) := by
    dsimp [den,d]
    field_simp
    ring
  have hden : ∀ r ∈ spectrum ℝ S, den r ≠ 0 := by
    intro r hr
    by_cases hr₀ : r = 0
    · simp [den,hr₀]
    rw [hfactor hr₀]
    exact mul_ne_zero hr₀ (abs_pos.mp (hL.trans_le (hgap hr hr₀)))
  have hdenCont : ContinuousOn den (spectrum ℝ S) := by
    dsimp [den]
    fun_prop
  have hgCont : ContinuousOn g (spectrum ℝ S) := continuous_id.continuousOn.div hdenCont hden
  let _ : IsometricContinuousFunctionalCalculus ℝ (X →L[ℂ] X) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  let T : X →L[ℂ] X := cfc g S
  have hT : ‖T‖ ≤ L⁻¹ := by
    change ‖cfc g S‖ ≤ L⁻¹
    apply norm_cfc_le (inv_nonneg.mpr hL.le)
    intro r hr
    by_cases hr₀ : r = 0
    · simp [g,den,hr₀,hL.le]
    have hvalue : g r = (r⁻¹-1-E)⁻¹ := by
      dsimp only [g]
      rw [hfactor hr₀]
      simpa only [mul_one,one_div] using (mul_div_mul_left (1 : ℝ) (r⁻¹-1-E) hr₀)
    rw [hvalue,norm_inv,Real.norm_eq_abs]
    exact (inv_le_inv₀ (hL.trans_le (hgap hr hr₀)) hL).mpr (hgap hr hr₀)
  have hdenR : cfc den S = 1-d • S := by
    dsimp [den]
    rw [cfc_sub (fun _ : ℝ => 1) (fun r : ℝ => d*r) S continuousOn_const (by fun_prop),
      cfc_const (1 : ℝ) S hS, map_one,cfc_const_mul_id d S hS]
  have hleft : (1-d • S)*T = S := by
    rw [← hdenR]
    change cfc den S * cfc g S = S
    rw [← cfc_mul den g S hdenCont hgCont]
    calc
      _ = cfc id S := cfc_congr fun r hr => by
        change den r * (r / den r) = r
        rw [mul_comm,div_mul_cancel₀ _ (hden r hr)]
      _ = S := cfc_id ℝ S hS
  have hright : T*(1-d • S) = S := by
    rw [← hdenR]
    change cfc g S * cfc den S = S
    rw [← cfc_mul g den S hgCont hdenCont]
    calc
      _ = cfc id S := cfc_congr fun r hr => div_mul_cancel₀ _ (hden r hr)
      _ = S := cfc_id ℝ S hS
  exact ⟨T,hT,hleft,hright⟩

theorem exists_real_label_eigenvector
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (S : X →L[ℂ] X) (hSc : IsCompactOperator S) {r : ℝ}
    (hr : r ∈ spectrum ℝ S) (hr₀ : r ≠ 0) :
    ∃ v, S v = (r : ℂ) • v ∧ v ≠ 0 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  have hsp : (r : ℂ) ∈ spectrum ℂ S := (spectrum.algebraMap_mem_iff ℂ).mpr hr
  obtain ⟨v,hv,hv₀⟩ := ((hSc.hasEigenvalue_iff_mem_spectrum hrC).mpr hsp).exists_hasEigenvector
  exact ⟨v,Module.End.mem_eigenspace_iff.mp hv,hv₀⟩

section ShellTail

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (E L : ℝ)

local notation "W" => realFibreSpectralShell A hA a ha hell hs k (E - L) (E + L)
local notation "R₀" => fibreResolvent A hA a ha hell k
local notation "H₀" => realFibreOperator A hA a ha hell k

/-- The compact reference inverse preserves the shell of the same physical fibre. -/
theorem fibreResolvent_mem_realFibreSpectralShell {x : CellL2} (hx : x ∈ W) : R₀ x ∈ W := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨fun i => ⟨R₀ (u i),?_⟩,?_⟩
  · have hu := (u i).property
    change (1 + (i.val : ℂ)) • R₀ (u i) - (u i : CellL2) = 0 at hu
    change (1 + (i.val : ℂ)) • R₀ (R₀ (u i)) - R₀ (u i) = 0
    rw [← map_smul, ← map_sub, hu, map_zero]
  · change ∑ i, R₀ (u i) = R₀ (∑ i, (u i : CellL2))
    rw [map_sum]

/-- Symmetry gives invariance of the orthogonal complement as well. -/
theorem fibreResolvent_mem_realFibreSpectralTail {x : CellL2} (hx : x ∈ Wᗮ) : R₀ x ∈ Wᗮ := by
  refine ((W).mem_orthogonal _).mpr fun y hy => ?_
  have hR := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint A hA hs a ha hell k)) y x
  exact hR.symm.trans (((W).mem_orthogonal _).mp hx _
    (fibreResolvent_mem_realFibreSpectralShell A hA a ha hell hs k E L hy))

/-- The reference resolvent restricted to the actual physical spectral tail. -/
def realFibreSpectralTailResolvent : Wᗮ →L[ℂ] Wᗮ :=
  (R₀).restrict fun _ h => fibreResolvent_mem_realFibreSpectralTail A hA a ha hell hs k E L h

local notation "S" => realFibreSpectralTailResolvent A hA a ha hell hs k E L

theorem realFibreSpectralTailResolvent_isSelfAdjoint : IsSelfAdjoint S := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint A hA hs a ha hell k)).restrict_invariant
      (fun _ h => fibreResolvent_mem_realFibreSpectralTail A hA a ha hell hs k E L h)

theorem realFibreSpectralTailResolvent_isCompactOperator : IsCompactOperator S :=
  (isCompactOperator_fibreResolvent A hA a ha hell k).restrict'
    (fun _ h => fibreResolvent_mem_realFibreSpectralTail A hA a ha hell hs k E L h)

/-- At each nonzero real spectral label of the bounded tail resolvent,
the corresponding physical energy lies at least the shell radius from the center. -/
theorem realFibreSpectralTailResolvent_label_gap {r : ℝ}
    (hr : r ∈ spectrum ℝ S) (hr₀ : r ≠ 0) : L ≤ |r⁻¹-1-E| := by
  have hSc := realFibreSpectralTailResolvent_isCompactOperator A hA a ha hell hs k E L
  obtain ⟨v,hv,hv₀⟩ := exists_real_label_eigenvector S hSc hr hr₀
  have hv' : R₀ (v : CellL2) = (r : ℂ) • (v : CellL2) :=
    congrArg (Subtype.val : Wᗮ → CellL2) hv
  have hv₀' : (v : CellL2) ≠ 0 := fun h => hv₀ (Subtype.ext h)
  let e : ℝ := r⁻¹ - 1
  have hfactor : (1 + (e : ℂ)) * (r : ℂ) = 1 := by
    simp only [e,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_one]
    calc
      _ = (r : ℂ)⁻¹ * (r : ℂ) := by ring
      _ = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀)
  have htest : fibreEigenTest A hA a ha hell e k v = 0 := by
    change (1 + (e : ℂ)) • R₀ (v : CellL2) - (v : CellL2) = 0
    rw [hv',smul_smul,hfactor,one_smul,sub_self]
  have hp := (present_iff_fibreEigenTest A hA a ha hell e k).mpr ⟨v,hv₀',htest⟩
  by_contra! h
  have he : e ∈ Icc (E-L) (E+L) := by
    rcases abs_lt.mp h with ⟨hl,hu⟩
    exact ⟨by dsimp [e]; linarith, by dsimp [e]; linarith⟩
  exact hv₀' (eq_zero_of_mem_realFibreSpectralShell_orthogonal_of_eigen
    A hA a ha hell hs k (E-L) (E+L) he hp htest v.property)

/-- A physical graph vector with its first component in the spectral tail
has its second component in that same tail. -/
theorem realFibreSpectralTail_mem_of_graph {x y : CellL2} (hx : x ∈ Wᗮ)
    (hxy : (x,y) ∈ (H₀).graph) : y ∈ Wᗮ := by
  obtain ⟨f,hf,hfy⟩ := (mem_shiftedInversePMap_graph R₀
    (fibreResolvent_injective A hA a ha hell k) x y).mp hxy
  have hfO := (W).sub_starProjection_mem_orthogonal f
  have hRpW := fibreResolvent_mem_realFibreSpectralShell A hA a ha hell hs k E L
    ((W).starProjection_apply_mem f)
  have hRpO : R₀ ((W).starProjection f) ∈ Wᗮ := by
    have hh := fibreResolvent_mem_realFibreSpectralTail A hA a ha hell hs k E L hfO
    rw [map_sub,hf] at hh
    simpa only [sub_sub_cancel] using (Wᗮ).sub_mem hx hh
  have hRz := (Submodule.disjoint_def.mp (W).orthogonal_disjoint) _ hRpW hRpO
  have hpz : (W).starProjection f = 0 := (fibreResolvent_injective A hA a ha hell k)
    (hRz.trans (R₀).map_zero.symm)
  rw [hpz,sub_zero] at hfO
  exact hfy ▸ (Wᗮ).sub_mem hfO hx

/-- The center-shifted physical fibre has a two-sided inverse on the spectral
tail, with norm at most the reciprocal of the radius. Both inverse identities
are stated on the original physical fibre graph. -/
theorem exists_realFibreSpectralTail_inverse (hL : 0 < L) :
    ∃ T : Wᗮ →L[ℂ] Wᗮ, ‖T‖ ≤ L⁻¹ ∧
      (∀ f : Wᗮ, ((T f : CellL2), (f : CellL2) + (E : ℂ) • (T f : CellL2)) ∈ (H₀).graph) ∧
      ∀ x y : Wᗮ, ((x : CellL2),(y : CellL2)) ∈ (H₀).graph → T (y-(E : ℂ) • x) = x := by
  let d : ℝ := E + 1
  have hS := realFibreSpectralTailResolvent_isSelfAdjoint A hA a ha hell hs k E L
  have hgap {r : ℝ} (hr : r ∈ spectrum ℝ S) (hr₀ : r ≠ 0) : L ≤ |r⁻¹-1-E| :=
    realFibreSpectralTailResolvent_label_gap A hA a ha hell hs k E L hr hr₀
  obtain ⟨T,hT,hleft,hright⟩ := exists_bounded_centerInverse S hS E L hL @hgap
  have hd : (d : ℂ) = (E : ℂ)+1 := Complex.ofReal_add _ _
  refine ⟨T,hT,?_,?_⟩
  · intro f
    let u := T f
    have hf := congrArg (fun B : Wᗮ →L[ℂ] Wᗮ => B f) hleft
    change u - (d : ℂ) • S u = S f at hf
    have hf' : S (f + (d : ℂ) • u) = u := by
      rw [map_add,map_smul]
      exact (sub_eq_iff_eq_add.mp hf).symm
    apply (mem_shiftedInversePMap_graph R₀
      (fibreResolvent_injective A hA a ha hell k) _ _).mpr
    refine ⟨(f : CellL2) + (d : ℂ) • (u : CellL2),congrArg Subtype.val hf',?_⟩
    rw [hd,add_smul,one_smul]
    abel
  · intro x y hxy
    let z := y + x
    obtain ⟨f,hf,hfy⟩ := (mem_shiftedInversePMap_graph R₀
      (fibreResolvent_injective A hA a ha hell k) _ _).mp hxy
    have hf' : f = (z : CellL2) := by
      change f = (y : CellL2) + (x : CellL2)
      exact sub_eq_iff_eq_add.mp hfy
    have hz : S z = x := by
      apply Subtype.ext
      change R₀ (z : CellL2) = (x : CellL2)
      rwa [← hf']
    have hT' := congrArg (fun B : Wᗮ →L[ℂ] Wᗮ => B z) hright
    change T (z - (d : ℂ) • S z) = S z at hT'
    rw [hz] at hT'
    have he : z - (d : ℂ) • x = y - (E : ℂ) • x := by
      dsimp only [z]
      rw [hd,add_smul,one_smul]
      abel
    rwa [he] at hT'

/-- Every physical graph vector in the tail sees the inverse-gap lower bound. -/
theorem realFibreSpectralTail_residual_lower (hL : 0 < L) {x y : CellL2}
    (hx : x ∈ Wᗮ) (hxy : (x,y) ∈ (H₀).graph) :
    L * ‖x‖ ≤ ‖y-(E : ℂ) • x‖ := by
  obtain ⟨T,hT,_,hinv⟩ := exists_realFibreSpectralTail_inverse A hA a ha hell hs k E L hL
  have hy := realFibreSpectralTail_mem_of_graph A hA a ha hell hs k E L hx hxy
  let x' : Wᗮ := ⟨x,hx⟩
  let y' : Wᗮ := ⟨y,hy⟩
  have hsolve := hinv x' y' hxy
  have hnorm := T.le_of_opNorm_le hT (y'-(E : ℂ) • x')
  rw [hsolve] at hnorm
  change ‖x‖ ≤ L⁻¹ * ‖y-(E : ℂ) • x‖ at hnorm
  exact ((le_inv_mul_iff₀ hL).mp hnorm)

/-- The actual spectral tail projection commutes with the reference inverse. -/
theorem realFibreSpectralTail_projection_resolvent_commute (x : CellL2) :
    (Wᗮ).starProjection (R₀ x) = R₀ ((Wᗮ).starProjection x) := by
  let Q := (Wᗮ).starProjection
  have hd : (W).starProjection x + Q x = x :=
    (W).starProjection_add_starProjection_orthogonal x
  have hW : Q (R₀ ((W).starProjection x)) = 0 := by
    apply Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _)
    rw [sub_zero]
    exact (W).le_orthogonal_orthogonal
      (fibreResolvent_mem_realFibreSpectralShell A hA a ha hell hs k E L
        ((W).starProjection_apply_mem x))
  have hO : Q (R₀ (Q x)) = R₀ (Q x) := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact fibreResolvent_mem_realFibreSpectralTail A hA a ha hell hs k E L
      ((Wᗮ).starProjection_apply_mem x)
  change Q (R₀ x) = R₀ (Q x)
  calc
    _ = Q (R₀ ((W).starProjection x + Q x)) := congrArg (fun y => Q (R₀ y)) hd.symm
    _ = R₀ (Q x) := by rw [map_add,map_add,hW,hO,zero_add]

/-- The complementary projection also commutes with the unbounded physical
fibre on its graph. In particular the projection preserves the domain. -/
theorem realFibreSpectralTail_projection_mem_graph {x y : CellL2} (hxy : (x,y) ∈ (H₀).graph) :
    ((Wᗮ).starProjection x,(Wᗮ).starProjection y) ∈ (H₀).graph := by
  obtain ⟨f,hf,hfy⟩ := (mem_shiftedInversePMap_graph R₀
    (fibreResolvent_injective A hA a ha hell k) x y).mp hxy
  let Q := (Wᗮ).starProjection
  apply (mem_shiftedInversePMap_graph R₀ (fibreResolvent_injective A hA a ha hell k)
    (Q x) (Q y)).mpr
  refine ⟨Q f,?_,by rw [← map_sub,hfy]⟩
  exact (realFibreSpectralTail_projection_resolvent_commute A hA a ha hell hs k E L f).symm.trans
    (congrArg Q hf)

/-- For any weak physical graph pair, the size of its tail component is
controlled by the projected residual at the center energy. -/
theorem realFibreSpectralTail_projected_residual_lower (hL : 0 < L)
    {x y : CellL2} (hxy : (x,y) ∈ (H₀).graph) :
    L * ‖(Wᗮ).starProjection x‖ ≤ ‖(Wᗮ).starProjection (y-(E : ℂ) • x)‖ := by
  rw [map_sub,map_smul]
  exact realFibreSpectralTail_residual_lower A hA a ha hell hs k E L hL
    ((Wᗮ).starProjection_apply_mem x)
    (realFibreSpectralTail_projection_mem_graph A hA a ha hell hs k E L hxy)

end ShellTail

end PeriodicAcoustic.Class43
