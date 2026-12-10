import PeriodicAcoustic.Class47CentralSchurPencilDerivative
import PeriodicAcoustic.Class47LinkedQuadraticPencil
import PeriodicAcoustic.Class47SchurCoefficients

/-! The quadratic and cubic coefficients in the actual central Schur
compression on the full physical graph. -/

noncomputable section

open Filter Set Asymptotics
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class43
attribute [local instance] circleHaarMeasureSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compress one input-output block using the central orthogonal projections. -/
def centralSchurBlock (M N : Submodule ℂ H) [CompleteSpace M]
    (T : H →L[ℂ] H) : N →L[ℂ] M :=
  M.orthogonalProjectionOnto.comp (T.comp N.subtypeL)

omit [CompleteSpace H] in
private theorem centralSchurBlock_quadratic (M N : Submodule ℂ H) [CompleteSpace M]
    (T₀ T₁ T₂ : H →L[ℂ] H) (s : ℝ) :
    centralSchurBlock M N (T₀+s • T₁+s^2 • T₂) =
      centralSchurBlock M N T₀+s • centralSchurBlock M N T₁+
        s^2 • centralSchurBlock M N T₂ := by
  simp only [centralSchurBlock,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]

/-- The central off-diagonal blocks vanish on both sides, even if the
central kernel has multiplicity greater than one. -/
private theorem centralSchurBlock_base_offDiagonal (T : H →L[ℂ] H)
    (hs : T.toLinearMap.IsSymmetric) :
    let K := T.ker
    let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
    let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
    centralSchurBlock K K T = 0 ∧ centralSchurBlock Kᗮ K T = 0 ∧
      centralSchurBlock K Kᗮ T = 0 := by
  let K := T.ker
  let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  refine ⟨?_,?_,?_⟩
  · ext x : 1
    change K.orthogonalProjectionOnto (T (x : H)) = 0
    rw [show T x = 0 from x.property,map_zero]
  · ext x : 1
    change Kᗮ.orthogonalProjectionOnto (T (x : H)) = 0
    rw [show T x = 0 from x.property,map_zero]
  · ext x : 1
    change K.orthogonalProjectionOnto (T (x : H)) = 0
    apply K.orthogonalProjectionOnto_apply_of_mem_orthogonal
    rw [Submodule.mem_orthogonal']
    intro y hy
    have he := hs x y
    change inner ℂ (T x) y = inner ℂ (x : H) (T y) at he
    rwa [show T y = 0 from hy,inner_zero_right] at he

set_option maxHeartbeats 1300000 in
/-- On the axis of a quadratic physical pencil, the true central Schur
compression has the exact second and third coefficients, with a norm
remainder (o(s^3)) and no truncation of the complementary graph. -/
theorem centralSchurCompression_quadratic_coefficients
    (P : ℝ × ℝ → H →L[ℂ] H)
    (hSym : (P (0,0)).toLinearMap.IsSymmetric)
    (hExterior :
      let K := (P (0,0)).ker
      let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
      IsUnit (centralSchurBlock Kᗮ Kᗮ (P (0,0))))
    (T₁ T₂ : H →L[ℂ] H) (hQuad : ∀ s : ℝ, P (s,0) = P (0,0)+s • T₁+s^2 • T₂) :
    let K := (P (0,0)).ker
    let : CompleteSpace K := (P (0,0)).isClosed_ker.completeSpace_coe
    let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
    let R := Ring.inverse (centralSchurBlock Kᗮ Kᗮ (P (0,0)))
    let B₁ := centralSchurBlock K Kᗮ T₁
    let B₂ := centralSchurBlock K Kᗮ T₂
    let C₁ := centralSchurBlock Kᗮ K T₁
    let C₂ := centralSchurBlock Kᗮ K T₂
    let D₁ := centralSchurBlock Kᗮ Kᗮ T₁
    let S₂ := centralSchurBlock K K T₂-B₁.comp (R.comp C₁)
    let S₃ := B₁.comp ((R.comp (D₁.comp R)).comp C₁)-
      (B₂.comp (R.comp C₁)+B₁.comp (R.comp C₂))
    (fun s : ℝ => centralSchurCompression P (s,0)-
      (s • centralSchurBlock K K T₁+s^2 • S₂+s^3 • S₃)) =o[𝓝 0] (fun s : ℝ => s^3) := by
  let K := (P (0,0)).ker
  let : CompleteSpace K := (P (0,0)).isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let A₁ := centralSchurBlock K K T₁
  let A₂ := centralSchurBlock K K T₂
  let B₁ := centralSchurBlock K Kᗮ T₁
  let B₂ := centralSchurBlock K Kᗮ T₂
  let C₁ := centralSchurBlock Kᗮ K T₁
  let C₂ := centralSchurBlock Kᗮ K T₂
  let D₀ := centralSchurBlock Kᗮ Kᗮ (P (0,0))
  let D₁ := centralSchurBlock Kᗮ Kᗮ T₁
  let D₂ := centralSchurBlock Kᗮ Kᗮ T₂
  have hD : IsUnit D₀ := hExterior
  obtain ⟨hA₀,hC₀,hB₀⟩ := centralSchurBlock_base_offDiagonal (P (0,0)) hSym
  change centralSchurBlock K K (P (0,0)) = 0 at hA₀
  change centralSchurBlock Kᗮ K (P (0,0)) = 0 at hC₀
  change centralSchurBlock K Kᗮ (P (0,0)) = 0 at hB₀
  have he (s : ℝ) : centralSchurCompression P (s,0) =
      s • A₁+s^2 • A₂-(s • B₁+s^2 • B₂).comp
        ((Ring.inverse (D₀+s • D₁+s^2 • D₂)).comp (s • C₁+s^2 • C₂)) := by
    change centralSchurBlock K K (P (s,0))-
      (centralSchurBlock K Kᗮ (P (s,0))).comp
        ((Ring.inverse (centralSchurBlock Kᗮ Kᗮ (P (s,0)))).comp
          (centralSchurBlock Kᗮ K (P (s,0)))) = _
    rw [hQuad s]
    simp only [centralSchurBlock_quadratic,hA₀,hB₀,hC₀,zero_add,A₁,A₂,B₁,B₂,C₁,C₂,D₀,D₁,D₂]
  dsimp only
  simp_rw [he]
  simpa only [zero_add,A₁,A₂,B₁,B₂,C₁,C₂,D₀,D₁,D₂] using
    quadraticSchur_expansion 0 A₁ A₂ B₁ B₂ C₁ C₂ D₀ D₁ D₂ hD

end PeriodicAcoustic.Class47
