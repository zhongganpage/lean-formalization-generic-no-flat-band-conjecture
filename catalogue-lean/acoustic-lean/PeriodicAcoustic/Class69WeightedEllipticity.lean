import PeriodicAcoustic.Class69SeparatedWeightedData
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pointwise positive continuous source blocks give an actual uniform
lower bound for the physical weighted pencil. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class69

open Class43

attribute [local instance] circleHaarMeasureSpace

private def realFieldQuadratic (A : Field) (x : Cell) (v : Fin 3 → ℝ) :=
  ∑ i, ∑ j, A x i j*(v i*v j)

theorem exists_realElliptic_of_positive_continuous_field (A : Field)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hPos : ∀ x v, v ≠ 0 → 0 < realFieldQuadratic A x v) :
    ∃ a : ℝ, 0 < a ∧ RealElliptic A a := by
  let W := EuclideanSpace ℝ (Fin 3)
  let K : Set (Cell × W) := (univ : Set Cell) ×ˢ Metric.sphere 0 1
  let Q (p : Cell × W) := realFieldQuadratic A p.1 p.2.ofLp
  have hQ : Continuous Q := by
    unfold Q realFieldQuadratic
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hA i j).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd |>.mul
          ((PiLp.continuous_apply 2 _ j).comp continuous_snd))
  have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere (0:W) 1)
  have hKn : K.Nonempty := by
    refine ⟨(0,EuclideanSpace.single (0:Fin 3) (1:ℝ)),trivial,?_⟩
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖(PiLp.single 2 (0:Fin 3) (1:ℝ) : PiLp 2 (fun _ : Fin 3 => ℝ))‖ = 1
    rw [PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) (0:Fin 3) (1:ℝ),norm_one]
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hKn hQ.continuousOn
  let a := Q p
  have hn0 : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hp.2
  have hp0 : p.2.ofLp ≠ 0 := by
    intro h
    have h' : p.2 = 0 := by
      apply WithLp.ofLp_injective
      exact h
    rw [h',norm_zero] at hn0
    exact zero_ne_one hn0
  refine ⟨a,hPos p.1 p.2.ofLp hp0,?_⟩
  intro x v
  change a*(∑ i, v i^2) ≤ realFieldQuadratic A x v
  by_cases hv : v = 0
  · simp [hv,realFieldQuadratic]
  let u : W := WithLp.toLp 2 v
  have hu : u ≠ 0 := by
    intro h
    apply hv
    exact congrArg WithLp.ofLp h
  have hu0 := norm_pos_iff.mpr hu
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    simp only [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hu0.le)]
    exact inv_mul_cancel₀ hu0.ne'
  have hxe : (x,e) ∈ K := by
    exact ⟨trivial,by simpa only [Metric.mem_sphere,dist_zero_right] using he⟩
  have h := isMinOn_iff.mp hmin (x,e) hxe
  have hScale : Q (x,e) = ‖u‖⁻¹^2*realFieldQuadratic A x v := by
    change (∑ i, ∑ j, A x i j*((‖u‖⁻¹*v i)*(‖u‖⁻¹*v j))) = _
    simp only [realFieldQuadratic,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hScale,inv_pow,← div_eq_inv_mul] at h
  have hsq : ‖u‖^2 = ∑ i, v i^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [u,Real.norm_eq_abs,sq_abs]
  rw [← hsq]
  exact (le_div_iff₀ (sq_pos_of_pos hu0)).mp h

namespace SeparatedFieldData

variable {ι : Type*} [Fintype ι] (d : SeparatedFieldData ι)

theorem field_symmetric
    (hC : ∀ k y i j, d.transverseTensor k i j y = d.transverseTensor k j i y) :
    ∀ x i j, d.field x i j = d.field x j i := by
  intro x i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · simp only [field,Fin.cases_succ,separatedCellProfile,hC]

/-- Exact source positivity hypotheses imply a uniform real ellipticity
constant, with no restriction on relative variation of the axial factors. -/
theorem source_elliptic [Nonempty ι]
    (hm : ∀ y, 0 < d.transverseMass y) (ha : ∀ t, 0 < d.axialConductivity t)
    (hb : ∀ k t, 0 < d.transverseTime k t)
    (hC : ∀ k y (v : Fin 2 → ℝ), v ≠ 0 →
      0 < ∑ i, ∑ j, d.transverseTensor k i j y*(v i*v j)) :
    ∃ a : ℝ, 0 < a ∧ RealElliptic d.field a := by
  apply exists_realElliptic_of_positive_continuous_field d.field d.field_continuous
  intro x v hv
  let y := transversePoint x
  let w := fun i : Fin 2 => v i.succ
  let T (k : ι) := ∑ i, ∑ j, d.transverseTensor k i j y*(w i*w j)
  have hT (k : ι) : 0 ≤ T k := by
    by_cases h : w = 0
    · simp only [T,h,Pi.zero_apply,mul_zero,Finset.sum_const_zero,le_refl]
    · exact (hC k y w h).le
  have hBlock : realFieldQuadratic d.field x v =
      (d.axialConductivity (x 0)*d.transverseMass y)*(v 0)^2+
        ∑ k, d.transverseTime k (x 0)*T k := by
    unfold realFieldQuadratic
    have h0 : (∑ j : Fin 3, d.field x 0 j*(v 0*v j)) =
        (d.axialConductivity (x 0)*d.transverseMass y)*(v 0)^2 := by
      rw [Fin.sum_univ_succ]
      simp [field,separatedCellProfile,y,pow_two]
    have hj (i : Fin 2) : (∑ j : Fin 3, d.field x i.succ j*(v i.succ*v j)) =
        ∑ j : Fin 2, (∑ k, d.transverseTime k (x 0)*d.transverseTensor k i j y)*(w i*w j) := by
      rw [Fin.sum_univ_succ]
      simp [field,separatedCellProfile,y,w]
    rw [Fin.sum_univ_succ,h0]
    simp_rw [hj,Finset.sum_mul]
    congr 1
    calc
      _ = ∑ i : Fin 2, ∑ k : ι, ∑ j : Fin 2,
          d.transverseTime k (x 0)*d.transverseTensor k i j y*(w i*w j) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [T,Finset.mul_sum,mul_assoc]
  rw [hBlock]
  have hAx := mul_pos (ha (x 0)) (hm y)
  by_cases h0 : v 0 = 0
  · have hw : w ≠ 0 := by
      intro h
      apply hv
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · exact congrFun h j
    rw [h0,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    exact Finset.sum_pos (fun k _ => mul_pos (hb k (x 0)) (hC k y w hw)) Finset.univ_nonempty
  · exact add_pos_of_pos_of_nonneg (mul_pos hAx (sq_pos_of_ne_zero h0))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hb k (x 0)).le (hT k))

end SeparatedFieldData

end PeriodicAcoustic.Class69
