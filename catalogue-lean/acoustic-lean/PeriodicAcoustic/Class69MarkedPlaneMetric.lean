import PeriodicAcoustic.Class69LiouvilleConformalVariation
import PeriodicAcoustic.Class69MassChartSlices

/-! Conformal equivalence in the fixed planar marking is compatible
with the actual triangular restriction and with composition. -/

noncomputable section

open scoped ContDiff Matrix BigOperators

namespace PeriodicAcoustic.Class69

open Class35 Class43

abbrev PlaneMetric := TransversePhase → Matrix (Fin 2) (Fin 2) ℝ

def planeJacobian (F : TransversePhase → TransversePhase) (z : TransversePhase) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (fderiv ℝ F z).toLinearMap.toMatrix'

structure MarkedPlaneMetricMap (F : TransversePhase → TransversePhase) (A B : PlaneMetric) : Prop where
  smooth : ContDiff ℝ ∞ F
  marked : ∀ (n : Fin 2 → ℤ) z,
    F (fun i => (n i:ℝ)+z i) = fun i => (n i:ℝ)+F z i
  metric : ∀ z, ∃ w : ℝ, 0 < w ∧ (planeJacobian F z)ᵀ * B (F z) * planeJacobian F z = w • A z

@[simp] theorem planeJacobian_id (z : TransversePhase) :
    planeJacobian id z = 1 := by
  rw [planeJacobian,fderiv_id]
  exact LinearMap.toMatrix'_id

private theorem planeJacobian_comp {F G : TransversePhase → TransversePhase}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (z : TransversePhase) :
    planeJacobian (G ∘ F) z = planeJacobian G (F z) * planeJacobian F z := by
  have h := ((hG.differentiable (by simp) (F z)).hasFDerivAt.comp z
    (hF.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [planeJacobian,h]
  exact LinearMap.toMatrix'_comp _ _

theorem MarkedPlaneMetricMap.comp {F G : TransversePhase → TransversePhase}
    {A B C : PlaneMetric} (hG : MarkedPlaneMetricMap G B C)
    (hF : MarkedPlaneMetricMap F A B) :
    MarkedPlaneMetricMap (G ∘ F) A C := by
  refine ⟨hG.smooth.comp hF.smooth,fun n z => ?_,fun z => ?_⟩
  · simp only [Function.comp_apply,hF.marked,hG.marked]
  · obtain ⟨u,hu,hFu⟩ := hF.metric z
    obtain ⟨v,hv,hGv⟩ := hG.metric (F z)
    let J := planeJacobian F z
    let K := planeJacobian G (F z)
    refine ⟨v*u,mul_pos hv hu,?_⟩
    rw [planeJacobian_comp hF.smooth hG.smooth]
    change (K*J)ᵀ*C (G (F z))*(K*J) = _
    calc
      _ = Jᵀ*(Kᵀ*C (G (F z))*K)*J := by simp only [Matrix.transpose_mul,mul_assoc]
      _ = Jᵀ*(v • B (F z))*J := by rw [hGv]
      _ = v • (Jᵀ*B (F z)*J) := by rw [Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by rw [hFu,smul_smul]

theorem MarkedPlaneMetricMap.inverse {F G : TransversePhase → TransversePhase}
    {A B : PlaneMetric} (hF : MarkedPlaneMetricMap F A B)
    (hG : ContDiff ℝ ∞ G)
    (hmark : ∀ (n : Fin 2 → ℤ) z, G (fun i => (n i:ℝ)+z i) = fun i => (n i:ℝ)+G z i)
    (hr : Function.RightInverse G F) : MarkedPlaneMetricMap G B A := by
  refine ⟨hG,hmark,fun z => ?_⟩
  have heq : F ∘ G = id := funext hr
  let J := planeJacobian F (G z)
  let K := planeJacobian G z
  have hJK : J*K = 1 := by
    have h := planeJacobian_comp hG hF.smooth z
    rw [heq] at h
    simpa only [planeJacobian_id,J,K] using h.symm
  obtain ⟨a,ha,hA⟩ := hF.metric (G z)
  rw [hr] at hA
  have hB : B z = a • (Kᵀ * A (G z) * K) := by
    calc
      B z = (J*K)ᵀ * B z * (J*K) := by rw [hJK,Matrix.transpose_one,one_mul,mul_one]
      _ = Kᵀ*(Jᵀ*B z*J)*K := by simp only [Matrix.transpose_mul,mul_assoc]
      _ = Kᵀ*(a • A (G z))*K := by rw [hA]
      _ = _ := by rw [Matrix.mul_smul,Matrix.smul_mul]
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  change Kᵀ*A (G z)*K = _
  rw [hB,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

def productPlaneMetric (p q : PositiveMarkedAxis) : PlaneMetric :=
  fun z => Matrix.diagonal ![(p.profile (z 0))^2,(q.profile (z 1))^2]

private def pairAsPlane : (ℝ × ℝ) →L[ℝ] TransversePhase :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ))

private def planeAsPair : TransversePhase →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

private theorem planeAsPair_deriv (F : TransversePhase → TransversePhase) (hF : ContDiff ℝ ∞ F)
    (z w : ℝ × ℝ) :
    fderiv ℝ (planeAsPair ∘ F ∘ pairAsPlane) z w =
      planeAsPair (fderiv ℝ F (pairAsPlane z) (pairAsPlane w)) := by
  have h := ((planeAsPair.hasFDerivAt.comp (pairAsPlane z)
    (hF.differentiable (by simp) (pairAsPlane z)).hasFDerivAt).comp z
      pairAsPlane.hasFDerivAt).fderiv
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w) h

/-- A marked conformal map between product metrics with different
aspect ratios cannot exist in the two-dimensional vector coordinates. -/
theorem MarkedPlaneMetricMap.product_ratio_eq
    (p q P Q : PositiveMarkedAxis) {F}
    (h : MarkedPlaneMetricMap F (productPlaneMetric p q) (productPlaneMetric P Q)) :
    Q.length/P.length = q.length/p.length := by
  let G := planeAsPair ∘ F ∘ pairAsPlane
  have hG : ContDiff ℝ ∞ G := planeAsPair.contDiff.comp (h.smooth.comp pairAsPlane.contDiff)
  refine product_marked_ratio_eq_of_metric p q P Q G hG ?_ ?_ ?_
  · intro z
    have hh := h.marked (![1,0] : Fin 2 → ℤ) (pairAsPlane z)
    have he : pairAsPlane (z.1+1,z.2) = fun i : Fin 2 => ((![1,0] : Fin 2 → ℤ) i:ℝ)+pairAsPlane z i := by
      funext i
      fin_cases i
      · change z.1+1 = ((1:ℤ):ℝ)+z.1
        rw [Int.cast_one]
        ring
      · change z.2 = ((0:ℤ):ℝ)+z.2
        rw [Int.cast_zero,zero_add]
    change planeAsPair (F (pairAsPlane (z.1+1,z.2))) = _
    rw [he,hh]
    simp [planeAsPair,G,add_comm]
  · intro z
    have hh := h.marked (![0,1] : Fin 2 → ℤ) (pairAsPlane z)
    have he : pairAsPlane (z.1,z.2+1) = fun i : Fin 2 => ((![0,1] : Fin 2 → ℤ) i:ℝ)+pairAsPlane z i := by
      funext i
      fin_cases i
      · change z.1 = ((0:ℤ):ℝ)+z.1
        rw [Int.cast_zero,zero_add]
      · change z.2+1 = ((1:ℤ):ℝ)+z.2
        rw [Int.cast_one]
        ring
    change planeAsPair (F (pairAsPlane (z.1,z.2+1))) = _
    rw [he,hh]
    simp [planeAsPair,G,add_comm]
  · intro z
    obtain ⟨w,hw,hm⟩ := h.metric (pairAsPlane z)
    let J := planeJacobian F (pairAsPlane z)
    have hcol₁ : (fderiv ℝ G z (1,0)) = (J 0 0,J 1 0) := by
      change fderiv ℝ (planeAsPair ∘ F ∘ pairAsPlane) z (1,0) = _
      rw [planeAsPair_deriv F h.smooth]
      have he : pairAsPlane (1,0) = Pi.single 0 1 := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      simp only [J,planeJacobian, LinearMap.toMatrix'_apply]
      rfl
    have hcol₂ : (fderiv ℝ G z (0,1)) = (J 0 1,J 1 1) := by
      change fderiv ℝ (planeAsPair ∘ F ∘ pairAsPlane) z (0,1) = _
      rw [planeAsPair_deriv F h.smooth]
      have he : pairAsPlane (0,1) = Pi.single 1 1 := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      simp only [J,planeJacobian, LinearMap.toMatrix'_apply]
      rfl
    refine ⟨w,hw,?_⟩
    rw [hcol₁,hcol₂]
    change (Jᵀ*productPlaneMetric P Q (F (pairAsPlane z))*J) =
      w • productPlaneMetric p q (pairAsPlane z) at hm
    have h₁ : (Jᵀ*productPlaneMetric P Q (F (pairAsPlane z))*J) 0 0 =
        (w • productPlaneMetric p q (pairAsPlane z)) 0 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hm
    have h₂ : (Jᵀ*productPlaneMetric P Q (F (pairAsPlane z))*J) 0 1 =
        (w • productPlaneMetric p q (pairAsPlane z)) 0 1 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hm
    have h₃ : (Jᵀ*productPlaneMetric P Q (F (pairAsPlane z))*J) 1 1 =
        (w • productPlaneMetric p q (pairAsPlane z)) 1 1 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hm
    simp only [productPlaneMetric,Matrix.mul_apply, Matrix.transpose_apply,Fin.sum_univ_two,
      Matrix.diagonal_apply,ite_true,ite_false,Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,
      Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,zero_add,add_zero,Matrix.smul_apply,
      smul_eq_mul] at h₁ h₂ h₃
    have hG₁ : (G z).1 = F (pairAsPlane z) 0 := rfl
    have hG₂ : (G z).2 = F (pairAsPlane z) 1 := rfl
    have hz₁ : pairAsPlane z 0 = z.1 := rfl
    have hz₂ : pairAsPlane z 1 = z.2 := rfl
    rw [hG₁,hG₂]
    rw [hz₁] at h₁
    rw [hz₂] at h₃
    exact ⟨by linear_combination h₁,by linear_combination h₂,by linear_combination h₃⟩

end PeriodicAcoustic.Class69

