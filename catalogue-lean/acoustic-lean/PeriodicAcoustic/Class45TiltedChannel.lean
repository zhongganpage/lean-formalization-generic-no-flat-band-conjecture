import PeriodicAcoustic.Class38LayeredPhysicalCross

/-! The mixed layered weak form becomes the diagonal layered form on
each fixed horizontal channel, with the last phase changed by c q. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class45

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The constant-tilt layered field after the preliminary periodic shear. -/
def tiltedLayeredField (α : Cell → ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ) : Field :=
  stationaryField α (layeredTransverseMatrix
    (fun z => B z+c^2*F z) (fun z => c*F z) F) 0

/-- The diagonal phase representing the channel with first momentum q. -/
def tiltedChannelPhase (k : Phase) (c : ℝ) (m : ℤ) : Phase :=
  fun j => if j = 2 then k j+c*(2*Real.pi*(m:ℝ)+k 1) else k j

private theorem tiltedLayeredField_entry (α : Cell → ℝ) (B F : UnitAddCircle → ℝ)
    (c : ℝ) (x : Cell) (i j : Fin 3) :
    tiltedLayeredField α B F c x i j =
      !![α x,0,0;0,B (x 2)+c^2*F (x 2),c*F (x 2);0,c*F (x 2),F (x 2)] i j := by
  have h0 (p : Fin 2) : horizontalLift 0 p 0 = 0 := rfl
  have h1 (p : Fin 2) : horizontalLift 0 p 1 = (if 0 = p then 1 else 0) := rfl
  have h2 (p : Fin 2) : horizontalLift 0 p 2 = (if 1 = p then 1 else 0) := rfl
  fin_cases i <;> fin_cases j <;>
    simp [tiltedLayeredField,stationaryField,layeredTransverseMatrix,transversePoint,h0,h1,h2]

private theorem tiltPairing (α : Cell → ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ) (x : Cell)
    (v u : Fin 3 → ℂ) :
    pairing (tiltedLayeredField α B F c) x v u =
      pairing (tiltedLayeredField α B F 0) x
        ![v 0,v 1,v 2+(c:ℂ)*v 1] ![u 0,u 1,u 2+(c:ℂ)*u 1] := by
  simp [pairing,tiltedLayeredField_entry,Fin.sum_univ_three,Matrix.of_apply,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,RCLike.inner_apply]
  ring

private theorem tiltedGrad (k : Phase) (c : ℝ) (m : ℤ) (u : formGraph k)
    (hu : physicalFirstChannel m (formGraphValue k u)) (i : Fin 3) :
    formGraphGrad (tiltedChannelPhase k c m) i
        (formGraphShift k (tiltedChannelPhase k c m) u) =
      if i = 2 then formGraphGrad k 2 u+(c:ℂ) • formGraphGrad k 1 u
      else formGraphGrad k i u := by
  rw [formGraphGrad_shift]
  by_cases hi : i = 2
  · subst i
    rw [ite_eq_left rfl,physicalFirstChannel_grad hu,smul_smul,← Complex.ofReal_mul]
    simp only [tiltedChannelPhase,ite_true,add_sub_cancel_left]
  · simp [tiltedChannelPhase,hi]

private theorem tiltedGrad_ae (k : Phase) (c : ℝ) (m : ℤ) (u : formGraph k)
    (hu : physicalFirstChannel m (formGraphValue k u)) :
    ∀ᵐ x : Cell ∂volume,
      (fun i => formGraphGrad (tiltedChannelPhase k c m) i
        (formGraphShift k (tiltedChannelPhase k c m) u) x) =
        ![formGraphGrad k 0 u x,formGraphGrad k 1 u x,
          formGraphGrad k 2 u x+(c:ℂ)*formGraphGrad k 1 u x] := by
  have h0 := tiltedGrad k c m u hu 0
  have h1 := tiltedGrad k c m u hu 1
  have h2 := tiltedGrad k c m u hu 2
  simp only [show (0 : Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,
    ite_false,ite_true] at h0 h1 h2
  filter_upwards [Lp.coeFn_add (formGraphGrad k 2 u) ((c:ℂ) • formGraphGrad k 1 u),
    Lp.coeFn_smul (c:ℂ) (formGraphGrad k 1 u)] with x ha hs
  funext i
  fin_cases i
  · exact congrArg (fun y : CellL2 => y x) h0
  · exact congrArg (fun y : CellL2 => y x) h1
  · change formGraphGrad (tiltedChannelPhase k c m) 2
      (formGraphShift k (tiltedChannelPhase k c m) u) x =
      formGraphGrad k 2 u x+(c:ℂ)*formGraphGrad k 1 u x
    rw [h2,ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]

/-- An exact form identity between the mixed channel and the diagonal
channel. It holds for all form vectors in the physical Fourier sector. -/
theorem tiltedLayered_weakForm_eq_channel
    (α : Cell → ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ) {k : Phase}
    (m : ℤ) (u v : formGraph k)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel m (formGraphValue k v)) :
    let l := tiltedChannelPhase k c m
    weakForm (tiltedLayeredField α B F c) (formGraphEquiv k v) (formGraphEquiv k u) =
      weakForm (tiltedLayeredField α B F 0)
        (formGraphEquiv l (formGraphShift k l v))
        (formGraphEquiv l (formGraphShift k l u)) := by
  dsimp only [weakForm]
  apply integral_congr_ae
  filter_upwards [tiltedGrad_ae k c m u hu,tiltedGrad_ae k c m v hv] with x hux hvx
  change pairing (tiltedLayeredField α B F c) x
    (fun i => formGraphGrad k i v x) (fun i => formGraphGrad k i u x) =
    pairing (tiltedLayeredField α B F 0) x
      (fun i => formGraphGrad (tiltedChannelPhase k c m) i
        (formGraphShift k (tiltedChannelPhase k c m) v) x)
      (fun i => formGraphGrad (tiltedChannelPhase k c m) i
        (formGraphShift k (tiltedChannelPhase k c m) u) x)
  rw [hux,hvx]
  exact tiltPairing α B F c x _ _

end PeriodicAcoustic.Class45

