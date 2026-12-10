import PeriodicAcoustic.Class37TransverseCoordinateTransport
import PeriodicAcoustic.Class41LayeredExample
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A marked transverse coordinate change cannot make `diag(B(z), 1)`
constant unless the layer profile is constant. The proof differentiates
the metric identities along the vertical lines of the lifted chart. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class41

open Class37 Class43

private def planeUnit (j : Fin 2) : TransversePhase := Pi.single j 1

private def planeDerivative (f : TransversePhase → TransversePhase) (j : Fin 2)
    (y : TransversePhase) : TransversePhase := fderiv ℝ f y (planeUnit j)

private theorem hasDerivAt_plane_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : TransversePhase → E) (hf : Differentiable ℝ f) (y : TransversePhase)
    (j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (y+s • planeUnit j))
      (fderiv ℝ f (y+t • planeUnit j) (planeUnit j)) t := by
  have hline : HasDerivAt (fun s : ℝ => y+s • planeUnit j) (planeUnit j) t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (planeUnit j)).const_add y
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hline

private theorem planeDerivative_smooth (f : TransversePhase → TransversePhase)
    (hf : ContDiff ℝ ∞ f) (j : Fin 2) : ContDiff ℝ ∞ (planeDerivative f j) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem planeDerivative_mixed (f : TransversePhase → TransversePhase)
    (hf : ContDiff ℝ ∞ f) (i j : Fin 2) (y : TransversePhase) :
    planeDerivative (planeDerivative f i) j y = planeDerivative (planeDerivative f j) i y := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (x := y) (by simp : minSmoothness ℝ 2 ≤ ∞)
  have h (r : Fin 2) : fderiv ℝ (planeDerivative f r) y = (fderiv ℝ (fderiv ℝ f) y).flip (planeUnit r) := by
    change fderiv ℝ (fun z => (fderiv ℝ f z) (planeUnit r)) y = _
    rw [fderiv_clm_apply (hd y) (differentiableAt_const (planeUnit r))]
    simp
  change (fderiv ℝ (planeDerivative f i) y) (planeUnit j) =
    (fderiv ℝ (planeDerivative f j) y) (planeUnit i)
  rw [h i,h j]
  exact hsym (planeUnit j) (planeUnit i)

private def adjPair (a b c : ℝ) (u v : TransversePhase) : ℝ :=
  c*u 0*v 0-b*(u 0*v 1+u 1*v 0)+a*u 1*v 1

private theorem adjPair_comm (a b c : ℝ) (u v : TransversePhase) :
    adjPair a b c u v = adjPair a b c v u := by
  unfold adjPair
  ring

private theorem adjPair_hasDerivAt (a b c : ℝ)
    {u v : ℝ → TransversePhase} {u' v' : TransversePhase} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => adjPair a b c (u s) (v s))
      (adjPair a b c u' (v t)+adjPair a b c (u t) v') t := by
  have hu' (i : Fin 2) : HasDerivAt (fun s => u s i) (u' i) t :=
    (ContinuousLinearMap.proj i : TransversePhase →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv' (i : Fin 2) : HasDerivAt (fun s => v s i) (v' i) t :=
    (ContinuousLinearMap.proj i : TransversePhase →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have h := (((hu' 0).mul (hv' 0)).const_mul c).sub
    ((((hu' 0).mul (hv' 1)).add ((hu' 1).mul (hv' 0))).const_mul b) |>.add
      (((hu' 1).mul (hv' 1)).const_mul a)
  have hfun : (fun s => adjPair a b c (u s) (v s)) =
      (((fun s => c*((fun s => u s 0)*(fun s => v s 0)) s) -
        fun s => b*(((fun s => u s 0)*(fun s => v s 1))+((fun s => u s 1)*(fun s => v s 0))) s) +
        fun s => a*((fun s => u s 1)*(fun s => v s 1)) s) := by
    funext s
    simp only [adjPair,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  have hval : adjPair a b c u' (v t)+adjPair a b c (u t) v' =
      c*(u' 0*v t 0+u t 0*v' 0)-b*(u' 0*v t 1+u t 0*v' 1+(u' 1*v t 0+u t 1*v' 0))+
      a*(u' 1*v t 1+u t 1*v' 1) := by
    unfold adjPair
    ring
  rw [hfun,hval]
  exact h

private def planeCross (u v : TransversePhase) : ℝ := u 0*v 1-u 1*v 0

private theorem adjPair_zero_of_perp {a b c : ℝ} {u v w : TransversePhase}
    (hd : a*c-b^2 ≠ 0) (hJ : planeCross u v ≠ 0)
    (hu : adjPair a b c u w = 0) (hv : adjPair a b c v w = 0) : w = 0 := by
  have h0 : planeCross u v * (c*w 0-b*w 1) = 0 := by
    unfold planeCross adjPair at *
    linear_combination v 1 * hu - u 1 * hv
  have h1 : planeCross u v * (a*w 1-b*w 0) = 0 := by
    unfold planeCross adjPair at *
    linear_combination u 0 * hv - v 0 * hu
  have hc := (mul_eq_zero.mp h0).resolve_left hJ
  have ha := (mul_eq_zero.mp h1).resolve_left hJ
  have hw0 : (a*c-b^2)*w 0 = 0 := by linear_combination a*hc+b*ha
  have hw1 : (a*c-b^2)*w 1 = 0 := by linear_combination b*hc+c*ha
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp hw0).resolve_left hd
  · exact (mul_eq_zero.mp hw1).resolve_left hd

private theorem adjPair_constant_direction (a b c : ℝ)
    (u v : TransversePhase → TransversePhase) (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) {K : ℝ} (hval : ∀ y, adjPair a b c (u y) (v y) = K)
    (j : Fin 2) (y : TransversePhase) :
    adjPair a b c (planeDerivative u j y) (v y) +
      adjPair a b c (u y) (planeDerivative v j y) = 0 := by
  have h := adjPair_hasDerivAt a b c (hasDerivAt_plane_line u hu y j 0)
    (hasDerivAt_plane_line v hv y j 0)
  have hfun : (fun t : ℝ => adjPair a b c (u (y+t • planeUnit j))
      (v (y+t • planeUnit j))) = fun _ => K := funext fun _ => hval _
  rw [hfun] at h
  simpa only [zero_smul,add_zero,planeDerivative] using h.unique (hasDerivAt_const 0 K)

private theorem constant_along_vertical (f : TransversePhase → TransversePhase)
    (hf : Differentiable ℝ f) (hvert : ∀ y, planeDerivative f 1 y = 0)
    (y : TransversePhase) (t : ℝ) : f (y+t • planeUnit 1) = f y := by
  have hd (t : ℝ) : HasDerivAt (fun s => f (y+s • planeUnit 1)) 0 t := by
    have he := hasDerivAt_plane_line f hf y 1 t
    change HasDerivAt _ (planeDerivative f 1 (y+t • planeUnit 1)) _ at he
    rwa [hvert] at he
  simpa only [zero_smul,add_zero] using
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

private theorem layer_constant_of_marked_jacobian (Φ : TransversePhase → TransversePhase)
    (hΦ : ContDiff ℝ ∞ Φ) (hperiod : ∀ y, Φ (y+planeUnit 1) = Φ y+planeUnit 1)
    (B : ℝ → ℝ) (a b c : ℝ) (hdet : a*c-b^2 ≠ 0)
    (hmetric : ∀ y,
      let X := planeDerivative Φ 0 y
      let Z := planeDerivative Φ 1 y
      a = B (y 1)*(X 0)^2+(Z 0)^2 ∧
      b = B (y 1)*X 0*X 1+Z 0*Z 1 ∧
      c = B (y 1)*(X 1)^2+(Z 1)^2) :
    ∀ z, B z = B 0 := by
  let X := planeDerivative Φ 0
  let Z := planeDerivative Φ 1
  let d := a*c-b^2
  have hXX (y : TransversePhase) : adjPair a b c (X y) (X y) = (planeCross (X y) (Z y))^2 := by
    obtain ⟨ha,hb,hc⟩ := hmetric y
    change a = B (y 1)*(X y 0)^2+(Z y 0)^2 at ha
    change b = B (y 1)*X y 0*X y 1+Z y 0*Z y 1 at hb
    change c = B (y 1)*(X y 1)^2+(Z y 1)^2 at hc
    rw [ha,hb,hc]
    unfold adjPair planeCross
    ring
  have hXZ (y : TransversePhase) : adjPair a b c (X y) (Z y) = 0 := by
    obtain ⟨ha,hb,hc⟩ := hmetric y
    change a = B (y 1)*(X y 0)^2+(Z y 0)^2 at ha
    change b = B (y 1)*X y 0*X y 1+Z y 0*Z y 1 at hb
    change c = B (y 1)*(X y 1)^2+(Z y 1)^2 at hc
    rw [ha,hb,hc]
    unfold adjPair
    ring
  have hZZ (y : TransversePhase) : adjPair a b c (Z y) (Z y) = d := by
    obtain ⟨ha,hb,hc⟩ := hmetric y
    change a = B (y 1)*(X y 0)^2+(Z y 0)^2 at ha
    change b = B (y 1)*X y 0*X y 1+Z y 0*Z y 1 at hb
    change c = B (y 1)*(X y 1)^2+(Z y 1)^2 at hc
    dsimp only [d]
    rw [ha,hb,hc]
    unfold adjPair
    ring
  have hDet (y : TransversePhase) : d = B (y 1)*(planeCross (X y) (Z y))^2 := by
    obtain ⟨ha,hb,hc⟩ := hmetric y
    change a = B (y 1)*(X y 0)^2+(Z y 0)^2 at ha
    change b = B (y 1)*X y 0*X y 1+Z y 0*Z y 1 at hb
    change c = B (y 1)*(X y 1)^2+(Z y 1)^2 at hc
    dsimp only [d]
    rw [ha,hb,hc]
    unfold planeCross
    ring
  have hJ (y : TransversePhase) : planeCross (X y) (Z y) ≠ 0 := by
    intro hy
    exact hdet (by simpa only [hy,zero_pow (by decide : 2 ≠ 0),mul_zero] using hDet y)
  have hXd : Differentiable ℝ X := (planeDerivative_smooth Φ hΦ 0).differentiable (by simp)
  have hZd : Differentiable ℝ Z := (planeDerivative_smooth Φ hΦ 1).differentiable (by simp)
  have hmixed (y : TransversePhase) : planeDerivative X 1 y = planeDerivative Z 0 y :=
    planeDerivative_mixed Φ hΦ 0 1 y
  have hvZ (y : TransversePhase) : planeDerivative Z 1 y = 0 := by
    have hZe (j : Fin 2) : adjPair a b c (Z y) (planeDerivative Z j y) = 0 := by
      have he := adjPair_constant_direction a b c Z Z hZd hZd hZZ j y
      rw [adjPair_comm a b c (planeDerivative Z j y) (Z y)] at he
      linarith
    have hXe := adjPair_constant_direction a b c X Z hXd hZd hXZ 1 y
    rw [hmixed y,adjPair_comm a b c (planeDerivative Z 0 y) (Z y),hZe 0,zero_add] at hXe
    exact adjPair_zero_of_perp hdet (hJ y) hXe (hZe 1)
  have hΦd := hΦ.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hZ (y : TransversePhase) : Z y = planeUnit 1 := by
    let g (t : ℝ) := Φ (y+t • planeUnit 1)-t • Z y
    have hg (t : ℝ) : HasDerivAt g 0 t := by
      have ht := hasDerivAt_plane_line Φ hΦd y 1 t
      change HasDerivAt _ (Z (y+t • planeUnit 1)) _ at ht
      have ht' : HasDerivAt (fun s : ℝ => Φ (y+s • planeUnit 1)) (Z y) t := by
        rwa [constant_along_vertical Z hZd hvZ y t] at ht
      have he : g = (fun s => Φ (y+s • planeUnit 1)) - (fun s => s • Z y) := rfl
      rw [he]
      simpa only [id_eq,one_smul,sub_self] using ht'.sub ((hasDerivAt_id t).smul_const (Z y))
    have hg1 := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
    have he : Φ y+planeUnit 1-Z y = Φ y := by
      simpa only [g,one_smul,zero_smul,add_zero,sub_zero,hperiod y] using hg1
    exact add_left_cancel (sub_eq_iff_eq_add.mp he).symm
  have hvX (y : TransversePhase) : planeDerivative X 1 y = 0 := by
    rw [hmixed y,show Z = fun _ => planeUnit 1 from funext hZ]
    simp [planeDerivative]
  intro z
  let y := z • planeUnit 1
  have hXz : X y = X 0 := by
    simpa only [zero_add] using constant_along_vertical X hXd hvX 0 z
  have hCross : planeCross (X y) (Z y) = planeCross (X 0) (Z 0) := by rw [hXz,hZ y,hZ 0]
  have he := (hDet y).symm.trans (hDet 0)
  rw [hCross,show y 1 = z by simp [y,planeUnit]] at he
  exact mul_right_cancel₀ (pow_ne_zero 2 (hJ 0)) he

private theorem transverseLift_contDiff (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection)) :
    ContDiff ℝ ∞ (transverseDisplacementLift η) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).add (hη i)

private theorem transverseProjection_line (y : TransversePhase) (j : Fin 2) (t : ℝ) :
    transverseTorusProjection (y+t • planeUnit j) =
      transverseTorusProjection y+Pi.single j (t : UnitAddCircle) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [transverseTorusProjection,planeUnit]
  · simp [transverseTorusProjection,planeUnit,Pi.single_eq_of_ne hi]

private theorem transverseLift_derivative (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (y : TransversePhase) (i j : Fin 2) :
    planeDerivative (transverseDisplacementLift η) j y i =
      transverseDisplacementMatrix η (transverseTorusProjection y) i j := by
  let Φ := transverseDisplacementLift η
  let g : ℝ → ℝ := fun t => η i (transverseTorusProjection y+Pi.single j (t : UnitAddCircle))
  have hz := hasDerivAt_plane_line Φ ((transverseLift_contDiff η hη).differentiable (by simp)) y j 0
  have hz' := (ContinuousLinearMap.proj i : TransversePhase →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hz
  have hηline := hasDerivAt_plane_line (η i ∘ transverseTorusProjection)
    ((hη i).differentiable (by simp)) y j 0
  have he : (fun t : ℝ => (η i ∘ transverseTorusProjection) (y+t • planeUnit j)) = g := by
    funext t
    exact congrArg (η i) (transverseProjection_line y j t)
  rw [he] at hηline
  have hline : HasDerivAt g (deriv g 0) 0 := hηline.deriv.symm ▸ hηline
  have hsum := (((hasDerivAt_id (0:ℝ)).mul_const (planeUnit j i)).const_add (y i)).add hline
  have hsum' : HasDerivAt (fun t : ℝ => Φ (y+t • planeUnit j) i)
      (planeUnit j i+deriv g 0) 0 := by
    have hfun : (fun t : ℝ => Φ (y+t • planeUnit j) i) =
        (fun t : ℝ => y i+id t*planeUnit j i)+g := by
      funext t
      simp only [Φ,transverseDisplacementLift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        id_eq,transverseProjection_line,g]
    rw [hfun]
    simpa only [one_mul] using hsum
  simpa [Φ,planeDerivative,planeUnit,Pi.single_apply,transverseDisplacementMatrix,g,ContinuousLinearMap.proj_apply] using
    hz'.unique hsum'

private theorem transverseLift_cross_nonzero (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hleft : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (y : TransversePhase) :
    planeCross (planeDerivative (transverseDisplacementLift η) 0 y)
      (planeDerivative (transverseDisplacementLift η) 1 y) ≠ 0 := by
  let Φ := transverseDisplacementLift η
  let Ψ := transverseDisplacementLift ζ
  let A := fderiv ℝ Φ y
  let B := fderiv ℝ Ψ (Φ y)
  have hdΦ := ((transverseLift_contDiff η hη).differentiable (by simp) y).hasFDerivAt
  have hdΨ := ((transverseLift_contDiff ζ hζ).differentiable (by simp) (Φ y)).hasFDerivAt
  have hcomp : HasFDerivAt (Ψ ∘ Φ) (B.comp A) y := hdΨ.comp y hdΦ
  have he : Ψ ∘ Φ = id := funext hleft
  rw [he] at hcomp
  have hId : B.comp A = ContinuousLinearMap.id ℝ TransversePhase := hcomp.unique (hasFDerivAt_id y)
  have hId' : B.toLinearMap.comp A.toLinearMap = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap hId
  have hdet : A.toLinearMap.det ≠ 0 := by
    intro hzero
    have h := congrArg LinearMap.det hId'
    rw [LinearMap.det_comp,hzero,mul_zero,LinearMap.det_id] at h
    exact zero_ne_one h
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_two] at hdet
  simpa only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,planeCross,planeDerivative,
    planeUnit,A,Φ,mul_comm] using hdet

/-- Any smooth marked transverse chart with a smooth left inverse that
flattens `diag(B(z),1)` forces `B` to be constant. -/
theorem layer_constant_of_flattening_transverse_chart
    (B : UnitAddCircle → ℝ) (hB : ∀ z, 0 < B z)
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hleft : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p *
      (Matrix.diagonal ![B (y 1),1] : Matrix (Fin 2) (Fin 2) ℝ) p r *
      transverseDisplacementMatrix η y j r) = C i j) :
    ∀ z : ℝ, B (z : UnitAddCircle) = B 0 := by
  let Φ := transverseDisplacementLift η
  let X := planeDerivative Φ 0
  let Z := planeDerivative Φ 1
  have hmark (y : TransversePhase) : Φ (y+planeUnit 1) = Φ y+planeUnit 1 := by
    have hphase := transverseProjection_line y 1 1
    simp only [one_smul,AddCircle.coe_period,Pi.single_zero,add_zero] at hphase
    funext i
    simp only [Φ,transverseDisplacementLift,Pi.add_apply,hphase]
    ring
  have hmetric (y : TransversePhase) :
      C 0 0 = B (y 1 : UnitAddCircle)*(X y 0)^2+(Z y 0)^2 ∧
      C 0 1 = B (y 1 : UnitAddCircle)*X y 0*X y 1+Z y 0*Z y 1 ∧
      C 1 1 = B (y 1 : UnitAddCircle)*(X y 1)^2+(Z y 1)^2 := by
    have h (i j : Fin 2) : C i j = B (y 1 : UnitAddCircle)*X y i*X y j+Z y i*Z y j := by
      have he := (hG (transverseTorusProjection y) i j).symm
      simp only [Fin.sum_univ_two,Matrix.diagonal_apply,Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,
        ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,zero_mul,zero_add,
        add_zero,mul_one,transverseTorusProjection] at he
      rw [he]
      simp only [X,Z,Φ,transverseLift_derivative η hη]
      ring
    simpa only [pow_two,mul_assoc] using And.intro (h 0 0) (And.intro (h 0 1) (h 1 1))
  have hdet : C 0 0*C 1 1-(C 0 1)^2 ≠ 0 := by
    obtain ⟨ha,hb,hc⟩ := hmetric 0
    rw [ha,hb,hc]
    have he : ((B ((0 : TransversePhase) 1 : UnitAddCircle)*(X 0 0)^2+(Z 0 0)^2)*
        (B ((0 : TransversePhase) 1 : UnitAddCircle)*(X 0 1)^2+(Z 0 1)^2)-
        (B ((0 : TransversePhase) 1 : UnitAddCircle)*X 0 0*X 0 1+Z 0 0*Z 0 1)^2) =
        B ((0 : TransversePhase) 1 : UnitAddCircle)*(planeCross (X 0) (Z 0))^2 := by
      unfold planeCross
      ring
    rw [he]
    exact mul_ne_zero (hB _).ne' (pow_ne_zero 2 (transverseLift_cross_nonzero η ζ hη hζ hleft 0))
  simpa only [AddCircle.coe_zero] using
    layer_constant_of_marked_jacobian Φ (transverseLift_contDiff η hη) hmark
      (fun z => B (z : UnitAddCircle)) (C 0 0) (C 0 1) (C 1 1) hdet hmetric

/-- The transverse block of the literal Class 41 example admits no smooth
marked flattening chart. -/
theorem layeredExample_no_marked_transverse_flattening
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i ∘ transverseTorusProjection))
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i ∘ transverseTorusProjection))
    (hleft : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (C : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p *
      (Matrix.diagonal ![layeredExampleTransverseProfile ![0,0,y 1],1] :
        Matrix (Fin 2) (Fin 2) ℝ) p r * transverseDisplacementMatrix η y j r) = C i j := by
  intro hG
  let B : UnitAddCircle → ℝ := fun z => layeredExampleTransverseProfile ![0,0,z]
  have hB (z : UnitAddCircle) : 0 < B z :=
    lt_of_lt_of_le zero_lt_one (layeredExampleTransverseProfile_floor ![0,0,z])
  have hval (z : ℝ) : B (z : UnitAddCircle) = 2+Real.cos (2*Real.pi*z) := by
    have hphase : torusProjection (![0,0,z] : Phase) = ![0,0,(z : UnitAddCircle)] := by
      funext i
      fin_cases i <;> simp [torusProjection]
    simpa [B,hphase] using
      layeredExampleTransverseProfile_lift ![0,0,z]
  have h := layer_constant_of_flattening_transverse_chart B hB η ζ hη hζ hleft C hG (1/2)
  have hzero := hval 0
  rw [AddCircle.coe_zero] at hzero
  rw [hval,hzero,mul_zero,Real.cos_zero,show 2*Real.pi*(1/2) = Real.pi by ring,Real.cos_pi] at h
  norm_num at h

end PeriodicAcoustic.Class41
