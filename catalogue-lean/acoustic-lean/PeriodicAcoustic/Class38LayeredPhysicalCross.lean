import PeriodicAcoustic.Class38AxialRowShellTail
import PeriodicAcoustic.Class37LayeredOpticalChart
import PeriodicAcoustic.ScalarLeibniz

/-! The affine transverse channel identity in the original physical cell.
Only the first Fourier label is fixed; the last coordinate remains in
the weak form and is not changed to optical coordinates. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class38

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

def firstChannelCharacter (q : ℤ) : Index := ![0,q,0]

def physicalFirstChannel (m : ℤ) (f : CellL2) : Prop :=
  ∀ n : Index, n 1 ≠ m → mFourierCoeff f n = 0

def transferFirstChannel (k l : Phase) (q : ℤ) (u : formGraph k) : formGraph l :=
  formGraphShift k l (characterGraphMul k (firstChannelCharacter q) u)

@[simp] theorem transferFirstChannel_value (k l : Phase) (q : ℤ) (u : formGraph k) :
    formGraphValue l (transferFirstChannel k l q u) =
      characterL2Mul (firstChannelCharacter q) (formGraphValue k u) := by
  rw [transferFirstChannel, formGraphValue_shift, characterGraphMul_value]

theorem transferFirstChannel_support {k l : Phase} {q m : ℤ} {u : formGraph k}
    (hu : physicalFirstChannel m (formGraphValue k u)) :
    physicalFirstChannel (m+q) (formGraphValue l (transferFirstChannel k l q u)) := by
  intro n hn
  rw [transferFirstChannel_value,characterL2Mul_coeff]
  apply hu
  change n 1-q ≠ m
  omega

@[simp] theorem firstChannelCharacter_neg (q : ℤ) :
    firstChannelCharacter (-q) = -firstChannelCharacter q := by
  funext i
  fin_cases i <;> simp [firstChannelCharacter]

private theorem value_eq_of_coeff {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g :=
  mFourierBasis.repr.injective (lp.ext (funext fun n => by simpa only [mFourierBasis_repr] using h n))

theorem physicalFirstChannel_grad {k : Phase} {m : ℤ} {u : formGraph k}
    (hu : physicalFirstChannel m (formGraphValue k u)) :
    formGraphGrad k 1 u = ((2*Real.pi*(m:ℝ)+k 1 : ℝ) : ℂ) • formGraphValue k u := by
  apply value_eq_of_coeff
  intro n
  have hn := (mem_formGraph k _).mp u.property 1 n
  change mFourierCoeff (formGraphGrad k 1 u) n =
    (momentum k n 1 : ℂ) * mFourierCoeff (formGraphValue k u) n at hn
  rw [hn,← coefficientCLM_apply n (((2*Real.pi*(m:ℝ)+k 1 : ℝ) : ℂ) • formGraphValue k u),map_smul]
  rw [coefficientCLM_apply,smul_eq_mul]
  by_cases h : n 1 = m
  · simp only [momentum,h]
  · simp only [hu n h,mul_zero]

theorem transferFirstChannel_grad_offFirst {k l : Phase} (q : ℤ) (u : formGraph k)
    {i : Fin 3} (hi : i ≠ 1) (hphase : l i = k i) :
    formGraphGrad l i (transferFirstChannel k l q u) =
      characterL2Mul (firstChannelCharacter q) (formGraphGrad k i u) := by
  have hz : firstChannelCharacter q i = 0 := by
    fin_cases i <;> simp_all [firstChannelCharacter]
  rw [transferFirstChannel,formGraphGrad_shift,characterGraphMul_grad,hphase,sub_self,hz]
  simp

theorem characterL2Mul_inner_move (r : Index) (v u : CellL2) :
    inner ℂ v (characterL2Mul r u) = inner ℂ (characterL2Mul (-r) v) u := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [characterL2Mul_ae r u,characterL2Mul_ae (-r) v] with x hu hv
  rw [hu,hv]
  simp only [RCLike.inner_apply, mFourier_neg,map_mul,Complex.conj_conj]
  ring

theorem characterL2Mul_norm_eq (r : Index) (u : CellL2) : ‖characterL2Mul r u‖ = ‖u‖ := by
  have h : characterL2Mul (-r) (characterL2Mul r u) = u := by
    apply value_eq_of_coeff
    intro n
    rw [characterL2Mul_coeff,characterL2Mul_coeff,sub_neg_eq_add,add_sub_cancel_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    characterL2Mul_inner_move,h]

private theorem fieldEntry_character_commute (A : Field) (hA : BoundedField A)
    (i j : Fin 3) (r : Index) (u : CellL2) :
    fieldEntryCLM A hA i j (characterL2Mul r u) = characterL2Mul r (fieldEntryCLM A hA i j u) := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j (characterL2Mul r u),
    fieldEntryCLM_ae A hA i j u, characterL2Mul_ae r u,
    characterL2Mul_ae r (fieldEntryCLM A hA i j u)] with x hx hy hz hw
  rw [hx,hz,hw,hy]
  ring

private theorem fieldEntry_offDiagonal (A : Field) (hA : BoundedField A)
    (hdiag : ∀ x i j, i ≠ j → A x i j = 0) {i j : Fin 3} (h : i ≠ j) (u : CellL2) :
    fieldEntryCLM A hA i j u = 0 := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j u, Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx hz
  rw [hx,hdiag x i j h,Complex.ofReal_zero,zero_mul]
  exact hz.symm

private theorem weakForm_diagonal (A : Field) (hA : BoundedField A)
    (hdiag : ∀ x i j, i ≠ j → A x i j = 0) {k : Phase} (v u : formGraph k) :
    weakForm A (formGraphEquiv k v) (formGraphEquiv k u) =
      ∑ j : Fin 3, inner ℂ (formGraphGrad k j v) (fieldEntryCLM A hA j j (formGraphGrad k j u)) := by
  rw [weakForm_eq_fieldEntryCLM A hA]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ h
  change inner ℂ (formGraphGrad k i v) (fieldEntryCLM A hA i j (formGraphGrad k j u)) = 0
  rw [fieldEntry_offDiagonal A hA hdiag h.symm,inner_zero_right]

/-- Comparing two original weak rows with different first-channel momenta
cancels their common last-direction differential operator exactly. -/
theorem layeredPhysical_weakForm_affine_cross (A : Field) (hA : BoundedField A)
    (hdiag : ∀ x i j, i ≠ j → A x i j = 0) {k l : Phase}
    (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ)
    (u : formGraph k) (v : formGraph l)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel (m+q) (formGraphValue l v)) :
    let h := 2*Real.pi*(m:ℝ)+k 1
    let h' := 2*Real.pi*((m+q:ℤ):ℝ)+l 1
    weakForm A (formGraphEquiv l v) (formGraphEquiv l (transferFirstChannel k l q u)) -
      weakForm A (formGraphEquiv k (transferFirstChannel l k (-q) v)) (formGraphEquiv k u) =
      ((h'^2-h^2 : ℝ) : ℂ) * inner ℂ (formGraphValue l v)
        (fieldEntryCLM A hA 1 1 (characterL2Mul (firstChannelCharacter q) (formGraphValue k u))) := by
  dsimp only
  have huc := physicalFirstChannel_grad (transferFirstChannel_support (l := l) (q := q) hu)
  have hvc := physicalFirstChannel_grad (show physicalFirstChannel m
      (formGraphValue k (transferFirstChannel l k (-q) v)) from by
    simpa only [add_neg_cancel_right] using
      (transferFirstChannel_support (l := k) (q := -q) hv))
  have hoff (i : Fin 3) (hi : i ≠ 1) :
      inner ℂ (formGraphGrad l i v) (fieldEntryCLM A hA i i
        (formGraphGrad l i (transferFirstChannel k l q u))) =
      inner ℂ (formGraphGrad k i (transferFirstChannel l k (-q) v))
        (fieldEntryCLM A hA i i (formGraphGrad k i u)) := by
    rw [transferFirstChannel_grad_offFirst q u hi (hli i hi),
      transferFirstChannel_grad_offFirst (-q) v hi (hli i hi).symm,
      fieldEntry_character_commute,characterL2Mul_inner_move,firstChannelCharacter_neg]
  rw [weakForm_diagonal A hA hdiag,weakForm_diagonal A hA hdiag,Fin.sum_univ_three,Fin.sum_univ_three,
    hoff 0 (by decide),hoff 2 (by decide)]
  rw [huc,hvc,physicalFirstChannel_grad hu,physicalFirstChannel_grad hv,
    transferFirstChannel_value,transferFirstChannel_value,firstChannelCharacter_neg]
  simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  rw [← characterL2Mul_inner_move,← fieldEntry_character_commute]
  push_cast
  ring

end PeriodicAcoustic.Class38
