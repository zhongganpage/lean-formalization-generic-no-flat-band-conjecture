import PeriodicAcoustic.LiteralPassiveSchurWindow
import PeriodicAcoustic.DirectionNoFlat

/-! A moving finite-Fourier Class 211 tensor with prescribed energy windows.
The stream has three literal frequencies and the passive block is a moving
rank-one perturbation of a large constant diagonal. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
namespace PeriodicAcoustic.Class211Moving

attribute [local instance] circleHaarMeasureSpace

def y₁Frequency : Index := ![0,1,0]
def y₂Frequency : Index := ![0,0,1]
def movingFrequency : Index := ![1,1,1]

/-- Exactly the three positive representatives of the nonconstant support. -/
def frequencies : Finset Index := {y₁Frequency,y₂Frequency,movingFrequency}

private theorem y₁_ne_y₂ : y₁Frequency ≠ y₂Frequency := by decide
private theorem y₁_ne_moving : y₁Frequency ≠ movingFrequency := by decide
private theorem y₂_ne_moving : y₂Frequency ≠ movingFrequency := by decide

private theorem frequency_ne_zero (g : Index) (hg : g ∈ frequencies) : g ≠ 0 := by
  simp only [frequencies,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;> decide

private theorem negative_not_mem (g : Index) (hg : g ∈ frequencies) : -g ∉ frequencies := by
  simp only [frequencies,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;> decide

def cosine₁ (x : Cell) : ℝ := (mFourier y₁Frequency x).re
def cosine₂ (x : Cell) : ℝ := (mFourier y₂Frequency x).re
def cosineMoving (x : Cell) : ℝ := (mFourier movingFrequency x).re

def mixed₁ (x : Cell) : ℝ := cosine₂ x+cosineMoving x
def mixed₂ (x : Cell) : ℝ := -(cosine₁ x+cosineMoving x)

/-- Normalize the stream so its two passive derivatives have unit
cosine amplitudes. -/
def stream (x : Cell) : ℝ :=
  ((mFourier y₁Frequency x).im+(mFourier y₂Frequency x).im+(mFourier movingFrequency x).im)/(2*Real.pi)

private def amplitude (g : Index) : Matrix (Fin 3) (Fin 3) ℝ :=
  if g = y₁Frequency then !![0,0,-1/2; 0,0,0; -1/2,0,0]
  else if g = y₂Frequency then !![0,1/2,0; 1/2,0,0; 0,0,0]
  else if g = movingFrequency then !![0,1/2,-1/2; 1/2,-1/4,1/4; -1/2,1/4,-1/4]
  else 0

/-- The literal trigonometric tensor. The active coefficient is one and
the variable passive coefficient is a rank-one perturbation of `L I₂`. -/
def tensor (L : ℝ) : TrigTensor where
  frequencies := frequencies
  background := !![1,0,0; 0,L,0; 0,0,L]
  amplitude g i j := (amplitude g i j : ℂ)
  background_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  amplitude_symm g _ i j := by
    unfold amplitude
    split_ifs <;> fin_cases i <;> fin_cases j <;> rfl

private theorem coefficient_of_stored (L : ℝ) {g : Index} (hg : g ∈ frequencies) (i j : Fin 3) :
    (tensor L).coefficient g i j = (amplitude g i j : ℂ) := by
  have hneg (n : Index) (hn : n ∈ frequencies) : -n ≠ g := fun h => negative_not_mem n hn (h.symm ▸ hg)
  unfold TrigTensor.coefficient
  simp only [tensor,ite_eq_right (frequency_ne_zero g hg),zero_add]
  rw [Finset.sum_eq_single_of_mem g hg]
  · simp [hneg g hg]
  · intro n hn hne
    simp [hne,hneg n hn]

theorem coefficient_y₁ (L : ℝ) : (tensor L).coefficient y₁Frequency 2 0 = -(1 : ℂ)/2 := by
  rw [coefficient_of_stored L (by simp [frequencies])]
  norm_num [amplitude,Matrix.cons_val_two]

theorem coefficient_y₂ (L : ℝ) : (tensor L).coefficient y₂Frequency 1 0 = (1 : ℂ)/2 := by
  rw [coefficient_of_stored L (by simp [frequencies])]
  norm_num [amplitude,Ne.symm y₁_ne_y₂]

theorem coefficient_moving_passive (L : ℝ) : (tensor L).coefficient movingFrequency 1 2 = (1 : ℂ)/4 := by
  rw [coefficient_of_stored L (by simp [frequencies])]
  norm_num [amplitude,Ne.symm y₁_ne_moving,Ne.symm y₂_ne_moving,Matrix.cons_val_two]

/-- The exact active/passive block entries on the physical torus. -/
theorem field_eq (L : ℝ) (x : Cell) (i j : Fin 3) : (tensor L).field x i j =
    !![1,mixed₁ x,mixed₂ x;
      mixed₁ x,L-cosineMoving x/2,cosineMoving x/2;
      mixed₂ x,cosineMoving x/2,L-cosineMoving x/2] i j := by
  have hn₁ : y₁Frequency ∉ ({y₂Frequency,movingFrequency} : Finset Index) := by
    simp [y₁_ne_y₂,y₁_ne_moving]
  have hn₂ : y₂Frequency ∉ ({movingFrequency} : Finset Index) := by simp [y₂_ne_moving]
  simp only [TrigTensor.field,tensor,frequencies,Finset.sum_insert hn₁,Finset.sum_insert hn₂,Finset.sum_singleton]
  simp only [amplitude,ite_true,ite_eq_right (Ne.symm y₁_ne_y₂),ite_eq_right (Ne.symm y₁_ne_moving),
    ite_eq_right (Ne.symm y₂_ne_moving)]
  fin_cases i <;> fin_cases j <;>
    norm_num [mixed₁,mixed₂,cosine₁,cosine₂,cosineMoving,Complex.mul_re] <;> ring

private theorem mode_sine_hasDerivAt (g : Index) (i : Fin 3) (x : Cell) :
    HasDerivAt (fun s : ℝ => (mFourier g (x+coordinateShift i s)).im)
      (2*Real.pi*(g i : ℝ)*(mFourier g x).re) 0 := by
  have hg := wave_translation_deriv g i x 0
  rw [coordinateShift_zero,add_zero] at hg
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg
  simpa [Function.comp_def,Complex.mul_im,Complex.mul_re] using hi

/-- The mixed block is exactly the passive stream derivative with the
orientation `(∂₂ ψ,−∂₁ ψ)`. -/
theorem mixed_eq_streamDeriv (x : Cell) : realCoordinateDeriv 2 stream x = mixed₁ x ∧
    -realCoordinateDeriv 1 stream x = mixed₂ x := by
  have hπ : 2*Real.pi ≠ 0 := by positivity
  constructor
  · have h := (((mode_sine_hasDerivAt y₁Frequency 2 x).add (mode_sine_hasDerivAt y₂Frequency 2 x)).add
      (mode_sine_hasDerivAt movingFrequency 2 x)).div_const (2*Real.pi)
    rw [realCoordinateDeriv,show deriv (fun s => stream (x+coordinateShift 2 s)) 0 = _ from h.deriv]
    simp [show y₁Frequency 2 = 0 from rfl,show y₂Frequency 2 = 1 from rfl,
      show movingFrequency 2 = 1 from rfl,mixed₁,cosine₂,cosineMoving]
    field_simp
  · have h := (((mode_sine_hasDerivAt y₁Frequency 1 x).add (mode_sine_hasDerivAt y₂Frequency 1 x)).add
      (mode_sine_hasDerivAt movingFrequency 1 x)).div_const (2*Real.pi)
    rw [realCoordinateDeriv,show deriv (fun s => stream (x+coordinateShift 1 s)) 0 = _ from h.deriv]
    simp [show y₁Frequency 1 = 1 from rfl,show y₂Frequency 1 = 0 from rfl,
      show movingFrequency 1 = 1 from rfl,mixed₂,cosine₁,cosineMoving]
    field_simp
    ring

private theorem passiveExcept_zero : passiveExcept (0 : Fin 3) = {1,2} := by decide

private theorem mixedDivergence_stored (L : ℝ) {g : Index} (hg : g ∈ frequencies) :
    (∑ i ∈ passiveExcept (0 : Fin 3), (g i : ℂ)*(tensor L).coefficient g i 0) = 0 := by
  rw [passiveExcept_zero,Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),Finset.sum_singleton,
    coefficient_of_stored L hg,coefficient_of_stored L hg]
  simp only [frequencies,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [amplitude,ite_true,ite_eq_right (Ne.symm y₁_ne_y₂),ite_eq_right (Ne.symm y₁_ne_moving),
      ite_eq_right (Ne.symm y₂_ne_moving)] <;>
    norm_num [y₁Frequency,y₂Frequency,movingFrequency,Matrix.cons_val_two]

/-- Exact cancellation in every Fourier row of the passive mixed divergence. -/
theorem tensor_solenoidal (L : ℝ) : (tensor L).PassiveSolenoidalData (passiveExcept 0) := by
  constructor
  · intro g hg i j hi hj
    have hi' : i = 0 := by simpa using hi
    have hj' : j = 0 := by simpa using hj
    subst i j
    have hgz : g ≠ 0 := fun h => hg (h ▸ (show PassiveMeanMode (passiveExcept (0 : Fin 3)) (0 : Index) from fun _ _ => rfl))
    have ham (h : Index) : amplitude h 0 0 = 0 := by
      unfold amplitude
      split_ifs <;> rfl
    simp [TrigTensor.coefficient,tensor,hgz,ham]
  · intro g j hj
    have hj' : j = 0 := by simpa using hj
    subst j
    by_cases hg : g ∈ frequencies
    · exact mixedDivergence_stored L hg
    · by_cases hng : -g ∈ frequencies
      · have h := congrArg (starRingEnd ℂ) (mixedDivergence_stored L hng)
        simp only [map_sum,map_mul,map_zero] at h
        simp only [Pi.neg_apply,Int.cast_neg,TrigTensor.coefficient_neg,map_neg,map_intCast,
          Complex.conj_conj,neg_mul,Finset.sum_neg_distrib,neg_eq_zero] at h
        exact h
      · by_cases hz : g = 0
        · simp [hz]
        · apply Finset.sum_eq_zero
          intro i _
          rw [TrigTensor.coefficient_eq_zero_of_outside _ _ _ _ hz hg hng,mul_zero]

/-- The actual nonzero material Fourier coefficients span all three real
coordinate directions. -/
theorem effective_span (L : ℝ) : realFrequencySpan (tensor L).effectiveFrequencies = ⊤ := by
  let V := realFrequencySpan (tensor L).effectiveFrequencies
  have hmem (g : Index) (hg : g ∈ (tensor L).effectiveFrequencies) : (fun i => (g i : ℝ)) ∈ V :=
    Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩
  have h₁ := hmem y₁Frequency ((tensor L).mem_effectiveFrequencies _ |>.mpr ⟨2,0,by rw [coefficient_y₁]; norm_num⟩)
  have h₂ := hmem y₂Frequency ((tensor L).mem_effectiveFrequencies _ |>.mpr ⟨1,0,by rw [coefficient_y₂]; norm_num⟩)
  have h₃ := hmem movingFrequency ((tensor L).mem_effectiveFrequencies _ |>.mpr ⟨1,2,by rw [coefficient_moving_passive]; norm_num⟩)
  let e (i : Fin 3) : Phase := Pi.single i 1
  have he₁ : (fun i => (y₁Frequency i : ℝ)) = e 1 := by
    funext i
    fin_cases i <;> norm_num [y₁Frequency,e,Pi.single_apply,Fin.ext_iff]
  have he₂ : (fun i => (y₂Frequency i : ℝ)) = e 2 := by
    funext i
    fin_cases i <;> norm_num [y₂Frequency,e,Pi.single_apply,Fin.ext_iff]
  have he₀ : (fun i => (movingFrequency i : ℝ))-e 1-e 2 = e 0 := by
    funext i
    fin_cases i <;> norm_num [movingFrequency,e,Pi.single_apply,Fin.ext_iff]
  rw [he₁] at h₁
  rw [he₂] at h₂
  have h₀ : e 0 ∈ V := by rw [← he₀]; exact V.sub_mem (V.sub_mem h₃ h₁) h₂
  apply top_unique
  intro w _
  change w ∈ V
  have hw : w = w 0 • e 0+w 1 • e 1+w 2 • e 2 := by
    funext i
    fin_cases i <;> simp [e]
  rw [hw]
  exact V.add_mem (V.add_mem (V.smul_mem _ h₀) (V.smul_mem _ h₁)) (V.smul_mem _ h₂)

private theorem norm_character (g : Index) (x : Cell) : ‖mFourier g x‖ = 1 := by
  simp [mFourier,fourier_apply,norm_prod,Circle.norm_coe]

private theorem abs_cosine (g : Index) (x : Cell) : |(mFourier g x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_character g x)

private theorem abs_mixed₁ (x : Cell) : |mixed₁ x| ≤ 2 := by
  unfold mixed₁ cosine₂ cosineMoving
  exact (abs_add_le _ _).trans (by linarith only [abs_cosine y₂Frequency x,abs_cosine movingFrequency x])

private theorem abs_mixed₂ (x : Cell) : |mixed₂ x| ≤ 2 := by
  rw [mixed₂,abs_neg]
  unfold cosine₁ cosineMoving
  exact (abs_add_le _ _).trans (by linarith only [abs_cosine y₁Frequency x,abs_cosine movingFrequency x])

def activeMixedValue (x : Cell) (y₁ y₂ : ℝ) : ℝ := mixed₁ x*y₁+mixed₂ x*y₂

private theorem activeMixedValue_sq_le (x : Cell) (y₁ y₂ : ℝ) :
    activeMixedValue x y₁ y₂ ^ 2 ≤ 8*(y₁^2+y₂^2) := by
  have hb₁ : mixed₁ x ^ 2 ≤ 2^2 := sq_le_sq.mpr (by simpa using abs_mixed₁ x)
  have hb₂ : mixed₂ x ^ 2 ≤ 2^2 := sq_le_sq.mpr (by simpa using abs_mixed₂ x)
  have hCS : activeMixedValue x y₁ y₂ ^ 2 ≤ (mixed₁ x^2+mixed₂ x^2)*(y₁^2+y₂^2) := by
    unfold activeMixedValue
    nlinarith only [sq_nonneg (mixed₁ x*y₂-mixed₂ x*y₁)]
  exact hCS.trans (mul_le_mul_of_nonneg_right (by linarith only [hb₁,hb₂]) (by positivity))

private theorem passiveDefect_le (x : Cell) (y₁ y₂ : ℝ) :
    cosineMoving x/2*(y₁-y₂)^2 ≤ y₁^2+y₂^2 := by
  have hc : cosineMoving x ≤ 1 := (le_abs_self _).trans (abs_cosine movingFrequency x)
  calc
    _ ≤ (1/2 : ℝ)*(y₁-y₂)^2 := mul_le_mul_of_nonneg_right (by linarith only [hc]) (sq_nonneg _)
    _ ≤ _ := by nlinarith only [sq_nonneg (y₁+y₂)]

/-- The pointwise quadratic form of the passive Schur complement. -/
def schurQuadratic (L : ℝ) (x : Cell) (y₁ y₂ : ℝ) : ℝ :=
  L*(y₁^2+y₂^2)-cosineMoving x/2*(y₁-y₂)^2-activeMixedValue x y₁ y₂ ^ 2

def passiveBlock (L : ℝ) (x : Cell) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![L-cosineMoving x/2,cosineMoving x/2; cosineMoving x/2,L-cosineMoving x/2]

def mixedBlock (x : Cell) : Matrix (Fin 2) (Fin 1) ℝ := !![mixed₁ x; mixed₂ x]

theorem schurQuadratic_eq (L : ℝ) (x : Cell) (y : Fin 2 → ℝ) :
    y ⬝ᵥ ((passiveSchurComplement (1 : Matrix (Fin 1) (Fin 1) ℝ) (mixedBlock x) (passiveBlock L x)) *ᵥ y) =
      schurQuadratic L x (y 0) (y 1) := by
  simp [passiveSchurComplement,mixedBlock,passiveBlock,dotProduct,Matrix.mulVec,Matrix.vecMul,
    Fin.sum_univ_two,schurQuadratic,activeMixedValue]
  ring

theorem schurQuadratic_lower (L : ℝ) (x : Cell) (y₁ y₂ : ℝ) :
    (L-9)*(y₁^2+y₂^2) ≤ schurQuadratic L x y₁ y₂ := by
  unfold schurQuadratic
  linarith only [activeMixedValue_sq_le x y₁ y₂,passiveDefect_le x y₁ y₂]

/-- The uniform pointwise passive Schur floor is sharp at the zero torus
point on the passive vector `(1,−1)`. -/
theorem schurQuadratic_floor_isGreatest (L : ℝ) :
    IsGreatest {c : ℝ | ∀ x y₁ y₂, c*(y₁^2+y₂^2) ≤ schurQuadratic L x y₁ y₂} (L-9) := by
  refine ⟨schurQuadratic_lower L,?_⟩
  intro c hc
  have h := hc 0 1 (-1)
  norm_num [schurQuadratic,activeMixedValue,mixed₁,mixed₂,cosine₁,cosine₂,cosineMoving,mFourier] at h
  linarith only [h]

private theorem tensor_realQuadratic (L : ℝ) (x : Cell) (z : Phase) :
    (∑ i, ∑ j, (tensor L).field x i j*(z i*z j)) =
      (z 0+activeMixedValue x (z 1) (z 2))^2+schurQuadratic L x (z 1) (z 2) := by
  simp [field_eq,Fin.sum_univ_three,schurQuadratic,activeMixedValue]
  ring

/-- The full tensor is uniformly elliptic for each `L>9`. -/
theorem tensor_elliptic (L : ℝ) (hL : 9 < L) : ∃ a > 0, RealElliptic (tensor L).field a := by
  let a := min (1/2 : ℝ) ((L-9)/17)
  have ha : 0 < a := lt_min (by norm_num) (div_pos (sub_pos.mpr hL) (by norm_num))
  have hhalf : a ≤ 1/2 := min_le_left _ _
  have hrest : a*17 ≤ L-9 := (le_div_iff₀ (by norm_num : (0:ℝ)<17)).mp (min_le_right _ _)
  refine ⟨a,ha,fun x z => ?_⟩
  have hs := schurQuadratic_lower L x (z 1) (z 2)
  let d := activeMixedValue x (z 1) (z 2)
  have hd := activeMixedValue_sq_le x (z 1) (z 2)
  have hsum : (∑ i, z i^2) ≤ 2*(z 0+d)^2+17*(z 1^2+z 2^2) := by
    rw [Fin.sum_univ_three]
    change d^2 ≤ 8*(z 1^2+z 2^2) at hd
    nlinarith only [hd,sq_nonneg (z 0+2*d)]
  rw [tensor_realQuadratic]
  calc
    _ ≤ a*(2*(z 0+d)^2+17*(z 1^2+z 2^2)) := mul_le_mul_of_nonneg_left hsum ha.le
    _ = (a*2)*(z 0+d)^2+(a*17)*(z 1^2+z 2^2) := by ring
    _ ≤ (z 0+d)^2+(L-9)*(z 1^2+z 2^2) := by
      have htwo : a*2 ≤ 1 := by linarith only [hhalf]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right htwo (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hrest (by positivity))
    _ ≤ _ := add_le_add le_rfl hs

/-- The strict lower bound on the large passive diagonal is necessary for
ellipticity in this example. -/
theorem tensor_elliptic_iff (L : ℝ) : (∃ a > 0, RealElliptic (tensor L).field a) ↔ 9 < L := by
  refine ⟨?_,tensor_elliptic L⟩
  rintro ⟨a,ha,hell⟩
  have h := hell 0 ![-4,1,-1]
  rw [tensor_realQuadratic] at h
  norm_num [Fin.sum_univ_three,activeMixedValue,schurQuadratic,mixed₁,mixed₂,cosine₁,cosine₂,
    cosineMoving,mFourier,Matrix.cons_val_two] at h
  linarith only [ha,h]

private theorem real_passive_floor (L : ℝ) (x : Cell) (z : Phase) :
    (L-9)*∑ j ∈ passiveExcept (0 : Fin 3), z j^2 ≤ ∑ i, ∑ j, (tensor L).field x i j*(z i*z j) := by
  rw [passiveExcept_zero,Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton,tensor_realQuadratic]
  exact (schurQuadratic_lower L x (z 1) (z 2)).trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem pairing_floor_from_real {A : Field} {b : ℝ} (x : Cell)
    (hfloor : ∀ z : Phase, b*∑ j ∈ passiveExcept (0 : Fin 3), z j^2 ≤
      ∑ i, ∑ j, A x i j*(z i*z j)) (z : Fin 3 → ℂ) :
    b*∑ j ∈ passiveExcept (0 : Fin 3), ‖z j‖^2 ≤ (pairing A x z z).re := by
  have hr := hfloor (fun i => (z i).re)
  have hi := hfloor (fun i => (z i).im)
  have hnorm (u : ℂ) : ‖u‖^2 = u.re^2+u.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have hinner (c : ℝ) (u v : ℂ) :
      ((c : ℂ)*inner ℂ u v).re = c*(u.re*v.re+u.im*v.im) := by
    simp [RCLike.inner_apply,Complex.mul_re,mul_comm]
  simpa only [pairing,Complex.re_sum,hinner,hnorm,Finset.sum_add_distrib,mul_add] using add_le_add hr hi

private theorem ordinary_present_iff (A : Field) (k : Phase) (E : ℝ) :
    PresentWithPotentialAndMass A 0 1 k E ↔ Present A k E := by
  simp [PresentWithPotentialAndMass,Present]

private theorem axial_phase_countable_of_floor (A : TrigTensor)
    (hsol : A.PassiveSolenoidalData (passiveExcept 0))
    (hpos : ∀ x, 0 < A.field x 0 0) {b : ℝ} (hb : 0 ≤ b)
    (hfloor : ∀ x (z : Fin 3 → ℂ),
      b*∑ j ∈ passiveExcept (0 : Fin 3), ‖z j‖^2 ≤ (pairing A.field x z z).re)
    (E : ℝ) (hE : E < b*(2*Real.pi)^2) :
    {t : ℝ | Present A.field (rankOnePhase 0 t) E}.Countable := by
  let W : CellL2 →L[ℂ] CellL2 := 0
  let M : CellL2 →L[ℂ] CellL2 := 1
  have hW (f : CellL2) : passiveMeanL2 (passiveExcept 0) (W f) = W (passiveMeanL2 (passiveExcept 0) f) := by
    simp [W]
  have hM (f : CellL2) : passiveMeanL2 (passiveExcept 0) (M f) = M (passiveMeanL2 (passiveExcept 0) f) := by
    simp [M]
  have hzero (f : CellL2) : (-E)*‖f‖^2 ≤ (inner ℂ f (W f)-(E : ℂ)*inner ℂ f (M f)).re := by
    simp [W,M,Complex.mul_re,← Complex.ofReal_pow]
  have hstrict : 0 < b*(2*Real.pi)^2+(-E) := by linarith only [hE]
  apply (TrigTensor.rankOne_active_phase_countable hsol hpos W M E hW hM).mono
  intro t ht
  exact (TrigTensor.presentWithPotentialAndMass_iff_passiveMean_of_floor hsol
    (rankOnePhase_passive_zero 0 t) W M E hW hM hb hfloor hzero hstrict).mp
    ((ordinary_present_iff _ _ _).mpr ht)

/-- At each energy below the uniform Schur cutoff, at most countably many
phases on the active axis contain that energy. -/
theorem axial_phase_countable_below (L : ℝ) (hL : 9 < L) (E : ℝ)
    (hE : E < (L-9)*(2*Real.pi)^2) :
    {t : ℝ | Present (tensor L).field (rankOnePhase 0 t) E}.Countable :=
  axial_phase_countable_of_floor (tensor L) (tensor_solenoidal L)
    (fun x => by norm_num [field_eq]) (sub_nonneg.mpr hL.le)
    (fun x => pairing_floor_from_real x (real_passive_floor L x)) E hE

/-- The moving tensor has a certified interval free of flat energies. -/
theorem noFlatOn_below (L : ℝ) (hL : 9 < L) :
    NoFlatOn (tensor L).field (Iio ((L-9)*(2*Real.pi)^2)) := by
  intro E hE
  have hd := (axial_phase_countable_below L hL E hE).dense_compl ℝ
  obtain ⟨t,ht⟩ := hd.nonempty
  exact ⟨rankOnePhase 0 t,ht⟩

/-- The family certifies arbitrarily large prescribed finite energy windows,
with all the same three nonconstant lattice frequencies. -/
theorem arbitrarily_large_window (R : ℝ) :
    ∃ L > 9, (∃ a > 0, RealElliptic (tensor L).field a) ∧
      realFrequencySpan (tensor L).effectiveFrequencies = ⊤ ∧ NoFlatOn (tensor L).field (Iic R) := by
  let L := 10+max R 0/(2*Real.pi)^2
  have hπ : 0 < (2*Real.pi)^2 := by positivity
  have hdiv : 0 ≤ max R 0/(2*Real.pi)^2 := div_nonneg (le_max_right _ _) hπ.le
  have hL : 9 < L := by dsimp [L]; linarith only [hdiv]
  have hcut : (L-9)*(2*Real.pi)^2 = (2*Real.pi)^2+max R 0 := by
    dsimp only [L]
    rw [show 10+max R 0/(2*Real.pi)^2-9 = 1+max R 0/(2*Real.pi)^2 by ring,
      add_mul,one_mul,div_mul_cancel₀ _ hπ.ne']
  refine ⟨L,hL,tensor_elliptic L hL,effective_span L,?_⟩
  intro E hE
  have hR := le_max_left R 0
  apply noFlatOn_below L hL E
  change E < _
  exact (show E ≤ R from hE).trans_lt (hR.trans_lt (by linarith only [hπ,hcut]))

/-- The passive Schur form for a scalar active entry and a general
symmetric passive perturbation of `L I₂`. -/
def scaledSchurQuadratic (L a b₁ b₂ d₁₁ d₁₂ d₂₂ u v : ℝ) : ℝ :=
  L*(u^2+v^2)+(d₁₁*u^2+2*d₁₂*u*v+d₂₂*v^2)-(b₁*u+b₂*v)^2/a

private theorem defect_quadratic_lower {δ d₁₁ d₁₂ d₂₂ : ℝ} (hδ : 0 ≤ δ)
    (h₁₁ : |d₁₁| ≤ δ) (h₁₂ : |d₁₂| ≤ δ) (h₂₂ : |d₂₂| ≤ δ) (u v : ℝ) :
    (-2*δ)*(u^2+v^2) ≤ d₁₁*u^2+2*d₁₂*u*v+d₂₂*v^2 := by
  have hdiag₁ := mul_le_mul_of_nonneg_right (abs_le.mp h₁₁).1 (sq_nonneg u)
  have hdiag₂ := mul_le_mul_of_nonneg_right (abs_le.mp h₂₂).1 (sq_nonneg v)
  have hcross : 2*d₁₂*u*v ≥ -δ*(u^2+v^2) := by
    have habs : |2*d₁₂*u*v| ≤ δ*(u^2+v^2) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ 2*δ*|u| * |v| := by gcongr
        _ = δ*(2*|u| * |v|) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hδ
          nlinarith only [sq_nonneg (|u| - |v|),sq_abs u,sq_abs v]
    simpa only [neg_mul] using (abs_le.mp habs).1
  linarith only [hdiag₁,hdiag₂,hcross]

private theorem mixed_square_div_upper {a a₀ β b₁ b₂ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hβ : 0 ≤ β)
    (hb₁ : |b₁| ≤ β) (hb₂ : |b₂| ≤ β) (u v : ℝ) :
    (b₁*u+b₂*v)^2/a ≤ (2*β^2/a₀)*(u^2+v^2) := by
  have hb₁sq : b₁^2 ≤ β^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hβ] using hb₁)
  have hb₂sq : b₂^2 ≤ β^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hβ] using hb₂)
  have hCS : (b₁*u+b₂*v)^2 ≤ (b₁^2+b₂^2)*(u^2+v^2) := by
    nlinarith only [sq_nonneg (b₁*v-b₂*u)]
  calc
    _ ≤ (b₁*u+b₂*v)^2/a₀ := div_le_div_of_nonneg_left (sq_nonneg _) ha₀ ha
    _ ≤ (2*β^2*(u^2+v^2))/a₀ := by
      apply div_le_div_of_nonneg_right _ ha₀.le
      exact hCS.trans (mul_le_mul_of_nonneg_right (by linarith only [hb₁sq,hb₂sq]) (by positivity))
    _ = _ := by ring

/-- A scalar active floor and entry bounds for the fixed mixed and passive
coefficients give a Schur floor growing with slope one as `L` increases.
The result is pointwise, so the same constants give the uniform bound on
every point of a torus coefficient field. -/
theorem scaledSchurQuadratic_lower {a a₀ β δ b₁ b₂ d₁₁ d₁₂ d₂₂ : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hb₁ : |b₁| ≤ β) (hb₂ : |b₂| ≤ β)
    (h₁₁ : |d₁₁| ≤ δ) (h₁₂ : |d₁₂| ≤ δ) (h₂₂ : |d₂₂| ≤ δ) (L u v : ℝ) :
    (L-2*δ-2*β^2/a₀)*(u^2+v^2) ≤ scaledSchurQuadratic L a b₁ b₂ d₁₁ d₁₂ d₂₂ u v := by
  unfold scaledSchurQuadratic
  linarith only [defect_quadratic_lower hδ h₁₁ h₁₂ h₂₂ u v,mixed_square_div_upper ha₀ ha hβ hb₁ hb₂ u v]

/-- The scalar formula is the quadratic form of the literal passive Schur
complement for the given matrix blocks. -/
theorem scaledSchurQuadratic_eq (L a b₁ b₂ d₁₁ d₁₂ d₂₂ : ℝ) (y : Fin 2 → ℝ) :
    y ⬝ᵥ ((passiveSchurComplement !![a] !![b₁; b₂] !![L+d₁₁,d₁₂; d₁₂,L+d₂₂]) *ᵥ y) =
      scaledSchurQuadratic L a b₁ b₂ d₁₁ d₁₂ d₂₂ (y 0) (y 1) := by
  simp [passiveSchurComplement,Ring.inverse_eq_inv,dotProduct,Matrix.mulVec,Matrix.vecMul,
    Fin.sum_univ_two,scaledSchurQuadratic,div_eq_mul_inv]
  ring

/-- The general scalar-active tensor with a fixed mixed block and fixed
passive perturbation, parameterized by the passive diagonal `L`. -/
def scaledField (L : ℝ) (a b₁ b₂ d₁₁ d₁₂ d₂₂ : Cell → ℝ) : Field := fun x =>
  !![a x,b₁ x,b₂ x; b₁ x,L+d₁₁ x,d₁₂ x; b₂ x,d₁₂ x,L+d₂₂ x]

private theorem scaledField_realQuadratic (L : ℝ) (a b₁ b₂ d₁₁ d₁₂ d₂₂ : Cell → ℝ)
    (x : Cell) (hax : a x ≠ 0) (z : Phase) :
    (∑ i, ∑ j, scaledField L a b₁ b₂ d₁₁ d₁₂ d₂₂ x i j*(z i*z j)) =
      a x*(z 0+(b₁ x*z 1+b₂ x*z 2)/a x)^2+
        scaledSchurQuadratic L (a x) (b₁ x) (b₂ x) (d₁₁ x) (d₁₂ x) (d₂₂ x) (z 1) (z 2) := by
  simp [scaledField,Fin.sum_univ_three,scaledSchurQuadratic]
  field_simp
  ring

/-- A positive varying active entry and bounded fixed lower blocks give
uniform ellipticity for every `L > 2δ+2β²/a₀`, using the same constants
as in the passive Schur estimate. -/
theorem scaledField_elliptic {L a₀ β δ : ℝ} {a b₁ b₂ d₁₁ d₁₂ d₂₂ : Cell → ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ x, a₀ ≤ a x) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hb₁ : ∀ x, |b₁ x| ≤ β) (hb₂ : ∀ x, |b₂ x| ≤ β)
    (h₁₁ : ∀ x, |d₁₁ x| ≤ δ) (h₁₂ : ∀ x, |d₁₂ x| ≤ δ) (h₂₂ : ∀ x, |d₂₂ x| ≤ δ)
    (hL : 2*δ+2*β^2/a₀ < L) : ∃ c > 0, RealElliptic (scaledField L a b₁ b₂ d₁₁ d₁₂ d₂₂) c := by
  let σ := L-2*δ-2*β^2/a₀
  let C := 1+2*(2*β^2/a₀^2)
  have hσ : 0 < σ := by dsimp [σ]; linarith only [hL]
  have hC : 0 < C := by dsimp [C]; positivity
  let c := min (a₀/2) (σ/C)
  have hc : 0 < c := lt_min (div_pos ha₀ (by norm_num)) (div_pos hσ hC)
  have hcA : c*2 ≤ a₀ := (le_div_iff₀ (by norm_num : 0 < (2:ℝ))).mp (min_le_left _ _)
  have hcC : c*C ≤ σ := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨c,hc,fun x z => ?_⟩
  let m := b₁ x*z 1+b₂ x*z 2
  let q := m/a x
  let s := z 1^2+z 2^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hax : 0 < a x := ha₀.trans_le (ha x)
  have hmix : m^2/a x ≤ (2*β^2/a₀)*s := mixed_square_div_upper ha₀ (ha x) hβ (hb₁ x) (hb₂ x) _ _
  have hq : q^2 ≤ (2*β^2/a₀^2)*s := by
    calc
      q^2 = (m^2/a x)/a x := by dsimp only [q]; ring
      _ ≤ ((2*β^2/a₀)*s)/a x := div_le_div_of_nonneg_right hmix hax.le
      _ ≤ ((2*β^2/a₀)*s)/a₀ := div_le_div_of_nonneg_left (by positivity) ha₀ (ha x)
      _ = _ := by ring
  have hnorm : (∑ i, z i^2) ≤ 2*(z 0+q)^2+C*s := by
    rw [Fin.sum_univ_three]
    dsimp only [C,s] at hq ⊢
    nlinarith only [hq,sq_nonneg (z 0+2*q)]
  have hschur : σ*s ≤ scaledSchurQuadratic L (a x) (b₁ x) (b₂ x) (d₁₁ x) (d₁₂ x) (d₂₂ x) (z 1) (z 2) :=
    scaledSchurQuadratic_lower ha₀ (ha x) hβ hδ (hb₁ x) (hb₂ x) (h₁₁ x) (h₁₂ x) (h₂₂ x) _ _ _
  rw [scaledField_realQuadratic _ _ _ _ _ _ _ _ hax.ne']
  calc
    _ ≤ c*(2*(z 0+q)^2+C*s) := mul_le_mul_of_nonneg_left hnorm hc.le
    _ = (c*2)*(z 0+q)^2+(c*C)*s := by ring
    _ ≤ a x*(z 0+q)^2+σ*s := add_le_add
      (mul_le_mul_of_nonneg_right (hcA.trans (ha x)) (sq_nonneg _)) (mul_le_mul_of_nonneg_right hcC hs)
    _ ≤ _ := add_le_add le_rfl hschur

/-- The general trigonometric scaling family inherits an explicit
ordinary-mass window under the solenoidal block condition. -/
theorem scaledField_noFlatOn (A : TrigTensor)
    {L a₀ β δ : ℝ} {a b₁ b₂ d₁₁ d₁₂ d₂₂ : Cell → ℝ}
    (hA : A.field = scaledField L a b₁ b₂ d₁₁ d₁₂ d₂₂)
    (hsol : A.PassiveSolenoidalData (passiveExcept 0))
    (ha₀ : 0 < a₀) (ha : ∀ x, a₀ ≤ a x) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hb₁ : ∀ x, |b₁ x| ≤ β) (hb₂ : ∀ x, |b₂ x| ≤ β)
    (h₁₁ : ∀ x, |d₁₁ x| ≤ δ) (h₁₂ : ∀ x, |d₁₂ x| ≤ δ) (h₂₂ : ∀ x, |d₂₂ x| ≤ δ)
    (hL : 2*δ+2*β^2/a₀ < L) :
    NoFlatOn A.field (Iio ((L-2*δ-2*β^2/a₀)*(2*Real.pi)^2)) := by
  let b := L-2*δ-2*β^2/a₀
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hL]
  have hp (x : Cell) : 0 < A.field x 0 0 := by
    rw [hA]
    exact ha₀.trans_le (ha x)
  have hfloor (x : Cell) (z : Phase) :
      b*∑ j ∈ passiveExcept (0 : Fin 3), z j^2 ≤ ∑ i, ∑ j, A.field x i j*(z i*z j) := by
    rw [hA,passiveExcept_zero,Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton,scaledField_realQuadratic _ _ _ _ _ _ _ _ (ha₀.trans_le (ha x)).ne']
    exact (scaledSchurQuadratic_lower ha₀ (ha x) hβ hδ (hb₁ x) (hb₂ x)
      (h₁₁ x) (h₁₂ x) (h₂₂ x) L (z 1) (z 2)).trans
      (le_add_of_nonneg_left (mul_nonneg (ha₀.trans_le (ha x)).le (sq_nonneg _)))
  intro E hE
  have hc := axial_phase_countable_of_floor A hsol hp hb
    (fun x => pairing_floor_from_real x (hfloor x)) E hE
  obtain ⟨t,ht⟩ := (hc.dense_compl ℝ).nonempty
  exact ⟨rankOnePhase 0 t,ht⟩

end PeriodicAcoustic.Class211Moving
