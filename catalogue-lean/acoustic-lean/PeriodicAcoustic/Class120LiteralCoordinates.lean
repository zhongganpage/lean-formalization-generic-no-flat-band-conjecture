import PeriodicAcoustic.Class120CoordinateApproximation
import PeriodicAcoustic.VariableMeanFourierNullity

/-! Independent real Fourier coordinates, including the constant entries,
for a finite support with chosen conjugate-pair representatives. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class120

attribute [local instance] circleHaarMeasureSpace

/-- The six independent entries in a real symmetric three by three matrix. -/
abbrev SymmetricEntry := {p : Fin 3 × Fin 3 // p.1 ≤ p.2}

/-- A frequency representative, a symmetric entry, and a flag for the
sine coordinate. A false flag denotes the cosine coordinate. -/
abbrev HarmonicCoordinate (S : Finset Index) := (↑S : Type) × SymmetricEntry × Bool

/-- Constant entries and nonconstant cosine and sine entries are
independent types of real coefficient coordinates. -/
abbrev RealFourierCoordinate (S : Finset Index) := SymmetricEntry ⊕ HarmonicCoordinate S

/-- Read a symmetric matrix entry using its independent coordinate. -/
def symmetricEntry (i j : Fin 3) : SymmetricEntry :=
  ⟨(min i j,max i j), (min_le_left i j).trans (le_max_left i j)⟩

theorem symmetricEntry_comm (i j : Fin 3) : symmetricEntry i j = symmetricEntry j i := by
  apply Subtype.ext
  simp [symmetricEntry,min_comm,max_comm]

@[simp] theorem symmetricEntry_position (p : SymmetricEntry) : symmetricEntry p.1.1 p.1.2 = p := by
  apply Subtype.ext
  simp [symmetricEntry,min_eq_left p.property,max_eq_right p.property]

/-- The physical constant matrix corresponding to the six mean entries. -/
def symmetricMatrix {R : Type*} (v : SymmetricEntry → R) (i j : Fin 3) : R :=
  v (symmetricEntry i j)

theorem symmetricMatrix_symm {R : Type*} (v : SymmetricEntry → R) (i j : Fin 3) :
    symmetricMatrix v i j = symmetricMatrix v j i := by
  simp only [symmetricMatrix,symmetricEntry_comm i j]

/-- The elementary symmetric matrix direction for one constant entry. -/
def meanDirection (a : SymmetricEntry) (i j : Fin 3) : ℝ :=
  if a = symmetricEntry i j then 1 else 0

theorem meanDirection_symm (a : SymmetricEntry) (i j : Fin 3) : meanDirection a i j = meanDirection a j i := by
  simp only [meanDirection,symmetricEntry_comm i j]

theorem sum_meanDirection (v : SymmetricEntry → ℝ) (i j : Fin 3) :
    (∑ a, v a*meanDirection a i j) = symmetricMatrix v i j := by
  simp [meanDirection,symmetricMatrix,mul_ite]

private def unitAmplitude (s : Bool) : GaussianRat :=
  if s then ⟨0,-(1/2)⟩ else ⟨1/2,0⟩

private def directionAmplitude {S : Finset Index} (c : HarmonicCoordinate S)
    (g : Index) (i j : Fin 3) : GaussianRat :=
  if (c.1 : Index) = g ∧ c.2.1 = symmetricEntry i j then unitAmplitude c.2.2 else 0

/-- The nonconstant coordinate directions over a specified real mean matrix.
For each frequency the unit cosine uses amplitude (1/2), and the unit
sine uses amplitude (-i/2). -/
def fixedMeanFamily (S : Finset Index) (hzero : 0 ∉ S) (mean : SymmetricEntry → ℝ) :
    FourierArrayFamily (HarmonicCoordinate S) where
  support := S
  excludesZero := hzero
  background := symmetricMatrix mean
  backgroundSymmetric := symmetricMatrix_symm mean
  amplitude c g i j := GaussianRat.toComplex (directionAmplitude c g i j)
  amplitudeSymmetric c g _ i j := by simp only [directionAmplitude,symmetricEntry_comm i j]

/-- The physical tensor with independent mean, cosine, and sine
coordinates. It keeps the original real constant matrix as background. -/
def tensor (S : Finset Index) (hzero : 0 ∉ S) (v : RealFourierCoordinate S → ℝ) : TrigTensor :=
  (fixedMeanFamily S hzero (fun j => v (.inl j))).tensor (fun k => v (.inr k))

theorem tensor_background (S : Finset Index) (hzero : 0 ∉ S) (v : RealFourierCoordinate S → ℝ)
    (i j : Fin 3) :
    (tensor S hzero v).background i j = v (.inl (symmetricEntry i j)) := rfl

private theorem sum_directionAmplitude (S : Finset Index) (v : HarmonicCoordinate S → ℝ)
    (g : ↑S) (a : SymmetricEntry) (i j : Fin 3) (ha : a = symmetricEntry i j) :
    (∑ l : HarmonicCoordinate S, (v l : ℂ)*GaussianRat.toComplex (directionAmplitude l g i j)) =
      Complex.mk (v (g,a,false)/2) (-(v (g,a,true)/2)) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g)]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · rw [Fintype.sum_bool]
      apply Complex.ext <;>
        simp [directionAmplitude,unitAmplitude,ha,GaussianRat.toComplex_eq,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
    · intro k _ hk
      simp [directionAmplitude,← ha,hk]
  · intro f _ hf
    have hf' : (f : Index) ≠ g := fun he => hf (Subtype.ext he)
    simp [directionAmplitude,hf']

theorem tensor_amplitude (S : Finset Index) (hzero : 0 ∉ S) (v : RealFourierCoordinate S → ℝ)
    (g : ↑S) (i j : Fin 3) :
    (tensor S hzero v).amplitude g i j =
      Complex.mk (v (.inr (g,symmetricEntry i j,false))/2)
        (-(v (.inr (g,symmetricEntry i j,true))/2)) :=
  sum_directionAmplitude S (fun l => v (.inr l)) g (symmetricEntry i j) i j rfl

/-- Rational input coordinates give exact finite rational references,
including when the mean entries vary. -/
def tensorAt (S : Finset Index) (q : RealFourierCoordinate S → ℚ) : RationalTrigTensor where
  frequencies := S
  background := symmetricMatrix (fun j => q (.inl j))
  background_symm := symmetricMatrix_symm _
  amplitude g i j := if hg : g ∈ S then
    ⟨q (.inr (⟨g,hg⟩,symmetricEntry i j,false))/2,
      -(q (.inr (⟨g,hg⟩,symmetricEntry i j,true))/2)⟩
    else 0
  amplitude_symm g _ i j := by simp only [symmetricEntry_comm i j]

theorem tensorAt_field (S : Finset Index) (hzero : 0 ∉ S) (q : RealFourierCoordinate S → ℚ) :
    (tensorAt S q).toTrig.field = (tensor S hzero (fun c => (q c : ℝ))).field := by
  funext x i j
  simp only [TrigTensor.field,RationalTrigTensor.toTrig,tensorAt,tensor_background]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  have he := tensor_amplitude S hzero (fun c => (q c : ℝ)) ⟨g,hg⟩ i j
  dsimp only [tensor,FourierArrayFamily.tensor,fixedMeanFamily] at he
  simp only [tensor,FourierArrayFamily.tensor,fixedMeanFamily]
  rw [he,dite_eq_left hg,GaussianRat.toComplex_eq]
  simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]

/-- The real physical formula in the independent cosine–sine basis. -/
theorem tensor_field (S : Finset Index) (hzero : 0 ∉ S) (v : RealFourierCoordinate S → ℝ)
    (x : Cell) (i j : Fin 3) :
    (tensor S hzero v).field x i j =
      v (.inl (symmetricEntry i j)) +
        ∑ g : ↑S, (v (.inr (g,symmetricEntry i j,false))*(mFourier g.1 x).re +
          v (.inr (g,symmetricEntry i j,true))*(mFourier g.1 x).im) := by
  simp only [TrigTensor.field,tensor_background]
  change _+(∑ g ∈ S, 2*((tensor S hzero v).amplitude g i j*mFourier g x).re) = _
  rw [← Finset.sum_attach,← Finset.univ_eq_attach]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [tensor_amplitude]
  simp only [Complex.mul_re]
  ring

private theorem tensor_coefficient_stored (S : Finset Index) (hzero : 0 ∉ S)
    (hreps : ∀ g ∈ S, -g ∉ S) (v : RealFourierCoordinate S → ℝ) (g : ↑S) (i j : Fin 3) :
    (tensor S hzero v).coefficient g i j = (tensor S hzero v).amplitude g i j := by
  let A := tensor S hzero v
  have hS : A.frequencies = S := rfl
  have h0 : (g : Index) ≠ 0 := fun he => hzero (he ▸ g.property)
  have hneg (f : Index) (hf : f ∈ S) : -f ≠ g := fun he =>
    hreps _ g.property (neg_eq_iff_eq_neg.mp he ▸ hf)
  change A.coefficient (g : Index) i j = A.amplitude (g : Index) i j
  rw [TrigTensor.coefficient,hS,ite_eq_right h0,zero_add,
    Finset.sum_eq_single_of_mem (g : Index) g.property]
  · simp [hneg _ g.property]
  · intro f hf hfg
    simp [hfg,hneg f hf]

private theorem tensor_coefficient_zero (S : Finset Index) (hzero : 0 ∉ S)
    (v : RealFourierCoordinate S → ℝ) (i j : Fin 3) :
    (tensor S hzero v).coefficient 0 i j = (v (.inl (symmetricEntry i j)) : ℂ) := by
  rw [TrigTensor.coefficient_zero_eq_meanMatrix]
  change (((fixedMeanFamily S hzero (fun i => v (.inl i))).tensor (fun k => v (.inr k))).meanMatrix i j : ℂ) = _
  rw [FourierArrayFamily.tensor_meanMatrix]
  rfl

/-- Distinct real coordinate arrays give distinct physical tensors if the
support contains at most one representative of each opposite pair. -/
theorem tensor_field_injective (S : Finset Index) (hzero : 0 ∉ S)
    (hreps : ∀ g ∈ S, -g ∉ S) :
    Function.Injective (fun v : RealFourierCoordinate S → ℝ => (tensor S hzero v).field) := by
  intro v w h
  change (tensor S hzero v).field = (tensor S hzero w).field at h
  have hc (g : Index) (i j : Fin 3) :
      (tensor S hzero v).coefficient g i j = (tensor S hzero w).coefficient g i j := by
    rw [← TrigTensor.coefficient_eq_integral,← TrigTensor.coefficient_eq_integral,h]
  funext c
  rcases c with a | ⟨g,a,t⟩
  · have he := hc 0 a.1.1 a.1.2
    simp only [tensor_coefficient_zero,symmetricEntry_position] at he
    exact Complex.ofReal_injective he
  · have he := hc g a.1.1 a.1.2
    simp only [tensor_coefficient_stored S hzero hreps, tensor_amplitude, symmetricEntry_position] at he
    cases t
    · have hh := congrArg Complex.re he
      dsimp only at hh
      linarith only [hh]
    · have hh := congrArg Complex.im he
      dsimp only at hh
      linarith only [hh]

private theorem cosTerm_abs (g : Index) (x : Cell) : |(mFourier g x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (((mFourier g).norm_coe_le_norm x).trans_eq mFourier_norm)

private theorem sinTerm_abs (g : Index) (x : Cell) : |(mFourier g x).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (((mFourier g).norm_coe_le_norm x).trans_eq mFourier_norm)

/-- In literal independent coordinates, the ℓ¹ coordinate error bounds
every physical entry, uniformly in the torus point. -/
theorem tensor_entry_error (S : Finset Index) (hzero : 0 ∉ S)
    (v w : RealFourierCoordinate S → ℝ) (x : Cell) (i j : Fin 3) :
    |(tensor S hzero v).field x i j-(tensor S hzero w).field x i j| ≤
      ∑ c, |v c-w c| := by
  let a := symmetricEntry i j
  let Δ := fun c => v c-w c
  let C (g : ↑S) := Δ (.inr (g,a,false))*(mFourier g.1 x).re
  let D (g : ↑S) := Δ (.inr (g,a,true))*(mFourier g.1 x).im
  have he : (tensor S hzero v).field x i j-(tensor S hzero w).field x i j =
      Δ (.inl a)+(∑ g : ↑S, (C g+D g)) := by
    rw [tensor_field,tensor_field,add_sub_add_comm,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    dsimp [C,D,Δ,a]
    ring
  rw [he,Fintype.sum_sum_type]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact Finset.single_le_sum (fun c _ => abs_nonneg (Δ (.inl c))) (Finset.mem_univ a)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro g _
    rw [Fintype.sum_prod_type]
    have hlocal : |C g+D g| ≤ ∑ k : Bool, |Δ (.inr (g,a,k))| := by
      apply (abs_add_le _ _).trans
      rw [Fintype.sum_bool,add_comm |Δ (.inr (g,a,true))|]
      simp only [C,D,abs_mul]
      apply add_le_add
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (cosTerm_abs g x) (abs_nonneg (Δ (.inr (g,a,false))))
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (sinTerm_abs g x) (abs_nonneg (Δ (.inr (g,a,true))))
    have hsum : (∑ k : Bool, |Δ (.inr (g,a,k))|) ≤ ∑ b : SymmetricEntry, ∑ k : Bool, |Δ (.inr (g,b,k))| :=
      Finset.single_le_sum (f := fun b : SymmetricEntry => ∑ k : Bool, |Δ (.inr (g,b,k))|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    exact hlocal.trans hsum

/-- The rational box guard for the full independent coordinates,
including every constant entry. -/
def boxError (S : Finset Index) (l u q : RealFourierCoordinate S → ℚ) : ℚ :=
  ∑ c, max |l c-q c| |u c-q c|

theorem boxError_nonneg (S : Finset Index) (l u q : RealFourierCoordinate S → ℚ) :
    0 ≤ boxError S l u q :=
  Finset.sum_nonneg fun _ _ => (abs_nonneg _).trans (le_max_left _ _)

theorem tensorAt_box_error (S : Finset Index) (hzero : 0 ∉ S)
    (l u q : RealFourierCoordinate S → ℚ) {v : RealFourierCoordinate S → ℝ}
    (hv : ∀ c, (l c : ℝ) ≤ v c ∧ v c ≤ (u c : ℝ)) :
    EntrywiseUniformError (tensor S hzero v).field (tensorAt S q).toTrig.field (boxError S l u q : ℝ) := by
  intro i j
  apply Filter.Eventually.of_forall
  intro x
  rw [tensorAt_field S hzero q]
  apply (tensor_entry_error S hzero v (fun c => (q c : ℝ)) x i j).trans
  simp only [boxError,Rat.cast_sum,Rat.cast_abs,Rat.cast_sub,Rat.cast_max]
  apply Finset.sum_le_sum
  intro c _
  exact abs_le.mpr ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans
      (sub_le_sub_right (hv c).1 _), (sub_le_sub_right (hv c).2 _).trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Every literal coefficient vector has rational midpoint boxes
of arbitrarily small physical error inside any open neighborhood. -/
theorem exists_small_box (S : Finset Index) {D : Set (RealFourierCoordinate S → ℝ)}
    (hD : IsOpen D) {v : RealFourierCoordinate S → ℝ} (hv : v ∈ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l u q : RealFourierCoordinate S → ℚ,
      (∀ c, (l c : ℝ) < v c ∧ v c < (u c : ℝ)) ∧
      (∀ c, l c ≤ q c ∧ q c ≤ u c) ∧
      Icc (fun c => (l c : ℝ)) (fun c => (u c : ℝ)) ⊆ D ∧ (boxError S l u q : ℝ) < δ := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hD v hv
  let M : ℝ := Fintype.card (RealFourierCoordinate S)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let t := min (r/2) (δ/(4*(M+1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t < r := (min_le_left _ _).trans_lt (by linarith only [hr])
  have htb : t ≤ δ/(4*(M+1)) := min_le_right _ _
  have hδM : M*(2*t) < δ := by
    have he := (le_div_iff₀ (show 0 < 4*(M+1) by positivity)).mp htb
    linarith only [he, ht, hδ]
  have hl (c : RealFourierCoordinate S) : ∃ l : ℚ, v c-t < (l : ℝ) ∧ (l : ℝ) < v c :=
    exists_rat_btwn (sub_lt_self _ ht)
  have hu (c : RealFourierCoordinate S) : ∃ u : ℚ, v c < (u : ℝ) ∧ (u : ℝ) < v c+t :=
    exists_rat_btwn (lt_add_of_pos_right _ ht)
  choose l hl₁ hl₂ using hl
  choose u hu₁ hu₂ using hu
  let q : RealFourierCoordinate S → ℚ := fun c => (l c+u c)/2
  have hq (c : RealFourierCoordinate S) : l c ≤ q c ∧ q c ≤ u c := by
    have hlu : l c < u c := Rat.cast_lt.mp ((hl₂ c).trans (hu₁ c))
    dsimp [q]
    constructor <;> linarith only [hlu]
  refine ⟨l,u,q,fun c => ⟨hl₂ c,hu₁ c⟩,hq,?_,?_⟩
  · intro w hw
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    apply lt_of_le_of_lt ?_ htr
    apply (pi_norm_le_iff_of_nonneg ht.le).mpr
    intro c
    change ‖w c-v c‖ ≤ t
    rw [Real.norm_eq_abs]
    have hwl : (l c : ℝ) ≤ w c := hw.1 c
    have hwu : w c ≤ (u c : ℝ) := hw.2 c
    exact abs_le.mpr ⟨by linarith only [hl₁ c,hwl],by linarith only [hu₂ c,hwu]⟩
  · apply lt_of_le_of_lt ?_ hδM
    simp only [boxError,Rat.cast_sum,Rat.cast_max,Rat.cast_abs,Rat.cast_sub]
    rw [show M*(2*t) = ∑ _ : RealFourierCoordinate S, 2*t by
      simp only [M,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]]
    apply Finset.sum_le_sum
    intro c _
    have hq₁ : (l c : ℝ) ≤ (q c : ℝ) := by exact_mod_cast (hq c).1
    have hq₂ : (q c : ℝ) ≤ (u c : ℝ) := by exact_mod_cast (hq c).2
    rw [abs_of_nonpos (sub_nonpos.mpr hq₁),abs_of_nonneg (sub_nonneg.mpr hq₂)]
    exact max_le (by linarith only [hl₁ c,hu₂ c,hq₂]) (by linarith only [hl₁ c,hu₂ c,hq₁])

/-- The literal chart, expressed as an oscillatory family over the
independent real mean coordinates. -/
def variableMeanFamily (S : Finset Index) (hzero : 0 ∉ S) :
    VariableMeanFourierFamily SymmetricEntry (HarmonicCoordinate S) where
  oscillatory := fixedMeanFamily S hzero 0
  meanDirections := meanDirection
  meanDirectionsSymmetric := meanDirection_symm

theorem variableMeanFamily_tensor_field (S : Finset Index) (hzero : 0 ∉ S)
    (v : RealFourierCoordinate S → ℝ) :
    ((variableMeanFamily S hzero).tensor (fun c => v (.inl c),fun c => v (.inr c))).field =
      (tensor S hzero v).field := by
  have hm (i j : Fin 3) : (variableMeanFamily S hzero).mean (fun c => v (.inl c)) i j =
      symmetricMatrix (fun c => v (.inl c)) i j := by
    change 0+(∑ c, v (.inl c)*meanDirection c i j) = _
    rw [zero_add,sum_meanDirection]
  funext x i j
  simp only [VariableMeanFourierFamily.tensor,VariableMeanFourierFamily.fixedMean,
    tensor,FourierArrayFamily.tensor,TrigTensor.field,variableMeanFamily,fixedMeanFamily]
  exact congrArg (fun c => c+_) (hm i j)

/-- The admissible locus in the joint literal coordinate space. -/
def admissible (S : Finset Index) (hzero : 0 ∉ S) : Set (RealFourierCoordinate S → ℝ) :=
  {v | positiveField (tensor S hzero v).field}

theorem admissible_isOpen (S : Finset Index) (hzero : 0 ∉ S) : IsOpen (admissible S hzero) := by
  let split := fun v : RealFourierCoordinate S → ℝ => (fun c => v (.inl c),fun c => v (.inr c))
  have hs : Continuous split :=
    (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  have he : admissible S hzero = split ⁻¹' (variableMeanFamily S hzero).admissible := by
    ext v
    exact Iff.of_eq (congrArg positiveField (variableMeanFamily_tensor_field S hzero v).symm)
  rw [he]
  exact (variableMeanFamily S hzero).admissible_open.preimage hs

/-- The variable-mean Fubini nullity applies to the literal independent
constant, sine and cosine coordinates. -/
theorem volume_bad_eq_zero (S : Finset Index) (hzero : 0 ∉ S) :
    volume {v ∈ admissible S hzero | ¬ NoFlatOn (tensor S hzero v).field univ} = 0 := by
  simpa only [VariableMeanFourierFamily.bad,VariableMeanFourierFamily.admissible,
    mem_ofPred_eq,variableMeanFamily_tensor_field,admissible] using
    (variableMeanFamily S hzero).volume_bad_on_sum_coordinates

/-- The same null set after any finite enumeration of the coordinate labels. -/
theorem volume_bad_on_enumerated_coordinates (S : Finset Index) (hzero : 0 ∉ S)
    {n : ℕ} (e : Fin n ≃ RealFourierCoordinate S) :
    volume {v : Fin n → ℝ | (fun j => v (e.symm j)) ∈ admissible S hzero ∧
      ¬ NoFlatOn (tensor S hzero (fun j => v (e.symm j))).field univ} = 0 := by
  let F := variableMeanFamily S hzero
  let w := fun (v : Fin n → ℝ) j => v (e.symm j)
  have he : {v : Fin n → ℝ | w v ∈ admissible S hzero ∧ ¬ NoFlatOn (tensor S hzero (w v)).field univ} =
      {v : Fin n → ℝ | (fun l => v (e.symm (.inl l)),fun l => v (e.symm (.inr l))) ∈ F.bad} := by
    ext v
    change (positiveField (tensor S hzero (w v)).field ∧ ¬ NoFlatOn (tensor S hzero (w v)).field univ) ↔
      (positiveField (F.tensor (fun l => w v (.inl l),fun l => w v (.inr l))).field ∧
        ¬ NoFlatOn (F.tensor (fun l => w v (.inl l),fun l => w v (.inr l))).field univ)
    rw [variableMeanFamily_tensor_field S hzero (w v)]
  change volume {v : Fin n → ℝ | w v ∈ admissible S hzero ∧ ¬ NoFlatOn (tensor S hzero (w v)).field univ} = 0
  rw [he]
  exact F.volume_bad_on_enumerated_coordinates e

end PeriodicAcoustic.Class120
