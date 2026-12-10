import PeriodicAcoustic.RadialAcousticGenericity
import PeriodicAcoustic.SmoothScalarConductivity

/-! The open ellipticity region in a finite space of real coefficient
arrays and norm continuity of the physical entry multipliers. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace
variable {ι : Type*} [Fintype ι]

def coefficientDirection (B : ι → Field) (v : ι → ℝ) : Field :=
  fun x i j => ∑ l, v l*B l x i j

def coefficientField (C : Field) (B : ι → Field) (v : ι → ℝ) : Field :=
  fun x i j => C x i j + coefficientDirection B v x i j

def admissibleCoefficientSet (C : Field) (B : ι → Field) : Set (ι → ℝ) :=
  {v | ∃ a>0, RealElliptic (coefficientField C B v) a}

theorem coefficientField_radial (C : Field) (B : ι → Field) (v : ι → ℝ) (t : ℝ) :
    coefficientField C B (t • v) = affineField C (coefficientDirection B v) t := by
  funext x i j
  simp only [coefficientField,coefficientDirection,affineField,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]

theorem coefficientDirection_bounded (B : ι → Field) (hB : ∀ l, BoundedField (B l)) (v : ι → ℝ) :
    BoundedField (coefficientDirection B v) := by
  constructor
  · intro i j
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      aestronglyMeasurable_const.mul ((hB l).measurable i j)
  · refine ⟨∑ l, |v l| * (hB l).bound.choose,fun i j => ?_⟩
    filter_upwards [ae_all_iff.mpr (fun l => (hB l).bound.choose_spec i j)] with x hx
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro l _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx l) (abs_nonneg _)

theorem coefficientField_bounded (C : Field) (B : ι → Field) (hC : BoundedField C)
    (hB : ∀ l, BoundedField (B l)) (v : ι → ℝ) : BoundedField (coefficientField C B v) := by
  have he : coefficientField C B v = affineField C (coefficientDirection B v) 1 := by
    simpa only [one_smul] using coefficientField_radial C B v 1
  rw [he]
  exact affineField_bounded C _ hC (coefficientDirection_bounded B hB v) _

/-- Exact operator identity, valid for merely essentially bounded fields. -/
theorem fieldEntryCLM_coefficientField (C : Field) (B : ι → Field) (hC : BoundedField C)
    (hB : ∀ l, BoundedField (B l)) (v : ι → ℝ) (i j : Fin 3) :
    fieldEntryCLM (coefficientField C B v) (coefficientField_bounded C B hC hB v) i j =
      fieldEntryCLM C hC i j + ∑ l, (v l:ℂ) • fieldEntryCLM (B l) (hB l) i j := by
  ext1 u
  let W (l : ι) := (v l:ℂ) • fieldEntryCLM (B l) (hB l) i j u
  let T := fieldEntryCLM C hC i j u
  simp only [add_apply,sum_apply,smul_apply]
  change _ = T + ∑ l,W l
  apply Lp.ext
  have hW : ∀ᵐ x : Cell, ∀ l, W l x = (v l:ℂ)*((B l x i j:ℂ)*u x) := by
    apply ae_all_iff.mpr; intro l
    filter_upwards [Lp.coeFn_smul (v l:ℂ) (fieldEntryCLM (B l) (hB l) i j u),
      fieldEntryCLM_ae (B l) (hB l) i j u] with x hv hx
    simp only [W,hv,Pi.smul_apply,smul_eq_mul,hx]
  filter_upwards [fieldEntryCLM_ae (coefficientField C B v) (coefficientField_bounded C B hC hB v) i j u,
    Lp.coeFn_add T (∑ l,W l),Lp.coeFn_fun_finsetSum Finset.univ W,fieldEntryCLM_ae C hC i j u,hW] with x ha hab hs hc hw
  simp only [ha,hab,Pi.add_apply,T,hc,hs,hw,coefficientField,coefficientDirection,Complex.ofReal_add,
    Complex.ofReal_sum,Complex.ofReal_mul,add_mul,Finset.sum_mul,mul_assoc]

theorem continuous_coefficientField_entry (C : Field) (B : ι → Field) (hC : BoundedField C)
    (hB : ∀ l, BoundedField (B l)) (i j : Fin 3) :
    Continuous (fun v => fieldEntryCLM (coefficientField C B v) (coefficientField_bounded C B hC hB v) i j) := by
  have he : (fun v => fieldEntryCLM (coefficientField C B v) (coefficientField_bounded C B hC hB v) i j) =
      fun v => fieldEntryCLM C hC i j + ∑ l,(v l:ℂ) • fieldEntryCLM (B l) (hB l) i j :=
    funext fun v => fieldEntryCLM_coefficientField C B hC hB v i j
  rw [he]; fun_prop

private theorem quadraticBound (M : Fin 3 → Fin 3 → ℝ) (c : ℝ) (hc : 0≤c)
    (hb : ∀ i j, |M i j| ≤ c) (w : Phase) :
    |∑ i,∑ j, M i j*(w i*w j)| ≤ 9*c*(∑ j,w j^2) := by
  let Q := ∑ j,w j^2
  have hq (i : Fin 3) : w i^2 ≤ Q := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
  have hpair (i j : Fin 3) : |w i*w j| ≤ Q := by
    rw [abs_mul]
    nlinarith only [hq i,hq j,sq_abs (w i),sq_abs (w j),sq_nonneg (|w i|-|w j|)]
  calc
    _ ≤ ∑ i,∑ j, |M i j*(w i*w j)| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 3,∑ _j : Fin 3, c*Q := by
      apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
      rw [abs_mul]; exact mul_le_mul (hb i j) (hpair i j) (abs_nonneg _) hc
    _ = _ := by simp [Q]; ring

/-- Pointwise bounds on the finitely many directions suffice for openness;
the centre field need not be continuous. -/
theorem admissibleCoefficientSet_isOpen_of_bounds (C : Field) (B : ι → Field) (K : ι → ℝ)
    (hK : ∀ l, 0 ≤ K l) (hB : ∀ l x i j, |B l x i j| ≤ K l) :
    IsOpen (admissibleCoefficientSet C B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨a,ha,hv⟩
  let δ := fun w : ι → ℝ => ∑ l, |w l - v l| * K l
  have hδ : Continuous δ := by dsimp [δ]; fun_prop
  have hsmall : ∀ᶠ w in 𝓝 v, 9*δ w < a/2 := by
    have hzero : 9*δ v < a/2 := by simpa [δ] using half_pos ha
    exact ((continuous_const.mul hδ).continuousAt.tendsto).eventually (gt_mem_nhds hzero)
  filter_upwards [hsmall] with w hw
  refine ⟨a/2,half_pos ha,fun x ξ => ?_⟩
  let M := fun i j => coefficientField C B w x i j - coefficientField C B v x i j
  have he (i j : Fin 3) : M i j = ∑ l,(w l-v l)*B l x i j := by
    simp only [M,coefficientField,coefficientDirection,sub_mul,Finset.sum_sub_distrib]; ring
  have hm (i j : Fin 3) : |M i j| ≤ δ w := by
    rw [he]; apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro l _; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB l x i j) (abs_nonneg _)
  have herr := (abs_le.mp (quadraticBound M _ (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (hK l)) hm ξ)).1
  simp only [M,sub_mul,Finset.sum_sub_distrib] at herr
  have hscaled := mul_le_mul_of_nonneg_right hw.le (show 0 ≤ ∑ j, ξ j^2 from Finset.sum_nonneg (fun j _ => sq_nonneg (ξ j)))
  dsimp only [δ] at hscaled
  linarith only [herr,hv x ξ,hscaled]

/-- Compactness supplies pointwise bounds for all finite Fourier
directions, or more generally any continuous entries. -/
theorem admissibleCoefficientSet_isOpen (C : Field) (B : ι → Field)
    (hb : ∀ l i j, Continuous (fun x => B l x i j)) : IsOpen (admissibleCoefficientSet C B) := by
  have hex (l : ι) (i j : Fin 3) := (isCompact_range (hb l i j).abs).bddAbove
  choose m hm using hex
  let N := fun l i j => max (m l i j) 0
  have hn (l : ι) (i j : Fin 3) : 0 ≤ N l i j := le_max_right _ _
  apply admissibleCoefficientSet_isOpen_of_bounds C B (fun l => ∑ i,∑ j,N l i j)
    (fun l => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hn l i j))
  intro l x i j
  exact (hm l i j ⟨x,rfl⟩).trans ((le_max_left _ _).trans
    ((Finset.single_le_sum (fun j _ => hn l i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hn l i j) (Finset.mem_univ i))))

theorem coefficientDirection_symmetric (B : ι → Field)
    (hs : ∀ l x i j, B l x i j=B l x j i) (v : ι → ℝ) (x : Cell) (i j : Fin 3) :
    coefficientDirection B v x i j=coefficientDirection B v x j i := by
  apply Finset.sum_congr rfl
  intro l _; rw [hs l x i j]

theorem coefficientField_symmetric (C : Field) (B : ι → Field)
    (hc : ∀ x i j, C x i j=C x j i) (hs : ∀ l x i j, B l x i j=B l x j i)
    (v : ι → ℝ) (x : Cell) (i j : Fin 3) : coefficientField C B v x i j=coefficientField C B v x j i := by
  unfold coefficientField
  rw [hc x i j,coefficientDirection_symmetric B hs v x i j]

/-- The two endpoint lower bounds yield one ellipticity constant for the
whole segment, including when the parameter space is redundant. -/
theorem coefficientField_segment_elliptic (C : Field) (B : ι → Field) (v : ι → ℝ)
    (a b : ℝ) (hC : RealElliptic C a) (hv : RealElliptic (coefficientField C B v) b)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    RealElliptic (affineField C (coefficientDirection B v) t) (min a b) := by
  intro x w
  let Q := ∑ i,w i^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : min a b * Q ≤ ∑ i,∑ j,C x i j*(w i*w j) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ).trans (hC x w)
  have hf : min a b * Q ≤ ∑ i,∑ j,coefficientField C B v x i j*(w i*w j) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ).trans (hv x w)
  have mix (i j : Fin 3) : affineField C (coefficientDirection B v) t x i j*(w i*w j) =
      (1-t)*(C x i j*(w i*w j)) + t*(coefficientField C B v x i j*(w i*w j)) := by
    simp only [affineField,coefficientField]; ring
  simp only [mix,Finset.sum_add_distrib,← Finset.mul_sum]
  change min a b * Q ≤ _
  have h := add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hf ht.1)
  linarith only [h]

theorem coefficientField_mean_of_zero (C : Field) (B : ι → Field)
    (hC : ∀ i j, Integrable (fun x => C x i j))
    (hB : ∀ l i j, Integrable (fun x => B l x i j))
    (hm : ∀ l i j, (∫ x, B l x i j) = 0) (v : ι → ℝ) (i j : Fin 3) :
    (∫ x, coefficientField C B v x i j) = ∫ x, C x i j := by
  have hI (l : ι) := (hB l i j).const_mul (v l)
  simp only [coefficientField,coefficientDirection,integral_add (hC i j) (integrable_finsetSum _ fun l _ => hI l),
    integral_finsetSum _ (fun l _ => hI l),integral_const_mul,hm,mul_zero,Finset.sum_const_zero,add_zero]

end PeriodicAcoustic
