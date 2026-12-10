import PeriodicAcoustic.Class49StripResolvent
import PeriodicAcoustic.Class49
import PeriodicAcoustic.ComplexFourierRows
import PeriodicAcoustic.CutoffGeometry

/-! Horizontal Fourier slices of the actual A# complex weak pencil.
Only the axial entry couples different modes, so the class-65 detuning
bounds apply to an explicit finite sum of shifted horizontal slices. -/

noncomputable section
open MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class49.VerticalRows

open AnalyticStrip
attribute [local instance] circleHaarMeasureSpace

def p (θ : ℝ) (n : ℤ) : ℂ := (n:ℂ)+1/2+Complex.I*(θ:ℂ)

def z (β θ : ℝ) (j : Fin 3) : ℂ := (2*(Real.pi:ℂ)) * ![p θ 0,(β:ℂ),0] j

def edge (θ : ℝ) (n : ℤ) (h : Index) : ℂ :=
  p θ n * tensor.coefficient (-h) 0 0 * p θ (n + h 0)

private theorem other_coeff (h : Index) (i j : Fin 3) (hij : i ≠ 0 ∨ j ≠ 0) :
    tensor.coefficient h i j = if h=0 ∧ i=j then 1 else 0 := by
  rcases hij with hi|hj
  · by_cases hh : h=0 <;> by_cases ht : i=j <;>
      simp_all [TrigTensor.coefficient,tensor]
  · by_cases hh : h=0 <;> by_cases ht : i=j <;>
      simp [TrigTensor.coefficient,tensor,hj,hh,ht]

private theorem entry_split (ζ : Fin 3 → ℂ) (n m : Index) :
    tensor.complexBlochEntry ζ n m =
    complexMomentum ζ n 0 * tensor.coefficient (n-m) 0 0 * complexMomentum ζ m 0 +
    (if n=m then complexMomentum ζ n 1^2 + complexMomentum ζ n 2^2 else 0) := by
  have cc := other_coeff (n-m)
  simp only [TrigTensor.complexBlochEntry, Fin.sum_univ_three]
  rw [cc 0 1 (by decide), cc 0 2 (by decide), cc 1 0 (by decide), cc 1 1 (by decide),
    cc 1 2 (by decide), cc 2 0 (by decide), cc 2 1 (by decide), cc 2 2 (by decide)]
  by_cases hn : n=m
  · subst m
    norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
    ring
  · simp [hn,sub_ne_zero.mpr hn]

private theorem shifted_entry (β θ : ℝ) (n h : Index) :
    tensor.complexBlochEntry (z β θ) n (h+n) =
      (4*(Real.pi:ℂ)^2)*(edge θ (n 0) h +
      (if h=0 then (((n 1:ℤ):ℂ)+(β:ℂ))^2 + ((n 2:ℤ):ℂ)^2 else 0)) := by
  rw [entry_split]
  have hh : n-(h+n) = -h := by abel
  have he : n = h+n ↔ h = 0 := by constructor <;> intro hx <;> simpa [eq_comm] using hx
  rw [hh]
  simp only [edge,complexMomentum,z,he,Pi.add_apply]
  by_cases hh : h=0 <;> simp [hh,p] <;> ring

private theorem reindex (n : Index) (F : Index → ℂ) :
    (∑ m ∈ tensor.outgoing n, F m) = ∑ h ∈ tensor.outgoing 0, F (h+n) := by
  classical
  have he : tensor.outgoing n = (tensor.outgoing 0).image (fun h => h+n) := by
    ext m
    rw [mem_outgoing_iff_sub,Finset.mem_image]
    constructor
    · intro hm; exact ⟨m-n,hm,sub_add_cancel _ _⟩
    · rintro ⟨h,hh,rfl⟩; simpa using hh
  rw [he,Finset.sum_image]
  intro a _ b _ hab
  exact add_right_cancel hab

def slice (f : CellL2) (n r offset : ℤ) : Horizontal := by
  let s (m : ℤ) := g n (m+offset) r
  have hs : Function.Injective s := by
    intro m m' he
    exact add_right_cancel (show m+offset=m'+offset from congrFun he 1)
  refine ⟨fun m => mFourierCoeff f (s m),memℓp_gen ?_⟩
  simpa [Function.comp_def] using (hasSum_sq_mFourierCoeff f).summable.comp_injective hs

private theorem slice_apply (f : CellL2) (n r t m : ℤ) :
    slice f n r t m = mFourierCoeff f (g n (m+t) r) := rfl

private theorem slice_shift (f : CellL2) (n r t : ℤ) : ‖slice f n r t‖ = ‖slice f n r 0‖ := by
  have hnorm (v : Horizontal) : ‖v‖^2 = ∑' m, ‖v m‖^2 := by
    simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) v)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hnorm,hnorm]
  simp only [slice_apply, add_zero]
  exact (Equiv.addRight t).tsum_eq (fun m : ℤ => ‖mFourierCoeff f (g n m r)‖^2)

def forcing (θ : ℝ) (f : CellL2) (n r : ℤ) : Horizontal :=
  -(∑ h ∈ tensor.outgoing 0, edge θ n h • slice f (n+h 0) (r+h 2) (h 1))

/-- Every actual weak kernel vector satisfies the normalized horizontal
row equation, with its explicit axial-convolution forcing. -/
theorem row_of_kernel (β θ e : ℝ) (u : formGraph 0)
    (hu : complexFormPencil tensor.field tensor.boundedField (energy e) (z β θ) u = 0) (n r : ℤ) :
    RowEquation β e r (slice (formGraphValue 0 u) n r 0) (forcing θ (formGraphValue 0 u) n r) := by
  classical
  let f := formGraphValue 0 u
  let c := mFourierCoeff f
  intro m
  let N := g n m r
  have hc := tensor.complexFourierRow_of_kernel (energy e) (z β θ) u hu N
  rw [reindex] at hc
  have sumid : (∑ h ∈ tensor.outgoing 0, tensor.complexBlochEntry (z β θ) N (h+N)*c (h+N)) =
      (4*(Real.pi:ℂ)^2) * ((∑ h ∈ tensor.outgoing 0, edge θ n h*c (h+N)) +
        (((m:ℂ)+(β:ℂ))^2+(r:ℂ)^2)*c N) := by
    have hz : (0 : Index) ∈ tensor.outgoing 0 := Finset.mem_insert_self _ _
    simp_rw [shifted_entry, mul_assoc (4*(Real.pi:ℂ)^2), add_mul, ite_mul, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [N,g,hz,add_mul]
  change (∑ h ∈ tensor.outgoing 0, tensor.complexBlochEntry (z β θ) N (h+N)*c (h+N)) =
    (energy e : ℂ)*c N at hc
  rw [sumid] at hc
  have hE : (energy e:ℂ) = (4*(Real.pi:ℂ)^2)*(e:ℂ) := by unfold energy; push_cast; ring
  rw [hE,mul_assoc (4*(Real.pi:ℂ)^2)] at hc
  have hc' := mul_left_cancel₀ (by norm_num [Real.pi_ne_zero] : 4*(Real.pi:ℂ)^2 ≠ 0) hc
  have he (h : Index) : h+N = g (n+h 0) (m+h 1) (r+h 2) := by
    funext j
    fin_cases j <;> simp [N,g,add_comm]
  change (horizontalSymbol β e r m : ℂ)*slice f n r 0 m = forcing θ f n r m
  simp only [forcing,lp.coeFn_neg,Pi.neg_apply,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,slice_apply,add_zero,horizontalSymbol]
  push_cast
  simp_rw [he] at hc'
  change _ = -(∑ h ∈ tensor.outgoing 0, edge θ n h*c (g (n+h 0) (m+h 1) (r+h 2)))
  linear_combination hc'

/-- The physical kernel row bound used to control the low crossing edges.
All neighboring axial and vertical labels and all material frequencies
are retained, even when several shifts share a neighboring slice. -/
theorem physical_strip_bound (β θ e K Dplus Dminus : ℝ) (det : Detuned β e K Dplus Dminus)
    (u : formGraph 0) (hu : complexFormPencil tensor.field tensor.boundedField (energy e) (z β θ) u = 0)
    (n r : ℤ) (hr : |(r:ℝ)| ≤ K) :
    layerGap K Dplus Dminus r * ‖slice (formGraphValue 0 u) n r 0‖ ≤
      ∑ h ∈ tensor.outgoing 0, ‖edge θ n h‖ * ‖slice (formGraphValue 0 u) (n+h 0) (r+h 2) 0‖ := by
  let f := formGraphValue 0 u
  have hh := det.row_bound r hr _ _ (row_of_kernel β θ e u hu n r)
  apply hh.trans
  change ‖-(∑ h ∈ tensor.outgoing 0, edge θ n h • slice f (n+h 0) (r+h 2) (h 1))‖ ≤ _
  rw [norm_neg]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun h _ => by rw [norm_smul,slice_shift f _ _ (h 1)]

private def h₂ := g 2 0 1

private theorem positive_coefficient : tensor.coefficient h₂ 0 0 = (49/100:ℂ) := by
  have ht := coefficient_stored (8:Fin 9)
  change tensor.coefficient h₂ 0 0 = weight 8 at ht
  rw [ht]
  apply Complex.ext
  · change (98:ℝ)/200 = ((49:ℂ)/100).re
    norm_num
  · change (0:ℝ)/200 = ((49:ℂ)/100).im
    norm_num

private theorem negative_coefficient : tensor.coefficient (-h₂) 0 0 = (49/100:ℂ) := by
  rw [TrigTensor.coefficient_neg,positive_coefficient]
  simp [Complex.conj_ofNat]

/-- Magnitude of the divided signed form on a crossing between opposite
axial signs. The height and momenta have the original 2π normalization. -/
def crossing (θ : ℝ) := (49/100 : ℝ)*(3/4+θ^2)/θ

theorem crossing_seven_tenths : crossing (7/10) = 868/1000 := by norm_num [crossing]
theorem crossing_three_fifths : crossing (3/5) = 9065/10000 := by norm_num [crossing]

/-- For the two oriented opposite-sign edges, the literal material
coefficient gives exactly i times the crossing magnitude in (ST−T* S)/(2iθ). -/
theorem signed_crossing (θ : ℝ) (hθ : θ ≠ 0) (n : ℤ) (hn : n=0 ∨ n=1) :
    (edge θ n (-h₂) + (starRingEnd ℂ) (edge θ (n-2) h₂))/(2*Complex.I*(θ:ℂ)) =
      Complex.I*(crossing θ:ℂ) := by
  have hi : h₂ 0 = 2 := rfl
  have hcθ : (θ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hcθ)]
  rcases hn with rfl | rfl <;>
    simp [edge,negative_coefficient,positive_coefficient,hi,p,crossing,Complex.conj_ofNat] <;>
    field_simp [hcθ] <;> ring_nf <;> simp [Complex.I_sq]

def neighborBudget (θ : ℝ) (f : CellL2) (n r : ℤ) :=
  ∑ h ∈ tensor.outgoing 0, ‖edge θ n h‖*‖slice f (n+h 0) (r+h 2) 0‖

/-- Each low-edge contribution on a physical kernel is controlled by
the same symmetric outer-product cost used in the literal verifier. -/
theorem physical_low_crossing (β θ e K Dplus Dminus : ℝ) (hθ : 0 < θ)
    (det : Detuned β e K Dplus Dminus)
    (u : formGraph 0) (hu : complexFormPencil tensor.field tensor.boundedField (energy e) (z β θ) u = 0)
    (n r : ℤ) (hr : |(r:ℝ)| ≤ K) (hs : |((r-1:ℤ):ℝ)| ≤ K) :
    2*crossing θ*‖slice (formGraphValue 0 u) n r 0‖*‖slice (formGraphValue 0 u) (n-2) (r-1) 0‖ ≤
      (2*crossing θ/(layerGap K Dplus Dminus r * layerGap K Dplus Dminus (r-1))) *
      neighborBudget θ (formGraphValue 0 u) n r * neighborBudget θ (formGraphValue 0 u) (n-2) (r-1) := by
  let f := formGraphValue 0 u
  have h₁ : layerGap K Dplus Dminus r * ‖slice f n r 0‖ ≤ neighborBudget θ f n r :=
    physical_strip_bound _ _ _ _ _ _ det u hu _ _ hr
  have h₂' : layerGap K Dplus Dminus (r-1) * ‖slice f (n-2) (r-1) 0‖ ≤ neighborBudget θ f (n-2) (r-1) :=
    physical_strip_bound _ _ _ _ _ _ det u hu _ _ hs
  have d₁ : 0 < layerGap K Dplus Dminus r := (det 0 r hr).1
  have d₂ : 0 < layerGap K Dplus Dminus (r-1) := (det 0 (r-1) hs).1
  have hprod := mul_le_mul h₁ h₂' (mul_nonneg d₂.le (norm_nonneg _))
    ((mul_nonneg d₁.le (norm_nonneg _)).trans h₁)
  have hpos : 0 ≤ 2*crossing θ := by unfold crossing; positivity
  change 2*crossing θ*‖slice f n r 0‖*‖slice f (n-2) (r-1) 0‖ ≤ _
  field_simp [d₁,d₂]
  change _ ≤ _ * neighborBudget θ f (n-2) (r-1)
  nlinarith only [mul_le_mul_of_nonneg_left hprod hpos]

/-- The fixed .7-height, .868 crossing cost on every archived analytic
middle panel for the literal Class 49 complex fibre kernel. -/
theorem archived_physical_crossing (P : Panel) (hP : P ∈ analyticPanels) (e : ℝ)
    (hl : (P.lower:ℝ)/100 ≤ e) (hu : e ≤ (P.upper:ℝ)/100) (u : formGraph 0)
    (hk : complexFormPencil tensor.field tensor.boundedField (energy e) (z (phase P.label) (7/10)) u = 0)
    (n r : ℤ) (hr : |(r:ℝ)| ≤ 11) (hs : |((r-1:ℤ):ℝ)| ≤ 11) :
    2*(868/1000)*‖slice (formGraphValue 0 u) n r 0‖*‖slice (formGraphValue 0 u) (n-2) (r-1) 0‖ ≤
      (2*(868/1000)/(layerGap 11 15 12 r * layerGap 11 15 12 (r-1))) *
      neighborBudget (7/10) (formGraphValue 0 u) n r * neighborBudget (7/10) (formGraphValue 0 u) (n-2) (r-1) := by
  simpa only [crossing_seven_tenths] using physical_low_crossing _ (7/10) _ _ _ _ (by norm_num)
    (archived_detuning P hP e hl hu) u hk n r hr hs

end PeriodicAcoustic.Class49.VerticalRows
