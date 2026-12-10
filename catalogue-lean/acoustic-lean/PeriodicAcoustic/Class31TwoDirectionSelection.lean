import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The two finite avoidance steps for irrational alignment in Class 31. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class31

private def phasePeriod (p : ℝ) : Set ℝ := Ico 0 p

private def nearPhase (p b r : ℝ) (j : ℤ) : Set ℝ :=
  Icc (-r-b-p*j) (r-b-p*j)

private def unfoldedNearPhase (p b r : ℝ) (j : ℤ) : Set ℝ :=
  Icc (-r-b) (r-b) ∩ Ico (p*j) (p*(j+1))

private theorem unfold_nearPhase (p b r : ℝ) (j : ℤ) :
    nearPhase p b r j ∩ phasePeriod p =
      (fun x : ℝ => x+p*j) ⁻¹' unfoldedNearPhase p b r j := by
  ext x
  simp only [nearPhase,phasePeriod,unfoldedNearPhase,mem_preimage,mem_inter_iff,mem_Icc,mem_Ico]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
    (refine ⟨⟨by linarith,by linarith⟩,by linarith,?_⟩
     rw [mul_add,mul_one] at *
     linarith)

private theorem unfoldedNearPhase_pairwise {p : ℝ} (hp : 0 < p) (b r : ℝ) :
    Pairwise (fun j l => Disjoint (unfoldedNearPhase p b r j) (unfoldedNearPhase p b r l)) := by
  intro j l hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain h | h := lt_or_gt_of_ne hne
  · have h' : (j : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast (show j+1 ≤ l by omega)
    exact (not_lt_of_ge (hy.2.1.trans' (mul_le_mul_of_nonneg_left h' hp.le))) hx.2.2
  · have h' : (l : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (show l+1 ≤ j by omega)
    exact (not_lt_of_ge (hx.2.1.trans' (mul_le_mul_of_nonneg_left h' hp.le))) hy.2.2

private theorem nearPhase_sum_le (p b r : ℝ) (hp : 0 < p) (hr : 0 ≤ r) (A : Finset ℤ) :
    (∑ j ∈ A, volume.real (nearPhase p b r j ∩ phasePeriod p)) ≤ 2*r := by
  let U := unfoldedNearPhase p b r
  have hM (j : ℤ) : MeasurableSet (U j) := measurableSet_Icc.inter measurableSet_Ico
  have hF (j : ℤ) : volume (U j) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (inter_subset_left : U j ⊆ _))
  have hEq (j : ℤ) : volume.real (nearPhase p b r j ∩ phasePeriod p) = volume.real (U j) := by
    rw [unfold_nearPhase,measureReal_def,measureReal_def]
    rw [(measurePreserving_add_right (volume : Measure ℝ) (p*j)).measure_preimage (hM j).nullMeasurableSet]
  simp only [hEq]
  rw [← measureReal_biUnion_finset
    (fun j _ l _ hne => unfoldedNearPhase_pairwise hp b r hne) (fun j _ => hM j) (fun j _ => hF j)]
  calc
    _ ≤ volume.real (Icc (-r-b) (r-b)) := by
      apply measureReal_mono
      · exact iUnion₂_subset fun _ _ => inter_subset_left
      · simp [Real.volume_Icc]
    _ = 2*r := by
      rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal]
      · ring
      · linarith

/-- In one full period of the first real phase, the number of genuinely
near labels is controlled by the number of second labels alone. Here
`b l` can be any real shift, in particular an irrational multiple of `l`. -/
theorem exists_phase_near_card_le (p r : ℝ) (hp : 0 < p) (hr : 0 ≤ r)
    (A B : Finset ℤ) (b : ℤ → ℝ) :
    ∃ x ∈ Ico (0 : ℝ) p,
      (((A ×ˢ B).filter (fun jl => |p*jl.1+x+b jl.2| ≤ r)).card : ℝ) ≤
        (B.card : ℝ)*(2*r/p) := by
  classical
  let D := phasePeriod p
  let μ : Measure ℝ := volume.restrict D
  have hD : volume D = ENNReal.ofReal p := by simp [D,phasePeriod,Real.volume_Ico]
  have hne : volume D ≠ 0 := by rw [hD]; exact ENNReal.ofReal_ne_zero_iff.mpr hp
  have hfin : volume D ≠ ∞ := by rw [hD]; exact ENNReal.ofReal_ne_top
  have hμfin : IsFiniteMeasure μ := ⟨by
    rw [show μ Set.univ = volume D from Measure.restrict_apply_univ D,hD]
    simp⟩
  let f (jl : ℤ × ℤ) : ℝ → ℝ := (nearPhase p (b jl.2) r jl.1).indicator (fun _ => 1)
  have hM (jl : ℤ × ℤ) : MeasurableSet (nearPhase p (b jl.2) r jl.1) := measurableSet_Icc
  have hint (jl : ℤ × ℤ) : Integrable (f jl) μ := (integrable_const 1).indicator (hM jl)
  let N (x : ℝ) := ∑ jl ∈ A ×ˢ B, f jl x
  have hN (x : ℝ) : N x =
      (((A ×ˢ B).filter (fun jl => |p*jl.1+x+b jl.2| ≤ r)).card : ℝ) := by
    have he (jl : ℤ × ℤ) :
        x ∈ nearPhase p (b jl.2) r jl.1 ↔ |p*jl.1+x+b jl.2| ≤ r := by
      simp only [nearPhase,mem_Icc,abs_le]
      constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
    simp only [N,f,indicator,he]
    rw [← Finset.sum_filter]
    simp
  have hmeasure (jl : ℤ × ℤ) :
      (∫ x, f jl x ∂μ) = volume.real (nearPhase p (b jl.2) r jl.1 ∩ D) := by
    rw [show f jl = _ from rfl,integral_indicator (hM jl),setIntegral_const,
      measureReal_def,show μ (nearPhase p (b jl.2) r jl.1) =
        volume (nearPhase p (b jl.2) r jl.1 ∩ D) from Measure.restrict_apply (hM jl)]
    simp [measureReal_def]
  have hNint : IntegrableOn N D := integrable_finsetSum _ fun jl _ => hint jl
  obtain ⟨x,hx,hxle⟩ := exists_le_setAverage hne hfin hNint
  refine ⟨x,hx,?_⟩
  rw [← hN]
  apply hxle.trans
  rw [setAverage_eq,measureReal_def,hD,ENNReal.toReal_ofReal hp.le]
  rw [smul_eq_mul,mul_comm p⁻¹,← div_eq_mul_inv]
  change (∫ x, N x ∂μ)/p ≤ _
  rw [show N = (fun x => ∑ jl ∈ A ×ˢ B, f jl x) from rfl]
  rw [integral_finsetSum _ (fun jl _ => hint jl)]
  simp only [hmeasure]
  rw [Finset.sum_product,Finset.sum_comm]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ ∑ l ∈ B, (2*r) := Finset.sum_le_sum fun l _ => nearPhase_sum_le p (b l) r hp hr A
    _ = (B.card : ℝ)*(2*r/p)*p := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      field_simp

/-- A finite list of spectral points excludes at most its cardinality
times the length of a forbidden interval. -/
theorem exists_clear_height_sq (S : Finset ℝ) (a b r : ℝ) (hr : 0 ≤ r)
    (h : (S.card : ℝ)*(2*r) < b-a) :
    ∃ s ∈ Icc a b, ∀ ev ∈ S, r ≤ |ev-s| := by
  let I := Icc a b
  let bad (ev : ℝ) := Ioo (ev-r) (ev+r)
  have hI : volume I = ENNReal.ofReal (b-a) := Real.volume_Icc
  have hBad : volume (⋃ ev ∈ S, bad ev) ≤ ENNReal.ofReal ((S.card : ℝ)*(2*r)) := by
    apply (measure_biUnion_finset_le S bad).trans_eq
    have hb (ev : ℝ) : volume (bad ev) = ENNReal.ofReal (2*r) := by
      rw [Real.volume_Ioo]; congr 1; ring
    simp only [hb]
    simp only [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  obtain ⟨s,hs,havoid⟩ : ∃ s ∈ I, s ∉ ⋃ ev ∈ S, bad ev := by
    by_contra! hcover
    have hm := (measure_mono hcover).trans hBad
    rw [hI] at hm
    exact h.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm)
  refine ⟨s,hs,fun ev hev => ?_⟩
  by_contra! hsEv
  have hineq := abs_lt.mp hsEv
  apply havoid
  exact mem_iUnion₂.mpr ⟨ev,hev,⟨by linarith [hineq.2],by linarith [hineq.1]⟩⟩

/-- Finite spectral avoidance in two invariant directions. The second-label
shift is arbitrary. The spectral set may depend on the real phase, since it
is consulted only after that phase has been selected. -/
theorem exists_phase_and_clear_height_sq (p α r u v : ℝ) (hp : 0 < p)
    (hα : 0 ≤ α) (hr : 0 ≤ r) (A B : Finset ℤ) (b : ℤ → ℝ)
    (spectrum : ℝ → ℤ × ℤ → Finset ℝ) (M : ℕ)
    (hcount : ∀ x ∈ Ico (0 : ℝ) p, ∀ jl ∈ A ×ˢ B,
      |p*jl.1+x+b jl.2| ≤ α → (spectrum x jl).card ≤ M)
    (hbudget : ((B.card : ℝ)*(2*α/p))*M*(2*r) < v-u) :
    ∃ x ∈ Ico (0 : ℝ) p, ∃ s ∈ Icc u v, ∀ jl ∈ A ×ˢ B,
      α < |p*jl.1+x+b jl.2| ∨ ∀ ev ∈ spectrum x jl, r ≤ |ev-s| := by
  classical
  obtain ⟨x,hx,hcard⟩ := exists_phase_near_card_le p α hp hα A B b
  let N := (A ×ˢ B).filter (fun jl => |p*jl.1+x+b jl.2| ≤ α)
  let S := N.biUnion (spectrum x)
  have hS : S.card ≤ N.card*M := calc
    _ ≤ ∑ jl ∈ N, (spectrum x jl).card := Finset.card_biUnion_le
    _ ≤ ∑ _jl ∈ N, M := Finset.sum_le_sum fun jl hjl =>
      hcount x hx jl (Finset.mem_filter.mp hjl).1 (Finset.mem_filter.mp hjl).2
    _ = _ := by simp [Nat.mul_comm]
  have hS' : (S.card : ℝ) ≤ (N.card : ℝ)*M := by exact_mod_cast hS
  have hbud : (S.card : ℝ)*(2*r) < v-u := by
    calc
      _ ≤ ((N.card : ℝ)*M)*(2*r) := mul_le_mul_of_nonneg_right hS' (by positivity)
      _ ≤ ((B.card : ℝ)*(2*α/p))*M*(2*r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      _ < _ := hbudget
  obtain ⟨s,hs,hdis⟩ := exists_clear_height_sq S u v r hr hbud
  refine ⟨x,hx,s,hs,fun jl hjl => ?_⟩
  by_cases h : |p*jl.1+x+b jl.2| ≤ α
  · refine Or.inr fun ev hev => hdis ev ?_
    exact Finset.mem_biUnion.mpr ⟨jl,Finset.mem_filter.mpr ⟨hjl,h⟩,hev⟩
  · exact Or.inl (lt_of_not_ge h)

/-- The finite-data `√T` separation behind the irrational two-direction
estimate. The hypotheses isolate the one-dimensional count needed from the
actual self-adjoint blocks. -/
theorem exists_phase_and_height_for_divisors (p a c T δ L M : ℝ)
    (hp : 0 < p) (ha : a ≠ 0) (hc : 0 < c) (hT : 0 < T) (hδ : 0 ≤ δ)
    (hL : 0 ≤ L)
    (A B : Finset ℤ) (b : ℤ → ℝ) (spectrum : ℝ → ℤ × ℤ → Finset ℝ)
    (N : ℕ) (hlabels : (B.card : ℝ) ≤ L*T) (hnumber : (N : ℝ) ≤ M*T)
    (hcount : ∀ x ∈ Ico (0 : ℝ) p, ∀ jl ∈ A ×ˢ B,
      |p*jl.1+x+b jl.2| ≤ δ*Real.sqrt T/(2*T * |a|) → (spectrum x jl).card ≤ N)
    (hbudget : 2*L*M*δ^2 < 3*c * |a| * p) :
    ∃ x ∈ Ico (0 : ℝ) p, ∃ τ ∈ Icc T (2*T), ∀ jl ∈ A ×ˢ B,
      ∀ ev ∈ spectrum x jl, δ*Real.sqrt T ≤
        max |ev-c*τ^2| |2*τ*a*(p*jl.1+x+b jl.2)| := by
  let r := δ*Real.sqrt T
  let α := r/(2*T * |a|)
  have hr : 0 ≤ r := mul_nonneg hδ (Real.sqrt_nonneg T)
  have habs : 0 < |a| := abs_pos.mpr ha
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hrSq : r^2 = δ^2*T := by
    rw [show r = δ*Real.sqrt T from rfl,mul_pow,Real.sq_sqrt hT.le]
  have hbudget' :
      ((B.card : ℝ)*(2*α/p))*N*(2*r) < c*(2*T)^2-c*T^2 := by
    have hpositive : 0 < T * |a| * p := by positivity
    have hrewrite : ((B.card : ℝ)*(2*α/p))*N*(2*r) =
        (2*(B.card : ℝ)*N*r^2)/(T * |a| * p) := by
      dsimp [α]
      field_simp
    have hprod : (B.card : ℝ)*N ≤ (L*T)*(M*T) :=
      mul_le_mul hlabels hnumber (Nat.cast_nonneg _) (mul_nonneg hL hT.le)
    rw [hrewrite,div_lt_iff₀ hpositive,hrSq]
    calc
      2*(B.card : ℝ)*N*(δ^2*T) = ((B.card : ℝ)*N)*(2*(δ^2*T)) := by ring
      _ ≤ ((L*T)*(M*T))*(2*(δ^2*T)) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (2*L*M*δ^2)*T^3 := by ring
      _ < (3*c * |a| * p)*T^3 := mul_lt_mul_of_pos_right hbudget (by positivity)
      _ = (c*(2*T)^2-c*T^2)*(T * |a| * p) := by ring
  obtain ⟨x,hx,s,hs,hclear⟩ := exists_phase_and_clear_height_sq p α r (c*T^2) (c*(2*T)^2)
    hp hα hr A B b spectrum N hcount hbudget'
  let τ := Real.sqrt (s/c)
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ c*T^2).trans hs.1
  have hτ₀ : 0 ≤ τ := Real.sqrt_nonneg _
  have hτSq : τ^2 = s/c := Real.sq_sqrt (div_nonneg hs₀ hc.le)
  have huse : c*τ^2 = s := by rw [hτSq,mul_div_cancel₀ _ hc.ne']
  have hτ : τ ∈ Icc T (2*T) := by
    constructor
    · apply (sq_le_sq₀ hT.le hτ₀).mp
      apply le_of_mul_le_mul_left _ hc
      simpa only [huse] using hs.1
    · apply (sq_le_sq₀ hτ₀ (by positivity)).mp
      apply le_of_mul_le_mul_left _ hc
      simpa only [huse] using hs.2
  refine ⟨x,hx,τ,hτ,fun jl hjl ev hev => ?_⟩
  obtain hfar | hnear := hclear jl hjl
  · apply (le_max_right _ _).trans'
    change r ≤ _
    have hfactor : 0 < 2*T * |a| := by positivity
    have hfar' := (div_lt_iff₀ hfactor).mp hfar
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),abs_of_nonneg hτ₀]
    calc
      r ≤ |p*jl.1+x+b jl.2| * (2*T * |a|) := hfar'.le
      _ = (2*T * |a|) * |p*jl.1+x+b jl.2| := mul_comm _ _
      _ ≤ _ := by gcongr; exact hτ.1
  · apply (le_max_left _ _).trans'
    simpa only [huse] using hnear ev hev

end PeriodicAcoustic.Class31
