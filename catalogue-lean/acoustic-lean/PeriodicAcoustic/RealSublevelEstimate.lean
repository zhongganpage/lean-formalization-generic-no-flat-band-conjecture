import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Quantitative sublevel estimates from a lower bound on an iterated real
derivative. Pairing separated points allows the mean value theorem to be
iterated without introducing divided differences. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic

/-- From 2^m separated test points where f is small, find one point at
which the m-th derivative is small. Pairing consecutive points preserves
the separation while reducing their number by half. -/
theorem exists_small_iteratedDeriv_of_separated {a b r ε : ℝ} (m : ℕ) (f : ℝ → ℝ)
    (hr : 0 < r) (hε : 0 ≤ ε)
    (hcont : ∀ k < m, ContinuousOn (iteratedDeriv k f) (Ioo a b))
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo a b))
    (x : Fin (2^m) → ℝ) (hx : ∀ i, x i ∈ Ioo a b)
    (hsep : ∀ i j, i < j → r ≤ x j - x i) (hval : ∀ i, |f (x i)| ≤ ε) :
    ∃ t ∈ Ioo a b, |iteratedDeriv m f t| ≤ (2/r)^m * ε := by
  induction m generalizing f ε with
  | zero =>
    let i : Fin (2^0) := ⟨0,by decide⟩
    exact ⟨x i,hx i,by simpa only [iteratedDeriv_zero,pow_zero,one_mul] using hval i⟩
  | succ m ih =>
    let l (i : Fin (2^m)) : Fin (2^(m+1)) := ⟨2*i.val,by rw [pow_succ]; omega⟩
    let u (i : Fin (2^m)) : Fin (2^(m+1)) := ⟨2*i.val+1,by rw [pow_succ]; omega⟩
    have hpair (i : Fin (2^m)) : ∃ y ∈ Ioo (x (l i)) (x (u i)), |deriv f y| ≤ (2/r)*ε := by
      have hstep : l i < u i := by change 2*i.val < 2*i.val+1; omega
      have hgap := hsep (l i) (u i) hstep
      have hpos : x (l i) < x (u i) := sub_pos.mp (hr.trans_le hgap)
      have hdom : Icc (x (l i)) (x (u i)) ⊆ Ioo a b :=
        fun _ h => ⟨(hx (l i)).1.trans_le h.1,h.2.trans_lt (hx (u i)).2⟩
      have hc : ContinuousOn f (Ioo a b) := by simpa only [iteratedDeriv_zero] using hcont 0 (Nat.zero_lt_succ m)
      have hd : DifferentiableOn ℝ f (Ioo a b) := by
        simpa only [iteratedDeriv_zero] using hdiff 0 (Nat.zero_lt_succ m)
      obtain ⟨y,hy,hslope⟩ := exists_deriv_eq_slope f hpos (hc.mono hdom)
        (hd.mono (Ioo_subset_Icc_self.trans hdom))
      refine ⟨y,hy,?_⟩
      rw [hslope,abs_div,abs_of_pos (sub_pos.mpr hpos)]
      have hdiffBound : |f (x (u i)) - f (x (l i))| ≤ 2*ε := by
        have h := abs_sub_le (f (x (u i))) 0 (f (x (l i)))
        simp only [sub_zero,zero_sub,abs_neg] at h
        linarith only [h,hval (u i),hval (l i)]
      calc
        _ ≤ (2*ε) / (x (u i) - x (l i)) := div_le_div_of_nonneg_right hdiffBound (sub_nonneg.mpr hpos.le)
        _ ≤ (2*ε) / r := div_le_div_of_nonneg_left (by positivity) hr hgap
        _ = (2/r)*ε := by ring
    choose y hy hyval using hpair
    have hyI (i : Fin (2^m)) : y i ∈ Ioo a b :=
      ⟨(hx (l i)).1.trans (hy i).1,(hy i).2.trans (hx (u i)).2⟩
    have hySep (i j : Fin (2^m)) (hij : i < j) : r ≤ y j - y i := by
      have hp : u i < l j := by
        change 2*i.val+1 < 2*j.val
        have : i.val < j.val := hij
        omega
      linarith only [hsep (u i) (l j) hp,(hy i).2,(hy j).1]
    obtain ⟨t,ht,htval⟩ := ih (ε := (2/r)*ε) (deriv f) (by positivity)
      (fun k hk => by rw [← iteratedDeriv_succ']; exact hcont (k+1) (Nat.succ_lt_succ hk))
      (fun k hk => by rw [← iteratedDeriv_succ']; exact hdiff (k+1) (Nat.succ_lt_succ hk))
      y hyI hySep hyval
    exact ⟨t,ht,by rwa [iteratedDeriv_succ',pow_succ,mul_assoc]⟩

private theorem exists_separated_or_finite_ball_cover (S : Set ℝ) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    (∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ S ∧ F.card = N ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r ≤ dist x y) ∨
    (∃ F : Finset ℝ, F.card < N ∧ S ⊆ ⋃ x ∈ F, Metric.ball x r) := by
  classical
  induction N with
  | zero => exact Or.inl ⟨∅,by simp,by simp,by simp⟩
  | succ N ih =>
    rcases ih with ⟨F,hF,hN,hsep⟩ | ⟨F,hcard,hcover⟩
    · by_cases hcover : S ⊆ ⋃ x ∈ F, Metric.ball x r
      · exact Or.inr ⟨F,by omega,hcover⟩
      · obtain ⟨z,hz,hout⟩ := not_subset.mp hcover
        have hdist (x : ℝ) (hx : x ∈ F) : r ≤ dist z x :=
          not_lt.mp (fun h => hout (mem_iUnion₂.mpr ⟨x,hx,h⟩))
        have hzF : z ∉ F := fun h => hr.not_ge (by simpa using hdist z h)
        refine Or.inl ⟨insert z F,?_,by simp [hzF,hN],?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hz
          · exact hF hx
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with hxz | hxF <;>
            rcases Finset.mem_insert.mp hy with hyz | hyF
          · exact (hne (hxz.trans hyz.symm)).elim
          · rw [hxz]; exact hdist y hyF
          · rw [hyz,dist_comm]; exact hdist x hxF
          · exact hsep x hxF y hyF hne
    · exact Or.inr ⟨F,hcard.trans (Nat.lt_succ_self N),hcover⟩

/-- A quantitative derivative lower bound forces a finite covering of the
sublevel set. The radius formulation avoids taking roots at zero. -/
theorem volume_sublevel_le_of_iteratedDeriv_lower_bound_radius {a b c r ε : ℝ} (m : ℕ) (f : ℝ → ℝ)
    (hr : 0 < r) (hε : 0 ≤ ε) (hthreshold : (2/r)^m * ε < c)
    (hcont : ∀ k < m, ContinuousOn (iteratedDeriv k f) (Ioo a b))
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo a b))
    (hlower : ∀ t ∈ Ioo a b, c ≤ |iteratedDeriv m f t|) :
    volume {t ∈ Ioo a b | |f t| ≤ ε} ≤ ENNReal.ofReal (((2^m-1 : ℕ) : ℝ) * (2*r)) := by
  classical
  let S := {t ∈ Ioo a b | |f t| ≤ ε}
  rcases exists_separated_or_finite_ball_cover S hr (2^m) with ⟨F,hF,hcard,hsep⟩ | ⟨F,hcard,hcover⟩
  · let x := F.orderEmbOfFin hcard
    have hmem (i : Fin (2^m)) : x i ∈ S := hF (F.orderEmbOfFin_mem hcard i)
    have hgap (i j : Fin (2^m)) (hij : i < j) : r ≤ x j - x i := by
      have hlt := x.strictMono hij
      have h := hsep (x j) (F.orderEmbOfFin_mem hcard j) (x i) (F.orderEmbOfFin_mem hcard i)
        hlt.ne'
      simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlt.le)] using h
    obtain ⟨t,ht,hsmall⟩ := exists_small_iteratedDeriv_of_separated m f hr hε hcont hdiff x
      (fun i => (hmem i).1) hgap (fun i => (hmem i).2)
    exact (hthreshold.not_ge ((hlower t ht).trans hsmall)).elim
  · have hcard' : F.card ≤ 2^m-1 := by omega
    calc
      volume S ≤ volume (⋃ x ∈ F, Metric.ball x r) := measure_mono hcover
      _ ≤ ∑ x ∈ F, volume (Metric.ball x r) := measure_biUnion_finset_le F _
      _ = ENNReal.ofReal ((F.card : ℝ) * (2*r)) := by
        simp only [Real.volume_ball]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard') (by positivity))

/-- The sublevel set has Lebesgue outer measure at most a constant times
ε^(1/m). The estimate is uniform over all functions satisfying the same
positive lower bound on the m-th derivative. -/
theorem volume_sublevel_le_of_iteratedDeriv_lower_bound {a b c ε : ℝ} {m : ℕ} (hm : 0 < m)
    (f : ℝ → ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hcont : ∀ k < m, ContinuousOn (iteratedDeriv k f) (Ioo a b))
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo a b))
    (hlower : ∀ t ∈ Ioo a b, c ≤ |iteratedDeriv m f t|) :
    volume {t ∈ Ioo a b | |f t| ≤ ε} ≤
      ENNReal.ofReal (4 * ((2^m-1 : ℕ) : ℝ) * (2*ε/c)^((m : ℝ)⁻¹)) := by
  let ρ := (2*ε/c)^((m : ℝ)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hpow : ρ^m = 2*ε/c := Real.rpow_inv_natCast_pow (by positivity) hm.ne'
  have hr : 0 < 2*ρ := by positivity
  have he : (2/(2*ρ))^m * ε = c/2 := by
    rw [show 2/(2*ρ) = ρ⁻¹ by field_simp [hρ.ne'],inv_pow,hpow]
    field_simp [hc.ne',hε.ne']
  have hh := volume_sublevel_le_of_iteratedDeriv_lower_bound_radius m f hr hε.le
    (show (2/(2*ρ))^m * ε < c by rw [he]; linarith) hcont hdiff hlower
  convert hh using 2
  dsimp only [ρ]
  ring

end PeriodicAcoustic
