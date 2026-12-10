import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import PeriodicAcoustic.HolomorphicSublevelEstimate

/-! A single nearby pair of roots makes the resultant of two monic
polynomials small, with an explicit bound on the other factors. -/

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace PeriodicAcoustic

private theorem norm_multiset_prod_le_pow (s : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z ∈ s, ‖z‖ ≤ R) : ‖s.prod‖ ≤ R^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.prod_cons,Multiset.card_cons,Complex.norm_mul,pow_succ']
    exact mul_le_mul (h z (Multiset.mem_cons_self ..))
      (ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))) (norm_nonneg _) hR

/-- For two monic split polynomials whose roots have modulus at most R,
a specified pair of roots contributes its exact distance to the bound
on the resultant. All remaining factors are bounded by 2R. -/
theorem norm_resultant_le_of_near_roots {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic)
    (hps : p.Splits) (hqs : q.Splits) {R : ℝ} (hR : 0 ≤ R)
    (hpR : ∀ z ∈ p.roots, ‖z‖ ≤ R) (hqR : ∀ z ∈ q.roots, ‖z‖ ≤ R)
    {z w : ℂ} (hz : z ∈ p.roots) (hw : w ∈ q.roots) :
    ‖p.resultant q‖ ≤ ‖z-w‖ * (2*R)^(p.natDegree*q.natDegree-1) := by
  let T := (p.roots ×ˢ q.roots).map (fun v : ℂ × ℂ => v.1-v.2)
  have hmem : z-w ∈ T :=
    Multiset.mem_map.mpr ⟨(z,w),Multiset.mem_product.mpr ⟨hz,hw⟩,rfl⟩
  have hT (v : ℂ) (hv : v ∈ T) : ‖v‖ ≤ 2*R := by
    obtain ⟨⟨u₁,u₂⟩,hu,rfl⟩ := Multiset.mem_map.mp hv
    obtain ⟨hu₁,hu₂⟩ := Multiset.mem_product.mp hu
    exact (norm_sub_le _ _).trans (by linarith only [hpR u₁ hu₁,hqR u₂ hu₂])
  obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : V.card = p.natDegree*q.natDegree-1 := by
    have hc : T.card = p.natDegree*q.natDegree := by
      simp only [T,Multiset.card_map,Multiset.card_product,← hps.natDegree_eq_card_roots,
        ← hqs.natDegree_eq_card_roots]
    rw [hV,Multiset.card_cons] at hc
    omega
  have hres : p.resultant q = T.prod := resultant_eq_prod_roots_sub p q hp hq hps hqs
  rw [hres,hV,Multiset.prod_cons,Complex.norm_mul,← hcard]
  exact mul_le_mul_of_nonneg_left (norm_multiset_prod_le_pow V (by positivity)
    (fun v hv => hT v (hV.symm ▸ Multiset.mem_cons_of_mem hv))) (norm_nonneg _)

/-- A locally uniformly convergent holomorphic family of resultants has
a uniform power bound on the measure of adjustment parameters at which
some pair of polynomial roots lies within ε. -/
theorem eventually_compact_nearRoot_volume_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : ι → ℂ → ℂ} {d : ℂ → ℂ} {U : Set ℂ} (J : Set ℝ) (hJ : IsCompact J)
    (hU : IsOpen U) (hJU : ∀ t ∈ J, (t : ℂ) ∈ U)
    (hD : ∀ᶠ i in l, DifferentiableOn ℂ (D i) U)
    (hconv : TendstoLocallyUniformlyOn D d l U)
    (hne : ∀ t ∈ J, ¬ ∀ᶠ z in 𝓝 (t : ℂ), d z = 0)
    (P Q : ι → ℝ → ℂ[X]) (N : ℕ) {R : ℝ} (hR : 1 ≤ 2*R)
    (hdata : ∀ᶠ i in l, ∀ t ∈ J, (P i t).Monic ∧ (Q i t).Monic ∧ (P i t).Splits ∧ (Q i t).Splits ∧
      (P i t).natDegree * (Q i t).natDegree ≤ N ∧
      (∀ z ∈ (P i t).roots, ‖z‖ ≤ R) ∧ (∀ w ∈ (Q i t).roots, ‖w‖ ≤ R) ∧
      D i (t : ℂ) = (P i t).resultant (Q i t)) :
    ∃ C γ δ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < δ ∧
      ∀ᶠ i in l, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ J | ∃ z ∈ (P i t).roots, ∃ w ∈ (Q i t).roots, ‖z-w‖ ≤ ε} ≤
          ENNReal.ofReal (C * ε^γ) := by
  obtain ⟨C,γ,δ,hC,hγ,hδ,hmeasure⟩ := eventually_compact_holomorphic_sublevel_bound J hJ hU hJU hD hconv hne
  let K := (2*R)^N
  have hK : 0 < K := pow_pos (zero_lt_one.trans_le hR) N
  refine ⟨C*K^γ,γ,δ/K,mul_pos hC (Real.rpow_pos_of_pos hK _),hγ,div_pos hδ hK,?_⟩
  filter_upwards [hdata,hmeasure] with i hi hbound
  intro ε hε
  have hsmall : K*ε ∈ Ioo 0 δ :=
    ⟨mul_pos hK hε.1,by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hε.2⟩
  have hsub : {t ∈ J | ∃ z ∈ (P i t).roots, ∃ w ∈ (Q i t).roots, ‖z-w‖ ≤ ε} ⊆
      {t ∈ J | ‖D i (t : ℂ)‖ ≤ K*ε} := by
    rintro t ⟨ht,z,hz,w,hw,hdiff⟩
    obtain ⟨hp,hq,hps,hqs,hdeg,hpR,hqR,hDet⟩ := hi t ht
    refine ⟨ht,?_⟩
    rw [hDet,mul_comm K ε]
    have hpow : (2*R)^((P i t).natDegree*(Q i t).natDegree-1) ≤ K :=
      pow_le_pow_right₀ hR (Nat.le_trans (Nat.sub_le _ _) hdeg)
    exact (norm_resultant_le_of_near_roots hp hq hps hqs (by linarith only [hR]) hpR hqR hz hw).trans
      (mul_le_mul hdiff hpow (pow_nonneg (zero_le_one.trans hR) _) hε.1.le)
  refine (measure_mono hsub).trans ?_
  have hb := hbound (K*ε) hsmall
  rwa [Real.mul_rpow hK.le hε.1.le,← mul_assoc] at hb

end PeriodicAcoustic
