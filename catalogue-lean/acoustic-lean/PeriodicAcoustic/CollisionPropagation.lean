import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-! Continuation of a closed collision set by a compact maximum argument.
The set may contain crossings and branching; no individual branch is selected. -/

open Set Filter
namespace PeriodicAcoustic

/-- Every nonterminal collision can advance inside the interval, with
energy growth controlled over that step. Step lengths can tend to zero. -/
def ForwardCollisionBound (P : Set (ℝ × ℝ)) (t₀ t₁ C : ℝ) : Prop :=
  ∀ t e, (t,e) ∈ P → t₀ ≤ t → t < t₁ →
    ∃ t' ∈ Ioc t t₁, ∃ e', (t',e') ∈ P ∧ e' ≤ e * Real.exp (C*(t'-t))

/-- Local forward propagation at closed, nonnegative collisions reaches
the far endpoint with the same exponential energy bound. -/
theorem closed_collision_propagates {P : Set (ℝ × ℝ)} (hP : IsClosed P)
    (hpos : ∀ p ∈ P, 0 ≤ p.2) {t₀ t₁ E C : ℝ} (ht : t₀ ≤ t₁) (hstart : (t₀,E) ∈ P)
    (hstep : ForwardCollisionBound P t₀ t₁ C) :
    ∃ e, (t₁,e) ∈ P ∧ 0 ≤ e ∧ e ≤ E * Real.exp (C*(t₁-t₀)) := by
  let cap : ℝ → ℝ := fun t => E * Real.exp (C*(t-t₀))
  let upper := E * Real.exp (|C| * (t₁-t₀))
  let Q := ((Icc t₀ t₁ ×ˢ Icc 0 upper) ∩ P) ∩ {p : ℝ×ℝ | p.2 ≤ cap p.1}
  have hE : 0 ≤ E := hpos (t₀,E) hstart
  have hcap (t : ℝ) (h : t ∈ Icc t₀ t₁) : cap t ≤ upper := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hE
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (sub_nonneg.mpr h.1)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 t₀) (abs_nonneg C))
  have hQ : IsCompact Q := by
    apply (((isCompact_Icc.prod isCompact_Icc).inter_right hP).inter_right)
    apply isClosed_le continuous_snd
    dsimp only [cap]; fun_prop
  have hzero : cap t₀ = E := by simp [cap]
  have hQ0 : (t₀,E) ∈ Q :=
    ⟨⟨⟨⟨le_rfl,ht⟩,hE,hzero ▸ hcap t₀ ⟨le_rfl,ht⟩⟩,hstart⟩,hzero.ge⟩
  obtain ⟨⟨s,e⟩,hs,hmax⟩ := hQ.exists_isMaxOn ⟨(t₀,E),hQ0⟩ continuous_fst.continuousOn
  obtain ⟨⟨⟨hsI,heI⟩,hsP⟩,hse⟩ := hs
  have hs1 : s=t₁ := by
    by_contra hn
    obtain ⟨t',ht',e',hP',he'⟩ := hstep s e hsP hsI.1 (lt_of_le_of_ne hsI.2 hn)
    have htI : t' ∈ Icc t₀ t₁ := ⟨hsI.1.trans ht'.1.le,ht'.2⟩
    have hbound : e' ≤ cap t' := calc
      _ ≤ e * Real.exp (C*(t'-s)) := he'
      _ ≤ cap s * Real.exp (C*(t'-s)) := mul_le_mul_of_nonneg_right hse (Real.exp_pos _).le
      _ = cap t' := by
        simp only [cap,mul_assoc,← Real.exp_add]
        congr 2; ring
    have hmember : (t',e') ∈ Q :=
      ⟨⟨⟨htI,hpos _ hP',hbound.trans (hcap _ htI)⟩,hP'⟩,hbound⟩
    exact (not_lt_of_ge (hmax hmember)) ht'.1
  subst s
  exact ⟨e,hsP,heI.1,hse⟩

end PeriodicAcoustic
