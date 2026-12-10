import PeriodicAcoustic.Class39RepetitionTrigTensor
import PeriodicAcoustic.Class39TransverseCoordinatePeriodBreaking

/-! A slow two-fundamental correction retains the native finite Fourier
representation of the period-breaking repeated example. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class39

open Class43

theorem HasFiniteCharacterExpansion.add {d : Type*} [Fintype d] {f g : UnitAddTorus d → ℂ}
    (hf : HasFiniteCharacterExpansion f) (hg : HasFiniteCharacterExpansion g) :
    HasFiniteCharacterExpansion (fun x => f x + g x) := by
  classical
  obtain ⟨S,a,hS⟩ := hf
  obtain ⟨T,b,hT⟩ := hg
  let a' (n : d → ℤ) := if n ∈ S then a n else 0
  let b' (n : d → ℤ) := if n ∈ T then b n else 0
  refine ⟨S ∪ T,fun n => a' n + b' n,fun x => ?_⟩
  have hs : (∑ n ∈ S ∪ T, a' n * mFourier n x) = f x := by
    rw [hS x,← Finset.sum_subset Finset.subset_union_left (fun n _ hn => by simp [a',hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [a',hn]
  have ht : (∑ n ∈ S ∪ T, b' n * mFourier n x) = g x := by
    rw [hT x,← Finset.sum_subset Finset.subset_union_right (fun n _ hn => by simp [b',hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [b',hn]
  change f x + g x = ∑ n ∈ S ∪ T, (a' n + b' n) * mFourier n x
  simp only [add_mul,Finset.sum_add_distrib,hs,ht]

private theorem finiteCharacterExpansion_character {d : Type*} [Fintype d] (n : d → ℤ) :
    HasFiniteCharacterExpansion (mFourier n) := by
  classical
  exact ⟨{n},fun _ => 1,fun x => by simp⟩

private theorem finiteCharacterExpansion_realCharacter {d : Type*} [Fintype d] (n : d → ℤ) :
    HasFiniteCharacterExpansion (fun x => ((mFourier n x).re : ℂ)) := by
  have h := ((finiteCharacterExpansion_character n).add (finiteCharacterExpansion_character (-n))).const_mul (1/2)
  have he (x : UnitAddTorus d) : ((mFourier n x).re : ℂ) = (1/2) * (mFourier n x + mFourier (-n) x) := by
    rw [Complex.re_eq_add_conj,mFourier_neg]
    ring
  simpa only [he] using h

/-- Both transverse fundamentals are literal finite Fourier terms. -/
theorem finiteCharacterExpansion_transverseFundamentalPerturbation (ε : ℝ) :
    HasFiniteCharacterExpansion (fun x => (transverseFundamentalPerturbation ε x : ℂ)) := by
  have h := ((finiteCharacterExpansion_realCharacter (transverseFundamentalMode 0)).add
    (finiteCharacterExpansion_realCharacter (transverseFundamentalMode 1))).const_mul (ε : ℂ)
  simpa only [transverseFundamentalPerturbation,Complex.ofReal_mul,Complex.ofReal_sum,Fin.sum_univ_two,
    Complex.ofReal_add] using h

/-- Adding the explicit slow correction preserves a native finite Fourier
representation for every positive repetition index. -/
theorem exists_trigTensor_periodBreakingRepetition (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGsym : ∀ y i j, G y i j = G y j i)
    (hα : HasFiniteCharacterExpansion (fun x => (α x : ℂ)))
    (hG : ∀ i j, HasFiniteCharacterExpansion (fun y => (G y i j : ℂ)))
    {r : ℕ} (hr : 0 < r) (ε : ℝ) : ∃ T : TrigTensor, T.field =
      stationaryField (α ∘ transverseCoverCell r + transverseFundamentalPerturbation ε) G 0 := by
  let β : Cell → ℝ := α ∘ transverseCoverCell r + transverseFundamentalPerturbation ε
  have hβ : HasFiniteCharacterExpansion (fun x => (β x : ℂ)) := by
    simpa only [β,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using
      (hα.transverseCoverCell hr).add (finiteCharacterExpansion_transverseFundamentalPerturbation ε)
  have hone : transverseCoverCell 1 = (id : Cell → Cell) := by
    funext x i
    fin_cases i <;> simp [transverseCoverCell]
  apply exists_trigTensor_of_finiteCharacterExpansion _ (stationaryField_symmetric β G 0 hGsym)
  intro i j
  simpa only [hone,Function.comp_id] using
    finiteCharacterExpansion_stationaryRepetition β G hβ hG (Nat.zero_lt_succ 0) i j

end PeriodicAcoustic.Class39
