import PeriodicAcoustic.Class50TiltedReference

/-! Two pairs of central Fourier rows, one in each separated factor. -/

noncomputable section

open MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class51

open Class49 Class50
attribute [local instance] circleHaarMeasureSpace

private theorem pair_mass (a b : ℂ) :
    ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  linarith only [parallelogram_law_with_norm ℂ (x := a) (y := b), sq_nonneg ‖a-b‖]

private theorem central_pair_mass (a b c d : ℂ) (h : a+b+c+d = 0) :
    ‖a+b‖^2+‖c+d‖^2+‖a+c‖^2+‖b+d‖^2 ≤
      2*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have hab : c+d = -(a+b) := by linear_combination h
  have hac : b+d = -(a+c) := by linear_combination h
  have hs : (a+b)+(a+c) = a-d := by linear_combination h
  have hd : (a+b)-(a+c) = b-c := by ring
  have hp := parallelogram_law_with_norm ℂ (x := a+b) (y := a+c)
  rw [hs,hd] at hp
  rw [hab,hac,norm_neg,norm_neg]
  have h1 := pair_mass a (-d)
  have h2 := pair_mass b (-c)
  rw [← sub_eq_add_neg,norm_neg] at h1 h2
  linarith only [hp,h1,h2]

private def xShift : Index := g 0 1 0

private abbrev xMember (n : Index) : Prop := n 1 = 0 ∨ n 1 = -1

private abbrev zRep (n : Index) : Prop := n 0 = 1 ∧ n 2 = 0

private abbrev zMember (n : Index) : Prop :=
  zRep n ∨ (n 0 = -1 ∧ n 2 = -1)

private def masked {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (a : ι → ℝ) (n : ι) : ℝ := if p n then a n else 0

private theorem masked_summable {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (a : ι → ℝ) (h : Summable a) (ha : ∀ n, 0 ≤ a n) :
    Summable (masked p a) :=
  Summable.of_nonneg_of_le (fun n => by simp only [masked]; split <;> simp [ha])
    (fun n => by simp only [masked]; split <;> simp [ha]) h

private theorem masked_partition {ι : Type*} (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] (a : ι → ℝ) (h : Summable a)
    (ha : ∀ n, 0 ≤ a n) :
    ∑' n, masked p a n =
      (∑' n, masked (fun n => p n ∧ q n) a n) +
      (∑' n, masked (fun n => p n ∧ ¬q n) a n) := by
  rw [← (masked_summable _ a h ha).tsum_add (masked_summable _ a h ha)]
  congr 1
  funext n
  by_cases hp : p n <;> by_cases hq : q n <;> simp [masked,hp,hq]

private def rowMass (f : Index → ℂ) (n : Index) : ℝ := ‖f n‖^2

private def pairTerm (f : Index → ℂ) (s : Index) (n : Index) : ℝ :=
  ‖f n+f (n-s)‖^2

private theorem pairTerm_summable (f : Index → ℂ) (s : Index)
    (h : Summable (rowMass f)) : Summable (pairTerm f s) := by
  let e : Index ≃ Index := Equiv.addRight (-s)
  have hs : Summable (fun n => rowMass f (n-s)) := by
    simpa [e, Function.comp_def, sub_eq_add_neg] using e.summable_iff.mpr h
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => pair_mass _ _)
  simpa only [rowMass,Pi.add_apply] using (h.add hs).mul_left (2 : ℝ)

private theorem paired_mask_bound (f : Index → ℂ) (s : Index)
    (p : Index → Prop) [DecidablePred p] (h : Summable (rowMass f)) :
    (∑' n, masked p (pairTerm f s) n) ≤
      2*((∑' n, masked p (rowMass f) n) +
        (∑' n, masked (fun n => p (n+s)) (rowMass f) n)) := by
  let e : Index ≃ Index := Equiv.addRight (-s)
  let R := masked p (rowMass f)
  let S := masked (fun n => p (n+s)) (rowMass f)
  have hR : Summable R := masked_summable _ _ h (fun _ => sq_nonneg _)
  have hS : Summable S := masked_summable _ _ h (fun _ => sq_nonneg _)
  have hSe : Summable (S ∘ e) := e.summable_iff.mpr hS
  have hB : Summable (fun n => 2*(R n+(S ∘ e) n)) := (hR.add hSe).mul_left _
  calc
    (∑' n, masked p (pairTerm f s) n) ≤ ∑' n, 2*(R n+(S ∘ e) n) := by
      refine (masked_summable _ _ (pairTerm_summable f s h) (fun _ => sq_nonneg _)).tsum_le_tsum
        (fun n => ?_) hB
      by_cases hn : p n
      · simpa [masked,R,S,e,hn,sub_eq_add_neg,rowMass,pairTerm] using pair_mass (f n) (f (n-s))
      · simp [masked,R,S,e,hn]
    _ = _ := by
      change (∑' n, 2*(R n+(S ∘ e) n)) = 2*((∑' n, R n)+(∑' n, S n))
      have hReindex : (∑' n, (S ∘ e) n) = ∑' n, S n := e.tsum_eq S
      rw [tsum_mul_left, hR.tsum_add hSe, hReindex]

private def a : Index := g 1 0 0
private def b : Index := g 1 (-1) 0
private def c : Index := g (-1) 0 (-1)
private def d : Index := g (-1) (-1) (-1)

private theorem central_x_set (n : Index) :
    n 1 = 0 ∧ zMember n ↔ n = a ∨ n = c := by
  constructor
  · rintro ⟨hx, ⟨ht,hz⟩ | ⟨ht,hz⟩⟩
    · left; ext j; fin_cases j <;> simp [a,g,hx,ht,hz]
    · right; ext j; fin_cases j <;> simp [c,g,hx,ht,hz]
  · rintro (rfl | rfl) <;> decide

private theorem central_z_set (n : Index) :
    zRep n ∧ xMember n ↔ n = a ∨ n = b := by
  constructor
  · rintro ⟨⟨ht,hz⟩, hx | hx⟩
    · left; ext j; fin_cases j <;> simp [a,g,hx,ht,hz]
    · right; ext j; fin_cases j <;> simp [b,g,hx,ht,hz]
  · rintro (rfl | rfl) <;> decide

private theorem central_set (n : Index) :
    xMember n ∧ zMember n ↔ n = a ∨ n = b ∨ n = c ∨ n = d := by
  constructor
  · rintro ⟨hx | hx, ⟨ht,hz⟩ | ⟨ht,hz⟩⟩
    · left; ext j; fin_cases j <;> simp [a,g,hx,ht,hz]
    · right; right; left; ext j; fin_cases j <;> simp [c,g,hx,ht,hz]
    · right; left; ext j; fin_cases j <;> simp [b,g,hx,ht,hz]
    · right; right; right; ext j; fin_cases j <;> simp [d,g,hx,ht,hz]
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private theorem a_x : a-xShift = b := by ext j; fin_cases j <;> norm_num [a,b,xShift,g,Pi.sub_apply]
private theorem c_x : c-xShift = d := by ext j; fin_cases j <;> norm_num [c,d,xShift,g,Pi.sub_apply]
private theorem a_z : a-tiltedShift = c := by ext j; fin_cases j <;> norm_num [a,c,tiltedShift,g,Pi.sub_apply]
private theorem b_z : b-tiltedShift = d := by ext j; fin_cases j <;> norm_num [b,d,tiltedShift,g,Pi.sub_apply]

private theorem central_x_sum (f : Index → ℂ) :
    (∑' n, masked (fun n => n 1 = 0 ∧ zMember n) (pairTerm f xShift) n) =
      ‖f a+f b‖^2+‖f c+f d‖^2 := by
  classical
  rw [tsum_eq_sum (s := {a,c}) (fun n hn => by
    have h : ¬(n 1 = 0 ∧ zMember n) := fun h => hn (by simpa using (central_x_set n).mp h)
    simp only [masked,h,ite_false])]
  have hne : a ≠ c := by decide
  simp [Finset.sum_pair hne,masked,central_x_set,hne,Ne.symm hne,pairTerm,a_x,c_x]

private theorem central_z_sum (f : Index → ℂ) :
    (∑' n, masked (fun n => zRep n ∧ xMember n) (pairTerm f tiltedShift) n) =
      ‖f a+f c‖^2+‖f b+f d‖^2 := by
  classical
  rw [tsum_eq_sum (s := {a,b}) (fun n hn => by
    have h : ¬(zRep n ∧ xMember n) := fun h => hn (by simpa using (central_z_set n).mp h)
    simp only [masked,h,ite_false])]
  have hne : a ≠ b := by decide
  simp [Finset.sum_pair hne,masked,central_z_set,hne,Ne.symm hne,pairTerm,a_z,b_z]

private theorem central_mass_sum (f : Index → ℂ) :
    (∑' n, masked (fun n => xMember n ∧ zMember n) (rowMass f) n) =
      ‖f a‖^2+‖f b‖^2+‖f c‖^2+‖f d‖^2 := by
  classical
  rw [tsum_eq_sum (s := {a,b,c,d}) (fun n hn => by
    have h : ¬(xMember n ∧ zMember n) := fun h => hn (by simpa using (central_set n).mp h)
    simp only [masked,h,ite_false])]
  have hab : a ≠ b := by decide
  have hac : a ≠ c := by decide
  have had : a ≠ d := by decide
  have hbc : b ≠ c := by decide
  have hbd : b ≠ d := by decide
  have hcd : c ≠ d := by decide
  simp [masked,central_set,hab,hac,had,hbc,hbd,hcd,rowMass,add_assoc]

/-- For the two central bonds in the separated comparison, the sum of their
squared observations is at most twice the mass once the common scalar
observation on the four central modes vanishes. -/
theorem jointCentralPairPenalty_le (f : Index → ℂ) (hf : Summable (fun n => ‖f n‖^2))
    (hObs : f (g 1 0 0)+f (g 1 (-1) 0)+f (g (-1) 0 (-1))+f (g (-1) (-1) (-1)) = 0) :
    (∑' n : Index, if n 1 = 0 then ‖f n+f (n-g 0 1 0)‖^2 else 0) +
      (∑' n : Index, if n 0 = 1 ∧ n 2 = 0 then ‖f n+f (n-tiltedShift)‖^2 else 0) ≤
      2*(∑' n : Index, ‖f n‖^2) := by
  classical
  let p (n : Index) := n 1 = 0 ∧ ¬zMember n
  let q (n : Index) := zRep n ∧ ¬xMember n
  let r (n : Index) := xMember n ∧ zMember n
  have hpShift (n : Index) : p (n+xShift) ↔ n 1 = -1 ∧ ¬zMember n := by
    change (n 1+1=0 ∧ ¬((n 0+0=1 ∧ n 2+0=0) ∨ (n 0+0= -1 ∧ n 2+0= -1))) ↔ _
    simp only [add_zero]
    omega
  have hqShift (n : Index) : q (n+tiltedShift) ↔
      (n 0 = -1 ∧ n 2 = -1) ∧ ¬xMember n := by
    change ((n 0+2=1 ∧ n 2+1=0) ∧ ¬(n 1+0=0 ∨ n 1+0= -1)) ↔ _
    simp only [add_zero]
    omega
  change ((∑' n, masked (fun n => n 1 = 0) (pairTerm f xShift) n) +
    (∑' n, masked zRep (pairTerm f tiltedShift) n)) ≤ 2*(∑' n, rowMass f n)
  rw [masked_partition _ zMember _ (pairTerm_summable f xShift hf) (fun _ => sq_nonneg _),
    masked_partition _ xMember _ (pairTerm_summable f tiltedShift hf) (fun _ => sq_nonneg _),
    central_x_sum, central_z_sum]
  have hx := paired_mask_bound f xShift p hf
  have hz := paired_mask_bound f tiltedShift q hf
  have hC := central_pair_mass (f a) (f b) (f c) (f d) hObs
  rw [← central_mass_sum] at hC
  let M₁ := masked p (rowMass f)
  let M₂ := masked (fun n => p (n+xShift)) (rowMass f)
  let M₃ := masked q (rowMass f)
  let M₄ := masked (fun n => q (n+tiltedShift)) (rowMass f)
  let M₅ := masked r (rowMass f)
  let M := M₁+M₂+M₃+M₄+M₅
  have summ (s : Index → Prop) [DecidablePred s] : Summable (masked s (rowMass f)) :=
    masked_summable _ _ hf (fun _ => sq_nonneg _)
  have h₁ : Summable M₁ := summ p
  have h₂ : Summable M₂ := summ _
  have h₃ : Summable M₃ := summ q
  have h₄ : Summable M₄ := summ _
  have h₅ : Summable M₅ := summ r
  have hM : Summable M := (((h₁.add h₂).add h₃).add h₄).add h₅
  have hsum : (∑' n, M n) ≤ ∑' n, rowMass f n := by
    refine hM.tsum_le_tsum (fun n => ?_) hf
    change masked p (rowMass f) n + masked (fun n => p (n+xShift)) (rowMass f) n +
      masked q (rowMass f) n + masked (fun n => q (n+tiltedShift)) (rowMass f) n +
      masked r (rowMass f) n ≤ rowMass f n
    simp only [masked,hpShift,hqShift,p,q,r]
    by_cases hX : xMember n <;> by_cases hZ : zMember n
    · simp [hX,hZ]
    · rcases hX with h0 | h1
      · simp [h0,hZ,show xMember n from Or.inl h0]
      · simp [h1,hZ,show xMember n from Or.inr h1]
    · rcases hZ with hP | hQ
      · simp [hX,zRep,hP.1,hP.2]
      · have hn : ¬zRep n := by
          intro h
          omega
        simp [hX,hQ,hn]
    · have h0 : n 1 ≠ 0 := fun h => hX (Or.inl h)
      have h1 : n 1 ≠ -1 := fun h => hX (Or.inr h)
      have hP : ¬zRep n := fun h => hZ (Or.inl h)
      have hQ : ¬(n 0 = -1 ∧ n 2 = -1) := fun h => hZ (Or.inr h)
      simp [h0,h1,hP,hQ,hX,rowMass]
  simp only [M,Pi.add_apply] at hsum
  rw [(((h₁.add h₂).add h₃).add h₄).tsum_add h₅,
    ((h₁.add h₂).add h₃).tsum_add h₄, (h₁.add h₂).tsum_add h₃,
    h₁.tsum_add h₂] at hsum
  dsimp only [M₁,M₂,M₃,M₄,M₅,p,q,r] at hsum
  dsimp only [p] at hx
  dsimp only [q] at hz
  linarith only [hx,hz,hC,hsum]

end PeriodicAcoustic.Class51
