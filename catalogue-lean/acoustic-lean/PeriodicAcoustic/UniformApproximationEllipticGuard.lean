import PeriodicAcoustic.RationalCodeOperations
import PeriodicAcoustic.RationalComplexFourier
import PeriodicAcoustic.UniformApproximationAffineChecker
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Computability.Partrec
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A finite rational grid verifies strict polynomial inequalities on a
compact real algebraic subset of a cube. The error is the sum of coefficient
absolute values times monomial degrees, multiplied by the mesh. -/

open scoped BigOperators
open Set

namespace PeriodicAcoustic.UniformAffineChecker

/-- A monomial stores its coefficient and one variable label per factor. -/
abbrev GridPolynomial (d : ℕ) := List (ℚ × List (Fin d))

namespace GridPolynomial

def eval {d : ℕ} {R : Type*} [_root_.Field R] [CharZero R]
    (P : GridPolynomial d) (x : Fin d → R) : R :=
  (P.map (fun (c, m) => (c : R) * (m.map x).prod)).sum

def slope {d : ℕ} (P : GridPolynomial d) : ℚ :=
  (P.map (fun (c,m) => |c| * m.length)).sum

theorem slope_nonneg {d : ℕ} (P : GridPolynomial d) : 0 ≤ P.slope := by
  induction P with
  | nil => simp [slope]
  | cons m P ih =>
    simp only [slope,List.map_cons,List.sum_cons] at ih ⊢
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ih

theorem eval_ratCast {d : ℕ} (P : GridPolynomial d) (x : Fin d → ℚ) :
    ((P.eval (R := ℚ) x : ℚ) : ℝ) = P.eval (fun i => (x i : ℝ)) := by
  have hProd (m : List (Fin d)) :
      (((m.map x).prod : ℚ) : ℝ) = (m.map (fun i => (x i : ℝ))).prod := by
    induction m with
    | nil => simp
    | cons i m ih => simp only [List.map_cons,List.prod_cons,Rat.cast_mul,ih]
  induction P with
  | nil => simp [eval]
  | cons m P ih => simp only [eval,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,hProd] at ih ⊢
                   rw [ih, Rat.cast_id]

theorem continuous_eval {d : ℕ} (P : GridPolynomial d) :
    Continuous (fun x : Fin d → ℝ => P.eval x) := by
  have hm (m : List (Fin d)) : Continuous (fun x : Fin d → ℝ => (m.map x).prod) := by
    induction m with
    | nil => exact continuous_const
    | cons i m ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (continuous_apply i).mul ih
  induction P with
  | nil => exact continuous_const
  | cons m P ih =>
    simp only [eval,List.map_cons,List.sum_cons] at ih ⊢
    exact (continuous_const.mul (hm _)).add ih

private theorem abs_monomial_le {d : ℕ} (m : List (Fin d)) (x : Fin d → ℝ)
    (hx : ∀ i, |x i| ≤ 1) : |(m.map x).prod| ≤ 1 := by
  induction m with
  | nil => simp
  | cons i m ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    exact mul_le_one₀ (hx i) (abs_nonneg _) ih

private theorem abs_monomial_sub_le {d : ℕ} (m : List (Fin d)) (x y : Fin d → ℝ) (ε : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hxy : ∀ i, |x i-y i| ≤ ε) :
    |(m.map x).prod - (m.map y).prod| ≤ m.length * ε := by
  induction m with
  | nil => simp
  | cons i m ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have heq : x i*(m.map x).prod-y i*(m.map y).prod =
        (x i-y i)*(m.map x).prod+y i*((m.map x).prod-(m.map y).prod) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,add_mul,one_mul]
    have h₁ : |x i-y i| * |(m.map x).prod| ≤ ε :=
      (mul_le_of_le_one_right (abs_nonneg _) (abs_monomial_le m x hx)).trans (hxy i)
    have h₂ : |y i| * |(m.map x).prod-(m.map y).prod| ≤ m.length * ε :=
      (mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans ih
    linarith only [h₁,h₂]

theorem abs_eval_sub_le {d : ℕ} (P : GridPolynomial d) (x y : Fin d → ℝ) (ε : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hxy : ∀ i, |x i-y i| ≤ ε) :
    |P.eval x - P.eval y| ≤ (P.slope : ℝ) * ε := by
  induction P with
  | nil => simp [eval,slope]
  | cons m P ih =>
    simp only [eval,slope,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,
      Rat.cast_natCast] at ih ⊢
    have heq : (m.1 : ℝ)*(m.2.map x).prod+(P.map (fun (c, l) => (c : ℝ)*(l.map x).prod)).sum -
        ((m.1 : ℝ)*(m.2.map y).prod+(P.map (fun (c, l) => (c : ℝ)*(l.map y).prod)).sum) =
        (m.1 : ℝ)*((m.2.map x).prod-(m.2.map y).prod)+(eval P x-eval P y) := by
      simp only [eval]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,add_mul]
    rw [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_monomial_sub_le m.2 x y ε hx hy hxy)
      (abs_nonneg _)) ih

end GridPolynomial

namespace EllipticGrid

/-- Grid points are spaced by 1/(N+1) and include the endpoints. -/
def coordinate (N : ℕ) (p : Fin (2*(N+1)+1)) : ℚ :=
  (p.val : ℚ)/((N : ℚ)+1)-1

def mesh (N : ℕ) : ℚ := 1/((N : ℚ)+1)

theorem mesh_pos (N : ℕ) : 0 < mesh N := by unfold mesh; positivity

theorem abs_coordinate_le (N : ℕ) (p : Fin (2*(N+1)+1)) : |(coordinate N p : ℝ)| ≤ 1 := by
  have hP : (p.val : ℝ) ≤ 2*((N : ℝ)+1) := by exact_mod_cast Nat.le_of_lt_succ p.isLt
  have hN : (0 : ℝ) < N+1 := by positivity
  simp only [coordinate,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one]
  refine abs_le.mpr ⟨?_,?_⟩
  · have := div_nonneg (Nat.cast_nonneg p.val : (0 : ℝ) ≤ p.val) hN.le
    linarith
  · have := (div_le_iff₀ hN).mpr hP
    linarith

theorem exists_close_coordinate (N : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ p : Fin (2*(N+1)+1), |x - (coordinate N p : ℝ)| ≤ (mesh N : ℝ) := by
  have hN : (0 : ℝ) < N+1 := by positivity
  let u := (x+1)*(N+1 : ℝ)
  have hu₀ : 0 ≤ u := mul_nonneg (by linarith [(abs_le.mp hx).1]) hN.le
  have hu₁ : u ≤ 2*(N+1 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hN.le
  let p := ⌊u⌋₊
  have hp₀ : (p : ℝ) ≤ u := Nat.floor_le hu₀
  have hp₁ : u < (p : ℝ)+1 := Nat.lt_floor_add_one u
  have hp : p < 2*(N+1)+1 := by
    apply Nat.lt_succ_of_le
    exact_mod_cast hp₀.trans hu₁
  refine ⟨⟨p,hp⟩,?_⟩
  simp only [coordinate,mesh,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one]
  have hsub : x - ((p : ℝ)/(N+1 : ℝ)-1) = (u-p)/(N+1 : ℝ) := by
    dsimp only [u]
    field_simp
    ring
  rw [hsub,abs_div,abs_of_nonneg hN.le]
  exact (div_le_div_iff_of_pos_right hN).mpr (abs_le.mpr ⟨by linarith,by linarith⟩)

def FitsConstraints {d : ℕ} (C : List (GridPolynomial d)) (x : Fin d → ℝ) : Prop :=
  ∀ Q ∈ C, Q.eval x = 0

/-- Only points within the certified error of the constraints are tested. -/
def Passes {d : ℕ} (P : GridPolynomial d) (C : List (GridPolynomial d)) (N : ℕ) : Prop :=
  ∀ p : Fin d → Fin (2*(N+1)+1),
    (∀ Q ∈ C, |Q.eval (coordinate N ∘ p)| ≤ Q.slope * mesh N) →
    P.slope * mesh N < P.eval (coordinate N ∘ p)

theorem passes_sound {d : ℕ} (P : GridPolynomial d) (C : List (GridPolynomial d)) (N : ℕ)
    (h : Passes P C N) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ 1) (hC : FitsConstraints C x) :
    0 < P.eval x := by
  choose p hp using fun i => exists_close_coordinate N (x i) (hx i)
  let y : Fin d → ℝ := fun i => (coordinate N (p i) : ℝ)
  have hy : ∀ i, |y i| ≤ 1 := fun i => abs_coordinate_le N (p i)
  have hErr (Q : GridPolynomial d) :
      |Q.eval x-Q.eval y| ≤ (Q.slope : ℝ)*(mesh N : ℝ) :=
    Q.abs_eval_sub_le x y (mesh N : ℝ) hx hy hp
  have hY : ∀ Q ∈ C, |Q.eval (coordinate N ∘ p)| ≤ Q.slope * mesh N := by
    intro Q hQ
    have h' := hErr Q
    rw [hC Q hQ,zero_sub,abs_neg] at h'
    have h'' : |((Q.eval (coordinate N ∘ p) : ℚ) : ℝ)| ≤
        (Q.slope : ℝ) * (mesh N : ℝ) := by
      simpa only [GridPolynomial.eval_ratCast,y,Function.comp_apply] using h'
    exact_mod_cast h''
  have hp' : (P.slope : ℝ)*(mesh N : ℝ) < P.eval y := by
    change (P.slope : ℝ)*(mesh N : ℝ) < P.eval (fun i => ((coordinate N ∘ p) i : ℝ))
    rw [← GridPolynomial.eval_ratCast]
    exact_mod_cast h p hY
  linarith only [hp',(abs_le.mp (hErr P)).1]

private theorem sum_abs_eval_continuous {d : ℕ} (C : List (GridPolynomial d)) :
    Continuous (fun x : Fin d → ℝ => (C.map (fun Q => |Q.eval x|)).sum) := by
  induction C with
  | nil => exact continuous_const
  | cons Q C ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Q.continuous_eval.abs.add ih

private theorem bounded_relaxed_sum {d : ℕ} (C : List (GridPolynomial d)) (x : Fin d → ℝ)
    (ε : ℝ) (h : ∀ Q ∈ C, |Q.eval x| ≤ (Q.slope : ℝ)*ε) :
    (C.map (fun Q => |Q.eval x|)).sum ≤ (C.map (fun Q => (Q.slope : ℝ))).sum*ε := by
  induction C with
  | nil => simp
  | cons Q C ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact add_le_add (h Q List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem zero_sum_abs_eval {d : ℕ} (C : List (GridPolynomial d)) (x : Fin d → ℝ)
    (h : (C.map (fun Q => |Q.eval x|)).sum = 0) : FitsConstraints C x := by
  intro Q hQ
  have hnonneg (p : ℝ) (hp : p ∈ C.map (fun Q => |Q.eval x|)) : 0 ≤ p := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact abs_nonneg _
  have hm := List.single_le_sum (x := |Q.eval x|) hnonneg (List.mem_map_of_mem hQ)
  rw [h] at hm
  exact abs_eq_zero.mp (le_antisymm hm (abs_nonneg _))

/-- Strict positivity on the constrained real cube eventually makes the
finite rational guard pass. Compactness supplies the mesh. -/
theorem exists_passes {d : ℕ} (P : GridPolynomial d) (C : List (GridPolynomial d))
    (h : ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ 1) → FitsConstraints C x → 0 < P.eval x) :
    ∃ N, Passes P C N := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  let f (x : Fin d → ℝ) := max (P.eval x) (C.map (fun Q => |Q.eval x|)).sum
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hK' : K.Nonempty := ⟨fun _ => 0,fun _ _ => by norm_num⟩
  have hpos (x : Fin d → ℝ) (hx : x ∈ K) : 0 < f x := by
    have hs : 0 ≤ (C.map (fun Q => |Q.eval x|)).sum := by
      apply List.sum_nonneg
      intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact abs_nonneg _
    rcases hs.eq_or_lt with hzero | hpos
    · have hPx := h x (fun i => abs_le.mpr (hx i (Set.mem_univ i))) (zero_sum_abs_eval C x hzero.symm)
      exact hPx.trans_le (le_max_left _ _)
    · exact hpos.trans_le (le_max_right _ _)
  have hf : Continuous f := P.continuous_eval.max (sum_abs_eval_continuous C)
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hK' hf.continuousOn
  let L : ℝ := max (P.slope : ℝ) (C.map (fun Q => (Q.slope : ℝ))).sum + 1
  have hL : 0 < L := by
    have hP : 0 ≤ (P.slope : ℝ) := Rat.cast_nonneg.mpr P.slope_nonneg
    linarith only [le_max_left (P.slope : ℝ) (C.map (fun Q => (Q.slope : ℝ))).sum,hP]
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (div_pos (hpos x hx) hL)
  refine ⟨N,?_⟩
  intro p hp
  let y : Fin d → ℝ := fun i => (coordinate N (p i) : ℝ)
  have hy : y ∈ K := fun i _ => abs_le.mp (abs_coordinate_le N (p i))
  have hmeshp : 0 < (mesh N : ℝ) := Rat.cast_pos.mpr (mesh_pos N)
  have hm : L*(mesh N : ℝ) < f x := by
    have hNm : (mesh N : ℝ) = 1 / ((N : ℝ)+1) := by simp [mesh]
    rw [hNm,mul_comm]
    exact (lt_div_iff₀ hL).mp hN
  have hq (Q : GridPolynomial d) (hQc : Q ∈ C) :
      |Q.eval y| ≤ (Q.slope : ℝ)*(mesh N : ℝ) := by
    change |Q.eval (fun i => ((coordinate N ∘ p) i : ℝ))| ≤ _
    rw [← GridPolynomial.eval_ratCast]
    exact_mod_cast hp Q hQc
  have hs := (bounded_relaxed_sum C y (mesh N : ℝ) hq).trans_lt
    ((mul_le_mul_of_nonneg_right (by
      unfold L
      linarith only [le_max_right (P.slope : ℝ) (C.map (fun Q => (Q.slope : ℝ))).sum])
      hmeshp.le).trans_lt hm)
  have hxy : f x ≤ f y := hmin hy
  have hP : f x ≤ P.eval y := by
    rcases le_max_iff.mp hxy with h' | h'
    · exact h'
    · exact False.elim (hs.not_ge h')
  have hstrict : (P.slope : ℝ)*(mesh N : ℝ) < P.eval y :=
    (mul_le_mul_of_nonneg_right (by
      unfold L
      linarith only [le_max_left (P.slope : ℝ) (C.map (fun Q => (Q.slope : ℝ))).sum])
      hmeshp.le).trans_lt (hm.trans_le hP)
  change (P.slope : ℝ)*(mesh N : ℝ) < P.eval (fun i => ((coordinate N ∘ p) i : ℝ)) at hstrict
  rw [← GridPolynomial.eval_ratCast] at hstrict
  exact_mod_cast hstrict

end EllipticGrid

/-! The executable variant uses the same rational comparisons on codes.
A finite product of the one-dimensional mesh enumerates every point. -/

open Encodable

abbrev GridPolynomialCode := List (ℕ × List ℕ)

def encodeGridPolynomial {d : ℕ} (P : GridPolynomial d) : GridPolynomialCode :=
  P.map (fun (c,m) => (encode c,m.map Fin.val))

private def gridRatNatCode (n : ℕ) : ℕ := Nat.pair (2*n) 1

private theorem primrec_gridRatNatCode : Primrec gridRatNatCode :=
  Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)

private theorem gridRatNatCode_encode (n : ℕ) : gridRatNatCode n = encode (n : ℚ) := by
  change Nat.pair (encode (n : ℤ)) 1 = _
  rw [← Int.cast_natCast]
  change Nat.pair (encode (n : ℤ)) 1 = Nat.pair (encode ((n : ℤ) : ℚ).num) ((n : ℤ) : ℚ).den
  simp

private def gridRatSum (L : List ℕ) : ℕ := L.foldr ratAddCode (encode (0 : ℚ))

private theorem primrec_gridRatSum : Primrec gridRatSum :=
  Primrec.list_foldr Primrec.id (Primrec.const _)
    (primrec_ratAddCode.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))

private theorem gridRatSum_encode (L : List ℚ) :
    gridRatSum (L.map encode) = encode L.sum := by
  induction L with
  | nil => rfl
  | cons q L ih => simp only [gridRatSum,List.map_cons,List.foldr_cons,List.sum_cons,
      show List.foldr ratAddCode (encode (0 : ℚ)) (L.map encode) = encode L.sum from ih,ratAddCode_encode]

private def gridMonoCode (y m : List ℕ) : ℕ :=
  m.foldr (fun i r => ratMulCode (y.getD i (encode (0 : ℚ))) r) (encode (1 : ℚ))

private theorem primrec_gridMonoCode : Primrec₂ gridMonoCode := by
  have hget : Primrec (fun p : (List ℕ × List ℕ) × ℕ × ℕ => p.1.1.getD p.2.1 (encode (0 : ℚ))) :=
    (Primrec.list_getD _).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.snd (Primrec.const _)
    (primrec_ratMulCode.comp hget (Primrec.snd.comp Primrec.snd)).to₂).to₂

private theorem gridMonoCode_encode {d : ℕ} (x : Fin d → ℚ) (m : List (Fin d)) :
    gridMonoCode (List.ofFn (encode ∘ x)) (m.map Fin.val) = encode (m.map x).prod := by
  induction m with
  | nil => rfl
  | cons i m ih =>
    have hi : (List.ofFn (encode ∘ x)).getD i.val (encode (0 : ℚ)) = encode (x i) := by
      simp [List.getD_eq_getElem?_getD,i.isLt]
    change ratMulCode ((List.ofFn (encode ∘ x)).getD i.val (encode (0 : ℚ)))
      (gridMonoCode (List.ofFn (encode ∘ x)) (m.map Fin.val)) = encode (x i * (m.map x).prod)
    rw [hi,ih,ratMulCode_encode]

def gridEvalCode (P : GridPolynomialCode) (y : List ℕ) : ℕ :=
  gridRatSum (P.map (fun (c,m) => ratMulCode c (gridMonoCode y m)))

theorem primrec_gridEvalCode : Primrec₂ gridEvalCode := by
  let X := GridPolynomialCode × List ℕ
  have h : Primrec (fun p : X × ℕ × List ℕ => ratMulCode p.2.1 (gridMonoCode p.1.2 p.2.2)) :=
    primrec_ratMulCode.comp (Primrec.fst.comp Primrec.snd)
      (primrec_gridMonoCode.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact (primrec_gridRatSum.comp (Primrec.list_map Primrec.fst h.to₂)).to₂

theorem gridEvalCode_encode {d : ℕ} (P : GridPolynomial d) (x : Fin d → ℚ) :
    gridEvalCode (encodeGridPolynomial P) (List.ofFn (encode ∘ x)) = encode (GridPolynomial.eval P x) := by
  have h :
      ((encodeGridPolynomial P).map (fun (c,m) => ratMulCode c (gridMonoCode (List.ofFn (encode ∘ x)) m))) =
      (P.map (fun (c,m) => c * (m.map x).prod)).map encode := by
    simp only [encodeGridPolynomial,List.map_map]
    apply congrArg (fun f => P.map f)
    funext t
    change ratMulCode (encode t.1) (gridMonoCode (List.ofFn (encode ∘ x)) (t.2.map Fin.val)) =
      encode (t.1 * (t.2.map x).prod)
    rw [gridMonoCode_encode,ratMulCode_encode]
  rw [gridEvalCode,h,gridRatSum_encode]
  simp only [GridPolynomial.eval,Rat.cast_id]

private def gridAbsCode (a : ℕ) : ℕ := bif ratLeCode (encode (0 : ℚ)) a then a else ratNegCode a

private theorem primrec_gridAbsCode : Primrec gridAbsCode :=
  Primrec.cond (primrec_ratLeCode.comp (Primrec.const _) Primrec.id) Primrec.id primrec_ratNegCode

private theorem gridAbsCode_encode (a : ℚ) : gridAbsCode (encode a) = encode |a| := by
  unfold gridAbsCode
  rw [ratLeCode_encode]
  by_cases ha : 0 ≤ a
  · simp [ha,abs_of_nonneg ha]
  · simp [ha,ratNegCode_encode,abs_of_neg (lt_of_not_ge ha)]

def gridSlopeCode (P : GridPolynomialCode) : ℕ :=
  gridRatSum (P.map (fun (c,m) => ratMulCode (gridAbsCode c) (gridRatNatCode m.length)))

theorem primrec_gridSlopeCode : Primrec gridSlopeCode := by
  let A := ℕ × List ℕ
  have h : Primrec (fun x : A => ratMulCode (gridAbsCode x.1) (gridRatNatCode x.2.length)) :=
    primrec_ratMulCode.comp (primrec_gridAbsCode.comp Primrec.fst)
      (primrec_gridRatNatCode.comp (Primrec.list_length.comp Primrec.snd))
  exact primrec_gridRatSum.comp (Primrec.list_map Primrec.id (h.comp₂ Primrec₂.right))

theorem gridSlopeCode_encode {d : ℕ} (P : GridPolynomial d) :
    gridSlopeCode (encodeGridPolynomial P) = encode (GridPolynomial.slope P) := by
  have h : ((encodeGridPolynomial P).map (fun (c,m) => ratMulCode (gridAbsCode c) (gridRatNatCode m.length))) =
      (P.map (fun (c,m) => |c| * m.length)).map encode := by
    simp only [encodeGridPolynomial,List.map_map,Function.comp_def,gridAbsCode_encode,
      List.length_map,gridRatNatCode_encode,ratMulCode_encode]
  rw [gridSlopeCode,h,gridRatSum_encode,GridPolynomial.slope]

private def gridSelections (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d+1 => (gridSelections m d).flatMap (fun p => (List.range m).map (fun j => j::p))

private theorem primrec_gridSelections : Primrec₂ gridSelections := by
  have hstep : Primrec₂ (fun (m : ℕ) (p : List ℕ) => (List.range m).map (fun j => j::p)) :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec.list_cons.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))).to₂
  have hnext : Primrec₂ (fun (m : ℕ) (x : ℕ × List (List ℕ)) =>
      x.2.flatMap (fun p => (List.range m).map (fun j => j::p))) :=
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (hstep.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact (Primrec.nat_rec (Primrec.const _) hnext).of_eq (by
    intro m d
    induction d with
    | zero => rfl
    | succ d ih =>
      simpa only [gridSelections] using
        (congrArg (fun P : List (List ℕ) => P.flatMap (fun p => (List.range m).map (fun j => j::p))) ih))

private theorem mem_gridSelections_iff (m d : ℕ) (L : List ℕ) :
    L ∈ gridSelections m d ↔ L.length = d ∧ ∀ j ∈ L, j < m := by
  induction d generalizing L with
  | zero => cases L <;> simp [gridSelections]
  | succ d ih =>
    cases L with
    | nil => simp [gridSelections]
    | cons j L =>
      simp only [gridSelections,List.mem_flatMap,List.mem_map,List.mem_range,List.cons.injEq,
        List.length_cons,Nat.add_right_cancel_iff,List.mem_cons]
      constructor
      · rintro ⟨p,hp,k,hk,hkj,hTail⟩
        have hL := (ih L).mp (hTail ▸ hp)
        refine ⟨hL.1,?_⟩
        intro a ha
        rcases ha with rfl | ha
        · exact hkj ▸ hk
        · exact hL.2 a ha
      · rintro ⟨hL,h⟩
        exact ⟨L,(ih L).mpr ⟨hL,fun a ha => h a (Or.inr ha)⟩,j,h j (Or.inl rfl),rfl,rfl⟩

private theorem gridSelections_to_exists_ofFn (m d : ℕ) (L : List ℕ)
    (h : L ∈ gridSelections m d) :
    ∃ p : Fin d → Fin m, L = List.ofFn (Fin.val ∘ p) := by
  obtain ⟨hL,h⟩ := (mem_gridSelections_iff m d L).mp h
  let p (i : Fin d) : Fin m := ⟨L[i.val]'(by simpa only [hL] using i.isLt),
      h _ (List.getElem_mem _)⟩
  exact ⟨p,List.ext_getElem (by simp [hL]) (by intro i h₁ h₂; simp [p])⟩

private def gridMeshCode (N : ℕ) : ℕ := ratDivCode (encode (1 : ℚ)) (gridRatNatCode (N+1))

private theorem primrec_gridMeshCode : Primrec gridMeshCode :=
  primrec_ratDivCode.comp (Primrec.const _) (primrec_gridRatNatCode.comp Primrec.succ)

private theorem gridMeshCode_encode (N : ℕ) : gridMeshCode N = encode (EllipticGrid.mesh N) := by
  simp only [gridMeshCode,gridRatNatCode_encode,ratDivCode_encode,Nat.cast_add,Nat.cast_one,EllipticGrid.mesh]

private def gridCoordinateCode (N n : ℕ) : ℕ :=
  ratSubCode (ratDivCode (gridRatNatCode n) (gridRatNatCode (N+1))) (encode (1 : ℚ))

private theorem primrec_gridCoordinateCode : Primrec₂ gridCoordinateCode :=
  (primrec_ratSubCode.comp (primrec_ratDivCode.comp (primrec_gridRatNatCode.comp Primrec.snd)
    (primrec_gridRatNatCode.comp (Primrec.succ.comp Primrec.fst))) (Primrec.const _)).to₂

private theorem gridCoordinateCode_encode (N : ℕ) (n : Fin (2*(N+1)+1)) :
    gridCoordinateCode N n.val = encode (EllipticGrid.coordinate N n) := by
  simp only [gridCoordinateCode,gridRatNatCode_encode,ratDivCode_encode,ratSubCode_encode,
    Nat.cast_add,Nat.cast_one,EllipticGrid.coordinate]

abbrev GridLocalTestInput := GridPolynomialCode × List GridPolynomialCode × ℕ × List ℕ

private def gridConstraintCode (ε : ℕ) (y : List ℕ) (Q : GridPolynomialCode) : Bool :=
  ratLeCode (gridAbsCode (gridEvalCode Q y)) (ratMulCode (gridSlopeCode Q) ε)

private theorem primrec_gridConstraintCode :
    Primrec (fun x : (ℕ × List ℕ) × GridPolynomialCode => gridConstraintCode x.1.1 x.1.2 x.2) :=
  primrec_ratLeCode.comp
    (primrec_gridAbsCode.comp (primrec_gridEvalCode.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
    (primrec_ratMulCode.comp (primrec_gridSlopeCode.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))

private def gridLocalTestCode (x : GridLocalTestInput) : Bool :=
  let ε := gridMeshCode x.2.2.1
  let y := x.2.2.2.map (gridCoordinateCode x.2.2.1)
  !(x.2.1.all (gridConstraintCode ε y)) || ratLtCode (ratMulCode (gridSlopeCode x.1) ε) (gridEvalCode x.1 y)

private theorem primrec_gridLocalTestCode : Primrec gridLocalTestCode := by
  let X := GridLocalTestInput
  have hN : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hε := primrec_gridMeshCode.comp hN
  have hy : Primrec (fun x : X => x.2.2.2.map (gridCoordinateCode x.2.2.1)) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (primrec_gridCoordinateCode.comp₂ (hN.comp₂ Primrec₂.left) Primrec₂.right)
  have ha := Primrec.list_foldr (Primrec.fst.comp Primrec.snd) (Primrec.const true)
    ((Primrec.and.comp (primrec_gridConstraintCode.comp
      ((hε.pair hy).comp Primrec.fst |>.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂)
  have ha' : Primrec (fun x : X => x.2.1.all
      (gridConstraintCode (gridMeshCode x.2.2.1) (x.2.2.2.map (gridCoordinateCode x.2.2.1)))) :=
    ha.of_eq fun x => by induction x.2.1 <;> simp_all
  exact Primrec.or.comp (Primrec.not.comp ha') (primrec_ratLtCode.comp
    (primrec_ratMulCode.comp (primrec_gridSlopeCode.comp Primrec.fst) hε)
    (primrec_gridEvalCode.comp Primrec.fst hy))

private theorem gridLocalTestCode_encode {d : ℕ} (P : GridPolynomial d)
    (C : List (GridPolynomial d)) (N : ℕ) (p : Fin d → Fin (2*(N+1)+1)) :
    gridLocalTestCode (encodeGridPolynomial P,C.map encodeGridPolynomial,N,List.ofFn (Fin.val ∘ p)) = true ↔
    (∀ Q ∈ C, |GridPolynomial.eval Q (EllipticGrid.coordinate N ∘ p)| ≤ GridPolynomial.slope Q * EllipticGrid.mesh N) →
        GridPolynomial.slope P * EllipticGrid.mesh N < GridPolynomial.eval P (EllipticGrid.coordinate N ∘ p) := by
  have hy :
      (List.ofFn (Fin.val ∘ p)).map (gridCoordinateCode N) =
        List.ofFn (encode ∘ EllipticGrid.coordinate N ∘ p) := by
    simp only [List.map_ofFn,Function.comp_def,gridCoordinateCode_encode]
  change (!((C.map encodeGridPolynomial).all (gridConstraintCode (gridMeshCode N)
    ((List.ofFn (Fin.val ∘ p)).map (gridCoordinateCode N)))) ||
    ratLtCode (ratMulCode (gridSlopeCode (encodeGridPolynomial P)) (gridMeshCode N))
    (gridEvalCode (encodeGridPolynomial P) ((List.ofFn (Fin.val ∘ p)).map (gridCoordinateCode N)))) =
    true ↔ _
  rw [hy]
  let y := EllipticGrid.coordinate N ∘ p
  change (!((C.map encodeGridPolynomial).all (gridConstraintCode (gridMeshCode N) (List.ofFn (encode ∘ y)))) ||
    ratLtCode (ratMulCode (gridSlopeCode (encodeGridPolynomial P)) (gridMeshCode N))
    (gridEvalCode (encodeGridPolynomial P) (List.ofFn (encode ∘ y)))) = true ↔ _
  have ha : (C.map encodeGridPolynomial).all (gridConstraintCode (gridMeshCode N) (List.ofFn (encode ∘ y))) =
      C.all (fun Q => decide (|GridPolynomial.eval Q y| ≤ GridPolynomial.slope Q * EllipticGrid.mesh N)) := by
    simp only [List.all_map]
    apply congrArg C.all
    funext Q
    change gridConstraintCode (gridMeshCode N) (List.ofFn (encode ∘ y)) (encodeGridPolynomial Q) = _
    simp only [gridConstraintCode,gridEvalCode_encode,gridSlopeCode_encode,gridMeshCode_encode,
      gridAbsCode_encode,ratMulCode_encode,ratLeCode_encode]
  rw [ha,gridEvalCode_encode,gridSlopeCode_encode,gridMeshCode_encode,ratMulCode_encode,ratLtCode_encode]
  change (!C.all (fun Q => decide (|GridPolynomial.eval Q y| ≤ GridPolynomial.slope Q * EllipticGrid.mesh N)) ||
    decide (GridPolynomial.slope P * EllipticGrid.mesh N < GridPolynomial.eval P y)) = true ↔ _
  simp only [Bool.or_eq_true,Bool.not_eq_true_eq_eq_false,← Bool.eq_false_eq_not_eq_true,
    List.all_eq_true,decide_eq_true_eq]
  tauto

/-- Machine-checkable constrained positivity with a dimension, an objective,
the equality constraints and a mesh index. -/
def gridPositivityCode (x : ℕ × GridPolynomialCode × List GridPolynomialCode × ℕ) : Bool :=
  (gridSelections (2*(x.2.2.2+1)+1) x.1).all
    (fun p => gridLocalTestCode (x.2.1,x.2.2.1,x.2.2.2,p))

theorem primrec_gridPositivityCode : Primrec gridPositivityCode := by
  let X := ℕ × GridPolynomialCode × List GridPolynomialCode × ℕ
  have hN : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hm := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hN))
  have hL := primrec_gridSelections.comp hm Primrec.fst
  have ht : Primrec₂ (fun (x : X) (p : List ℕ) => gridLocalTestCode (x.2.1,x.2.2.1,x.2.2.2,p)) := by
    have hP : Primrec (fun p : X × List ℕ => p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hC : Primrec (fun p : X × List ℕ => p.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact (primrec_gridLocalTestCode.comp
      (hP.pair (hC.pair ((hN.comp Primrec.fst).pair Primrec.snd)))).to₂
  have hs : Primrec₂ (fun (x : X) (b : List ℕ × Bool) =>
      gridLocalTestCode (x.2.1,x.2.2.1,x.2.2.2,b.1) && b.2) :=
    (Primrec.and.comp (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h := Primrec.list_foldr hL (Primrec.const true) hs
  exact h.of_eq fun x => by
    unfold gridPositivityCode
    generalize gridSelections (2*(x.2.2.2+1)+1) x.1 = L
    induction L <;> simp_all

theorem gridPositivityCode_encode {d : ℕ} (P : GridPolynomial d) (C : List (GridPolynomial d))
    (N : ℕ) : gridPositivityCode (d,encodeGridPolynomial P,C.map encodeGridPolynomial,N) = true ↔
    EllipticGrid.Passes P C N := by
  simp only [gridPositivityCode,List.all_eq_true]
  constructor
  · intro h p
    apply (gridLocalTestCode_encode P C N p).mp
    refine h _ ((mem_gridSelections_iff _ _ _).mpr ⟨by simp,?_⟩)
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact (p i).isLt
  · intro h p hp
    obtain ⟨q,rfl⟩ := gridSelections_to_exists_ofFn _ _ _ hp
    exact (gridLocalTestCode_encode P C N q).mpr (h q)


namespace GridPolynomial

def constant {d : ℕ} (c : ℚ) : GridPolynomial d := [(c,[])]

def coordinateVariable {d : ℕ} (i : Fin d) : GridPolynomial d := [(1,[i])]

def scale {d : ℕ} (c : ℚ) (P : GridPolynomial d) : GridPolynomial d :=
  P.map (fun (a,m) => (c*a,m))

def mul {d : ℕ} (P Q : GridPolynomial d) : GridPolynomial d :=
  P.flatMap (fun (a,m) => Q.map (fun (b,n) => (a*b,m++n)))

@[simp] private theorem eval_constant {d : ℕ} (c : ℚ) (x : Fin d → ℝ) :
    eval (constant c) x = (c : ℝ) := by simp [eval,constant]

@[simp] private theorem eval_variable {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    eval (coordinateVariable i) x = x i := by simp [eval,coordinateVariable]

@[simp] private theorem eval_append {d : ℕ} (P Q : GridPolynomial d) (x : Fin d → ℝ) :
    eval (P++Q) x = eval P x + eval Q x := by simp [eval]

@[simp] private theorem eval_scale {d : ℕ} (c : ℚ) (P : GridPolynomial d) (x : Fin d → ℝ) :
    eval (scale c P) x = (c : ℝ) * eval P x := by
  induction P with
  | nil => simp [eval,scale]
  | cons t P ih =>
    simp only [eval,scale,List.map_cons,List.sum_cons,Rat.cast_mul,mul_add] at ih ⊢
    rw [ih,mul_assoc]

@[simp] private theorem eval_mul {d : ℕ} (P Q : GridPolynomial d) (x : Fin d → ℝ) :
    eval (mul P Q) x = eval P x * eval Q x := by
  have h (a : ℚ) (m : List (Fin d)) :
      eval (Q.map (fun (b,n) => (a*b,m++n))) x = ((a : ℝ)*(m.map x).prod)*eval Q x := by
    induction Q with
    | nil => simp [eval]
    | cons t Q ih =>
      simp only [eval,List.map_cons,List.sum_cons,List.map_append,List.prod_append,Rat.cast_mul,mul_add] at ih ⊢
      rw [ih]
      ring
  induction P with
  | nil => simp [eval,mul]
  | cons t P ih =>
    change eval ((Q.map (fun (b,n) => (t.1*b,t.2++n))) ++ mul P Q) x =
      ((t.1 : ℝ)*(t.2.map x).prod + eval P x) * eval Q x
    rw [eval_append,h,ih,add_mul]

private theorem eval_flatMap {d : ℕ} {T : Type*} (L : List T)
    (p : T → GridPolynomial d) (x : Fin d → ℝ) :
    eval (L.flatMap p) x = (L.map (fun t => eval (p t) x)).sum := by
  induction L with
  | nil => simp [eval]
  | cons t L ih => simp only [List.flatMap_cons,List.map_cons,List.sum_cons,eval_append,ih]

end GridPolynomial

namespace RationalTensorEllipticGrid

open GridPolynomial UnitAddTorus
open scoped ComplexConjugate

def phaseRe (i : Fin 3) : Fin 9 := ⟨i.val, by omega⟩

def phaseIm (i : Fin 3) : Fin 9 := ⟨3+i.val, by omega⟩

def vectorIx (i : Fin 3) : Fin 9 := ⟨6+i.val, by omega⟩

private def phaseValue (y : Fin 9 → ℝ) (i : Fin 3) : ℂ := ⟨y (phaseRe i), y (phaseIm i)⟩

private def vectorValue (y : Fin 9 → ℝ) (i : Fin 3) : ℝ := y (vectorIx i)

private def circleConstraint (i : Fin 3) : GridPolynomial 9 :=
  [(1,[phaseRe i,phaseRe i]),(1,[phaseIm i,phaseIm i]),(-1,[])]

private def unitVectorConstraint : GridPolynomial 9 :=
  (-1,[]) :: List.ofFn (fun i : Fin 3 => (1,[vectorIx i,vectorIx i]))

/-- The parameter space for the ellipticity check is the product of
three complex unit circles and the real unit sphere in dimension three. -/
def constraints : List (GridPolynomial 9) :=
  unitVectorConstraint :: List.ofFn circleConstraint

private theorem eval_circleConstraint (i : Fin 3) (y : Fin 9 → ℝ) :
    eval (circleConstraint i) y = Complex.normSq (phaseValue y i)-1 := by
  simp [circleConstraint,eval,phaseValue,Complex.normSq_apply]
  ring

private theorem eval_unitVectorConstraint (y : Fin 9 → ℝ) :
    eval unitVectorConstraint y = (∑ i, vectorValue y i ^ 2)-1 := by
  simp only [unitVectorConstraint,eval,List.map_cons,List.sum_cons,List.map_nil,List.prod_nil,
    Rat.cast_neg,Rat.cast_one,mul_one,List.map_ofFn,Function.comp_def,List.prod_cons,List.sum_ofFn]
  simp [vectorValue,pow_two]
  ring

private theorem fits_iff (y : Fin 9 → ℝ) :
    EllipticGrid.FitsConstraints constraints y ↔
      (∀ i, Complex.normSq (phaseValue y i) = 1) ∧ (∑ i, vectorValue y i ^ 2) = 1 := by
  simp only [EllipticGrid.FitsConstraints,constraints,List.mem_cons,List.mem_ofFn]
  constructor
  · intro h
    exact ⟨fun i => sub_eq_zero.mp ((eval_circleConstraint i y).symm.trans (h _ (Or.inr ⟨i,rfl⟩))),
      sub_eq_zero.mp ((eval_unitVectorConstraint y).symm.trans (h _ (Or.inl rfl)))⟩
  · rintro ⟨hc,hv⟩ p (rfl | ⟨i,rfl⟩)
    · rw [eval_unitVectorConstraint,hv,sub_self]
    · rw [eval_circleConstraint,hc,sub_self]

private noncomputable def pack (x : Cell) (v : Fin 3 → ℝ) (i : Fin 9) : ℝ :=
  if h : i.val < 3 then ((AddCircle.toCircle (x ⟨i.val,h⟩) : Circle) : ℂ).re
  else if h' : i.val < 6 then ((AddCircle.toCircle (x ⟨i.val-3,by omega⟩) : Circle) : ℂ).im
  else v ⟨i.val-6,by omega⟩

private theorem phaseValue_pack (x : Cell) (v : Fin 3 → ℝ) (i : Fin 3) :
    phaseValue (pack x v) i = ((AddCircle.toCircle (x i) : Circle) : ℂ) := by
  have hi := i.isLt
  apply Complex.ext
  · simp [phaseValue,pack,phaseRe,hi]
  · have h₀ : ¬3+i.val < 3 := by omega
    have h₁ : 3+i.val < 6 := by omega
    simp [phaseValue,pack,phaseIm,h₀,h₁]

private theorem vectorValue_pack (x : Cell) (v : Fin 3 → ℝ) (i : Fin 3) :
    vectorValue (pack x v) i = v i := by
  have h₀ : ¬6+i.val < 3 := by omega
  have h₁ : ¬6+i.val < 6 := by omega
  simp [vectorValue,pack,vectorIx,h₀,h₁]

private theorem abs_pack_le_one (x : Cell) (v : Fin 3 → ℝ) (hv : (∑ i, v i ^ 2) = 1) :
    ∀ i, |pack x v i| ≤ 1 := by
  intro i
  unfold pack
  split
  · exact (Complex.abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe _))
  · split
    · exact (Complex.abs_im_le_norm _).trans (le_of_eq (Circle.norm_coe _))
    · rename_i h₀ h₁
      let j : Fin 3 := ⟨i.val-6,by omega⟩
      have hs : v j ^ 2 ≤ 1 := by
        rw [← hv]
        exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      change |v j| ≤ 1
      have hnn : 0 ≤ |v j| := abs_nonneg _
      have heq : |v j| ^ 2 = v j ^ 2 := sq_abs _
      nlinarith

private theorem exists_unpack (y : Fin 9 → ℝ)
    (h : EllipticGrid.FitsConstraints constraints y) :
    ∃ x : Cell, (∀ i, phaseValue y i = ((AddCircle.toCircle (x i) : Circle) : ℂ)) ∧
      (∑ i, vectorValue y i ^ 2) = 1 := by
  obtain ⟨hc,hv⟩ := (fits_iff y).mp h
  let z (i : Fin 3) : Circle := ⟨phaseValue y i,mem_sphere_zero_iff_norm.mpr (by
    have hs := hc i
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (phaseValue y i)])⟩
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  refine ⟨fun i => e.symm (z i),fun i => ?_,hv⟩
  have he : AddCircle.toCircle (e.symm (z i)) = z i :=
    (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans (e.apply_symm_apply _)
  exact (congrArg (fun p : Circle => (p : ℂ)) he).symm

private abbrev ComplexPolynomial := GridPolynomial 9 × GridPolynomial 9

private noncomputable def complexEval (p : ComplexPolynomial) (y : Fin 9 → ℝ) : ℂ :=
  ⟨eval p.1 y,eval p.2 y⟩

def complexMul (p q : ComplexPolynomial) : ComplexPolynomial :=
  (mul p.1 q.1 ++ scale (-1) (mul p.2 q.2),mul p.1 q.2 ++ mul p.2 q.1)

def complexConst (z : GaussianRat) : ComplexPolynomial := (constant z.re,constant z.im)

def complexPow (p : ComplexPolynomial) : ℕ → ComplexPolynomial
  | 0 => (constant 1,constant 0)
  | n+1 => complexMul (complexPow p n) p

private theorem complexEval_mul (p q : ComplexPolynomial) (y : Fin 9 → ℝ) :
    complexEval (complexMul p q) y = complexEval p y * complexEval q y := by
  apply Complex.ext
  · simp [complexEval,complexMul,Complex.mul_re,sub_eq_add_neg]
  · simp [complexEval,complexMul,Complex.mul_im]

private theorem complexEval_const (z : GaussianRat) (y : Fin 9 → ℝ) :
    complexEval (complexConst z) y = GaussianRat.toComplex z := by
  simp [complexEval,complexConst,GaussianRat.toComplex_eq]

private theorem complexEval_pow (p : ComplexPolynomial) (n : ℕ) (y : Fin 9 → ℝ) :
    complexEval (complexPow p n) y = complexEval p y ^ n := by
  induction n with
  | zero =>
    apply Complex.ext <;> simp [complexEval,complexPow]
  | succ n ih => rw [complexPow,complexEval_mul,ih,pow_succ]

def phasePower (i : Fin 3) : ℤ → ComplexPolynomial
  | .ofNat n => complexPow (coordinateVariable (phaseRe i),coordinateVariable (phaseIm i)) n
  | .negSucc n => complexPow (coordinateVariable (phaseRe i),scale (-1) (coordinateVariable (phaseIm i))) (n+1)

private theorem fourier_nat_eq_pow (u : UnitAddCircle) (n : ℕ) :
    fourier (n : ℤ) u = ((AddCircle.toCircle u : Circle) : ℂ)^n := by
  rw [fourier_apply,AddCircle.toCircle_zsmul,zpow_natCast,Circle.coe_pow]

private theorem complexEval_phasePower (y : Fin 9 → ℝ) (x : Cell) (i : Fin 3)
    (h : phaseValue y i = ((AddCircle.toCircle (x i) : Circle) : ℂ)) (g : ℤ) :
    complexEval (phasePower i g) y = fourier g (x i) := by
  cases g with
  | ofNat n =>
    rw [phasePower,complexEval_pow]
    change _ = fourier (n : ℤ) (x i)
    rw [fourier_nat_eq_pow,← h]
    simp [complexEval,phaseValue]
  | negSucc n =>
    rw [phasePower,complexEval_pow,show Int.negSucc n = -((n+1 : ℕ) : ℤ) from rfl,
      fourier_neg,fourier_nat_eq_pow,map_pow,← h]
    congr 1
    apply Complex.ext <;> simp [complexEval,phaseValue]

def phasePolynomial (g : Index) : ComplexPolynomial :=
  complexMul (complexMul (phasePower 0 (g 0)) (phasePower 1 (g 1))) (phasePower 2 (g 2))

private theorem complexEval_phasePolynomial (y : Fin 9 → ℝ) (x : Cell)
    (h : ∀ i, phaseValue y i = ((AddCircle.toCircle (x i) : Circle) : ℂ)) (g : Index) :
    complexEval (phasePolynomial g) y = mFourier g x := by
  simp only [phasePolynomial,complexEval_mul,complexEval_phasePower y x _ (h _),
    mFourier,ContinuousMap.coe_mk,Fin.prod_univ_three]

noncomputable def entryPolynomial (A : RationalTrigTensor) (i j : Fin 3) : GridPolynomial 9 :=
  constant (A.background i j) ++
    (canonicalFourierSupport A.frequencies).flatMap (fun g =>
      scale 2 ((complexMul (complexConst (A.amplitude g i j)) (phasePolynomial g)).1))

private theorem eval_entryPolynomial (A : RationalTrigTensor) (y : Fin 9 → ℝ) (x : Cell)
    (h : ∀ i, phaseValue y i = ((AddCircle.toCircle (x i) : Circle) : ℂ)) (i j : Fin 3) :
    eval (entryPolynomial A i j) y = A.toTrig.field x i j := by
  have hterm (g : Index) :
      eval (scale 2 ((complexMul (complexConst (A.amplitude g i j)) (phasePolynomial g)).1)) y =
        2*(GaussianRat.toComplex (A.amplitude g i j)*mFourier g x).re := by
    rw [eval_scale]
    change ((2 : ℚ) : ℝ) * (complexEval (complexMul (complexConst (A.amplitude g i j))
      (phasePolynomial g)) y).re = _
    rw [complexEval_mul,complexEval_const,complexEval_phasePolynomial y x h]
    norm_num
  simp only [entryPolynomial,eval_append,eval_constant,eval_flatMap,hterm,sum_map_canonicalFourierSupport,
    RationalTrigTensor.toTrig,TrigTensor.field]

/-- Polynomial for the quadratic form of the rational tensor minus the
requested floor, evaluated on a unit vector. -/
noncomputable def objective (A : RationalTrigTensor) (a : ℚ) : GridPolynomial 9 :=
  constant (-a) ++ (List.finRange 3).flatMap (fun i =>
    (List.finRange 3).flatMap (fun j =>
      mul (entryPolynomial A i j) (mul (coordinateVariable (vectorIx i)) (coordinateVariable (vectorIx j)))))

private theorem eval_objective (A : RationalTrigTensor) (a : ℚ) (y : Fin 9 → ℝ) (x : Cell)
    (h : ∀ i, phaseValue y i = ((AddCircle.toCircle (x i) : Circle) : ℂ)) :
    eval (objective A a) y =
      (∑ i, ∑ j, A.toTrig.field x i j * (vectorValue y i * vectorValue y j))-(a : ℝ) := by
  simp only [objective,eval_append,eval_constant,eval_flatMap,eval_mul,eval_variable,eval_entryPolynomial A y x h,
    Rat.cast_neg,List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn,vectorValue]
  ring

private theorem realElliptic_of_unitVector (A : Field) (a : ℝ)
    (h : ∀ x (v : Fin 3 → ℝ), (∑ i, v i ^ 2) = 1 →
      a ≤ ∑ i, ∑ j, A x i j*(v i*v j)) : RealElliptic A a := by
  intro x v
  let s : ℝ := ∑ i, v i ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with hs₀ | hspos
  · have hv (i : Fin 3) : v i = 0 := by
      have hi : v i ^ 2 ≤ s :=
        Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have he : v i ^ 2 = 0 := le_antisymm (hi.trans_eq hs₀.symm) (sq_nonneg _)
      nlinarith
    simp [hv]
  · let r := Real.sqrt s
    have hr : 0 < r := Real.sqrt_pos.mpr hspos
    have hrs : r^2 = s := Real.sq_sqrt hs
    let w (i : Fin 3) := v i/r
    have hw : (∑ i, w i ^ 2) = 1 := by
      simp only [w,div_pow,← Finset.sum_div]
      change s / r^2 = 1
      rw [hrs,div_self hspos.ne']
    have h' := mul_le_mul_of_nonneg_right (h x w hw) (sq_nonneg r)
    change a*s ≤ _
    rw [← hrs]
    refine h'.trans_eq ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [w]
    field_simp [hr.ne']

/-- A passing finite grid supplies a physical ellipticity floor. -/
theorem elliptic_of_passes (A : RationalTrigTensor) (a : ℚ) (N : ℕ)
    (h : EllipticGrid.Passes (objective A a) constraints N) : RealElliptic A.toTrig.field (a : ℝ) := by
  apply realElliptic_of_unitVector
  intro x v hv
  let y := pack x v
  have hy := abs_pack_le_one x v hv
  have hC : EllipticGrid.FitsConstraints constraints y := by
    apply (fits_iff y).mpr
    simp only [y,phaseValue_pack,vectorValue_pack,Circle.normSq_coe,hv,and_true,implies_true]
  have hp := EllipticGrid.passes_sound _ _ N h y hy hC
  rw [eval_objective A a y x (phaseValue_pack x v)] at hp
  exact (sub_pos.mp hp).le

/-- Any strictly lower rational floor has a passing grid certificate. -/
theorem exists_passes_of_elliptic (A : RationalTrigTensor) (a : ℚ) {b : ℝ}
    (hab : (a : ℝ) < b) (hB : RealElliptic A.toTrig.field b) :
    ∃ N, EllipticGrid.Passes (objective A a) constraints N := by
  apply EllipticGrid.exists_passes
  intro y _ hy
  obtain ⟨x,hx,hv⟩ := exists_unpack y hy
  rw [eval_objective A a y x hx,sub_pos]
  exact hab.trans_le (by simpa only [hv,mul_one] using hB x (vectorValue y))

/-- The numeric code for a fixed tensor and its requested floor. The
checker consumes only rational polynomial coefficients and a grid index. -/
noncomputable def encodedGuardInput (A : RationalTrigTensor) (a : ℚ) (N : ℕ) :
    ℕ × GridPolynomialCode × List GridPolynomialCode × ℕ :=
  (9,encodeGridPolynomial (objective A a),constraints.map encodeGridPolynomial,N)

theorem elliptic_of_gridPositivityCode (A : RationalTrigTensor) (a : ℚ) (N : ℕ)
    (h : gridPositivityCode (encodedGuardInput A a N) = true) :
    RealElliptic A.toTrig.field (a : ℝ) :=
  elliptic_of_passes A a N ((gridPositivityCode_encode _ _ _).mp h)

theorem exists_gridPositivityCode_of_elliptic (A : RationalTrigTensor) (a : ℚ) {b : ℝ}
    (hab : (a : ℝ) < b) (hB : RealElliptic A.toTrig.field b) :
    ∃ N, gridPositivityCode (encodedGuardInput A a N) = true := by
  obtain ⟨N,hN⟩ := exists_passes_of_elliptic A a hab hB
  exact ⟨N,(gridPositivityCode_encode _ _ _).mpr hN⟩

/-- The reference floor checked on the grid absorbs the entrywise
approximation error on the whole real parameter interval. -/
theorem elliptic_on_interval_of_gridPositivityCode
    (A : ℝ → Field) (B : RationalTrigTensor) (a b δ : ℚ) (l u : ℝ) (N : ℕ)
    (hδ : 0 ≤ δ) (hmargin : a+3*δ ≤ b)
    (hB : gridPositivityCode (encodedGuardInput B b N) = true)
    (hAB : ∀ s ∈ Icc l u, ∀ x i j, |A s x i j - B.toTrig.field x i j| ≤ (δ : ℝ)) :
    ∀ s ∈ Icc l u, RealElliptic (A s) (a : ℝ) := by
  intro s hs x v
  have h := realElliptic_of_pointwise_approximation (A s) B.toTrig.field
    (Rat.cast_nonneg.mpr hδ) (elliptic_of_gridPositivityCode B b N hB) (hAB s hs) x v
  have hab : (a : ℝ) ≤ (b : ℝ)-3*(δ : ℝ) := by
    have h' : (a : ℝ)+3*(δ : ℝ) ≤ b := by exact_mod_cast hmargin
    linarith only [h']
  exact (mul_le_mul_of_nonneg_right hab (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h

/-- A true strict ellipticity margin gives passing reference-floor
certificates for any sufficiently accurate rational approximant. The
two losses account for comparison in both directions. -/
theorem exists_gridPositivityCode_of_pointwise_approximation
    (A : Field) (B : RationalTrigTensor) (a δ : ℚ) {b : ℝ}
    (hδ : 0 ≤ δ) (hmargin : (a : ℝ)+6*(δ : ℝ) < b)
    (hA : RealElliptic A b) (hAB : ∀ x i j, |A x i j-B.toTrig.field x i j| ≤ (δ : ℝ)) :
    ∃ N, gridPositivityCode (encodedGuardInput B (a+3*δ) N) = true := by
  have hB := realElliptic_of_pointwise_approximation B.toTrig.field A (Rat.cast_nonneg.mpr hδ) hA
    (fun x i j => by rw [abs_sub_comm]; exact hAB x i j)
  apply exists_gridPositivityCode_of_elliptic B (a+3*δ) _ hB
  push_cast
  linarith only [hmargin]


/-- Update the constant floor term, then test the reference objective at
the requested floor plus the dimension-three perturbation loss. -/
def approximationFloorGridCode (x : GridPolynomialCode × ℕ × ℕ × ℕ) : Bool :=
  let b := ratAddCode x.2.1 (ratMulCode (encode (3 : ℚ)) x.2.2.1)
  let p := (ratNegCode b,[]) :: x.1.tail
  ratLeCode (encode (0 : ℚ)) x.2.2.1 &&
    gridPositivityCode (9,p,constraints.map encodeGridPolynomial,x.2.2.2)

theorem primrec_approximationFloorGridCode : Primrec approximationFloorGridCode := by
  let X := GridPolynomialCode × ℕ × ℕ × ℕ
  have ha : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hδ : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb := primrec_ratAddCode.comp ha (primrec_ratMulCode.comp (Primrec.const (encode (3 : ℚ))) hδ)
  have htail : Primrec (fun x : X => x.1.tail) := Primrec.list_tail.comp Primrec.fst
  have hp := Primrec.list_cons.comp ((primrec_ratNegCode.comp hb).pair (Primrec.const ([] : List ℕ))) htail
  exact Primrec.and.comp (primrec_ratLeCode.comp (Primrec.const _) hδ)
    (primrec_gridPositivityCode.comp ((Primrec.const 9).pair
      (hp.pair ((Primrec.const (constraints.map encodeGridPolynomial)).pair hN))))

theorem approximationFloorGridCode_encode (B : RationalTrigTensor) (a δ : ℚ) (N : ℕ) :
    approximationFloorGridCode (encodeGridPolynomial (objective B 0),encode a,encode δ,N) = true ↔
      0 ≤ δ ∧ gridPositivityCode (encodedGuardInput B (a+3*δ) N) = true := by
  rw [approximationFloorGridCode,ratMulCode_encode,ratAddCode_encode,ratNegCode_encode,ratLeCode_encode,
    Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem elliptic_on_interval_of_approximationFloorGridCode
    (A : ℝ → Field) (B : RationalTrigTensor) (a δ : ℚ) (l u : ℝ) (N : ℕ)
    (h : approximationFloorGridCode (encodeGridPolynomial (objective B 0),encode a,encode δ,N) = true)
    (hAB : ∀ s ∈ Icc l u, ∀ x i j, |A s x i j - B.toTrig.field x i j| ≤ (δ : ℝ)) :
    ∀ s ∈ Icc l u, RealElliptic (A s) (a : ℝ) := by
  obtain ⟨hδ,hB⟩ := (approximationFloorGridCode_encode B a δ N).mp h
  exact elliptic_on_interval_of_gridPositivityCode A B a _ δ l u N hδ le_rfl hB hAB

theorem exists_approximationFloorGridCode_of_pointwise_approximation
    (A : Field) (B : RationalTrigTensor) (a δ : ℚ) {b : ℝ}
    (hδ : 0 ≤ δ) (hmargin : (a : ℝ)+6*(δ : ℝ) < b)
    (hA : RealElliptic A b) (hAB : ∀ x i j, |A x i j-B.toTrig.field x i j| ≤ (δ : ℝ)) :
    ∃ N, approximationFloorGridCode (encodeGridPolynomial (objective B 0),encode a,encode δ,N) = true := by
  obtain ⟨N,hN⟩ := exists_gridPositivityCode_of_pointwise_approximation A B a δ hδ hmargin hA hAB
  exact ⟨N,(approximationFloorGridCode_encode B a δ N).mpr ⟨hδ,hN⟩⟩

theorem computable_approximationFloorGridCode_from_names
    {P : ℕ → GridPolynomialCode} {δ : ℕ → ℕ}
    (hP : Computable P) (hδ : Computable δ) (a : ℚ) :
    Computable (fun (x : ℕ × ℕ) => approximationFloorGridCode (P x.1,encode a,δ x.1,x.2)) :=
  primrec_approximationFloorGridCode.to_comp.comp ((hP.comp Computable.fst).pair
    ((Computable.const _).pair ((hδ.comp Computable.fst).pair Computable.snd)))


attribute [local instance] circleHaarMeasureSpace

open MeasureTheory

private theorem pointwiseUniformError_of_continuous (A B : Field) {δ : ℝ}
    (hA : ∀ i j, Continuous (fun x => A x i j)) (hB : ∀ i j, Continuous (fun x => B x i j))
    (hAB : EntrywiseUniformError A B δ) :
    ∀ x i j, |A x i j-B x i j| ≤ δ := by
  intro x i j
  let _ : (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
    inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsOpenPosMeasure
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let S : Set Cell := {x | |A x i j-B x i j| ≤ δ}
  have hS : IsClosed S := isClosed_le ((hA i j).sub (hB i j)).abs continuous_const
  have hd : Dense S := (volume : Measure Cell).dense_of_ae (hAB i j)
  change x ∈ S
  rw [← hS.closure_eq,hd.closure_eq]
  exact mem_univ x

/-- A passing code based on a rational reference and endpoint error
arithmetic gives the same positive floor everywhere on the affine interval. -/
theorem affine_elliptic_of_approximationFloorGridCode
    (A C B₀ D₀ : Field) (B : RationalTrigTensor) (a l u t δA δC M : ℚ) (N : ℕ)
    (hAcont : ∀ i j, Continuous (fun x => A x i j))
    (hCcont : ∀ i j, Continuous (fun x => C x i j))
    (hB : B.toTrig.field = affineField B₀ D₀ (t : ℝ))
    (hA : EntrywiseUniformError A B₀ (δA : ℝ))
    (hC : EntrywiseUniformError C D₀ (δC : ℝ))
    (hD : ∀ i j, ∀ᵐ x : Cell ∂volume, |D₀ x i j| ≤ (M : ℝ))
    (hδC : 0 ≤ δC) (hM : 0 ≤ M)
    (h : approximationFloorGridCode (encodeGridPolynomial (objective B 0),encode a,
      affineUniformErrorCode ((encode l,encode u,encode t),encode δA,encode δC,encode M),N) = true) :
    ∀ s ∈ Icc (l : ℝ) (u : ℝ), RealElliptic (affineField A C s) (a : ℝ) := by
  rw [affineUniformErrorCode_encode] at h
  refine elliptic_on_interval_of_approximationFloorGridCode (affineField A C) B a _ l u N h ?_
  intro s hs
  have hErr := affineUniformError_sound A C B₀ D₀ l u t δA δC M hA hC hD hδC hM hs
  rw [← hB] at hErr
  exact pointwiseUniformError_of_continuous _ _ (fun i j =>
    (hAcont i j).add (continuous_const.mul (hCcont i j))) (B.toTrig.field_continuous) hErr

/-- Once the error computed for the whole interval fits within the
strict ellipticity margin at a single included amplitude, the rational
reference admits a passing grid with the requested uniform floor. -/
theorem exists_affine_approximationFloorGridCode
    (A C B₀ D₀ : Field) (B : RationalTrigTensor) (a l u t δA δC M : ℚ) {b s : ℝ}
    (hs : s ∈ Icc (l : ℝ) (u : ℝ))
    (hAcont : ∀ i j, Continuous (fun x => A x i j))
    (hCcont : ∀ i j, Continuous (fun x => C x i j))
    (hB : B.toTrig.field = affineField B₀ D₀ (t : ℝ))
    (hA : EntrywiseUniformError A B₀ (δA : ℝ))
    (hC : EntrywiseUniformError C D₀ (δC : ℝ))
    (hD : ∀ i j, ∀ᵐ x : Cell ∂volume, |D₀ x i j| ≤ (M : ℝ))
    (hδA : 0 ≤ δA) (hδC : 0 ≤ δC) (hM : 0 ≤ M)
    (hmargin : (a : ℝ)+6*(affineUniformError l u t δA δC M : ℚ) < b)
    (hell : RealElliptic (affineField A C s) b) :
    ∃ N, approximationFloorGridCode (encodeGridPolynomial (objective B 0),encode a,
      affineUniformErrorCode ((encode l,encode u,encode t),encode δA,encode δC,encode M),N) = true := by
  simp only [affineUniformErrorCode_encode]
  refine exists_approximationFloorGridCode_of_pointwise_approximation (affineField A C s) B a _ ?_ hmargin hell ?_
  · unfold affineUniformError
    positivity
  · have hErr := affineUniformError_sound A C B₀ D₀ l u t δA δC M hA hC hD hδC hM hs
    rw [← hB] at hErr
    exact pointwiseUniformError_of_continuous _ _ (fun i j =>
      (hAcont i j).add (continuous_const.mul (hCcont i j))) B.toTrig.field_continuous hErr


end RationalTensorEllipticGrid


end PeriodicAcoustic.UniformAffineChecker
