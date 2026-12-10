import PeriodicAcoustic.Class31OpticalAlgebra

/-! Finite Fourier closure for the cleared optical coefficient. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class31

abbrev OpticalCell := UnitAddTorus (Fin 3)
abbrev OpticalFourierTerm := (Fin 3 → ℤ) × ℂ

private def evalTerm (x : OpticalCell) (a : OpticalFourierTerm) : ℂ := a.2*mFourier a.1 x

private def evalTerms (x : OpticalCell) (L : List OpticalFourierTerm) : ℂ :=
  (L.map (evalTerm x)).sum

/-- A real-valued function with an exact finite expansion in torus
characters. Repeated frequencies in the witness list are permitted. -/
def FiniteRealFourier (f : OpticalCell → ℝ) : Prop :=
  ∃ L : List OpticalFourierTerm, ∀ x, (f x : ℂ) = evalTerms x L

namespace FiniteRealFourier

theorem const (c : ℝ) : FiniteRealFourier (fun _ => c) := by
  refine ⟨[(0,(c : ℂ))],fun x => ?_⟩
  simp [evalTerms,evalTerm,mFourier_zero]

theorem add {f g : OpticalCell → ℝ} (hf : FiniteRealFourier f) (hg : FiniteRealFourier g) :
    FiniteRealFourier (fun x => f x+g x) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨K,hK⟩ := hg
  refine ⟨L++K,fun x => ?_⟩
  rw [Complex.ofReal_add,hL,hK]
  simp [evalTerms]

theorem neg {f : OpticalCell → ℝ} (hf : FiniteRealFourier f) :
    FiniteRealFourier (fun x => -f x) := by
  obtain ⟨L,hL⟩ := hf
  refine ⟨L.map (fun a => (a.1,-a.2)),fun x => ?_⟩
  rw [Complex.ofReal_neg,hL]
  clear hL
  induction L with
  | nil => simp [evalTerms]
  | cons a L ih =>
    simp only [List.map_cons,evalTerms,List.sum_cons] at ih ⊢
    rw [neg_add,ih]
    simp [evalTerm]

theorem sub {f g : OpticalCell → ℝ} (hf : FiniteRealFourier f) (hg : FiniteRealFourier g) :
    FiniteRealFourier (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private def mulTerm (a b : OpticalFourierTerm) : OpticalFourierTerm :=
  (a.1+b.1,a.2*b.2)

private theorem eval_mulTerm (x : OpticalCell) (a b : OpticalFourierTerm) :
    evalTerm x (mulTerm a b) = evalTerm x a * evalTerm x b := by
  simp only [evalTerm,mulTerm,mFourier_add]
  ring

private theorem eval_terms_mul_left (x : OpticalCell) (a : OpticalFourierTerm) (L : List OpticalFourierTerm) :
    evalTerms x (L.map (mulTerm a)) = evalTerm x a * evalTerms x L := by
  induction L with
  | nil => simp [evalTerms]
  | cons b L ih =>
    change evalTerm x (mulTerm a b) + evalTerms x (L.map (mulTerm a)) =
      evalTerm x a * (evalTerm x b + evalTerms x L)
    rw [eval_mulTerm,ih,mul_add]

theorem mul {f g : OpticalCell → ℝ} (hf : FiniteRealFourier f) (hg : FiniteRealFourier g) :
    FiniteRealFourier (fun x => f x*g x) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨K,hK⟩ := hg
  refine ⟨L.flatMap (fun a => K.map (mulTerm a)),fun x => ?_⟩
  rw [Complex.ofReal_mul,hL,hK]
  clear hL
  induction L with
  | nil => simp [evalTerms]
  | cons a L ih =>
    rw [List.flatMap_cons]
    change (evalTerm x a+evalTerms x L)*evalTerms x K = _
    simp only [evalTerms,List.map_append,List.sum_append] at ih ⊢
    rw [← show evalTerms x L * evalTerms x K = _ from ih,add_mul]
    congr 1
    exact (eval_terms_mul_left x a K).symm

theorem sq {f : OpticalCell → ℝ} (hf : FiniteRealFourier f) :
    FiniteRealFourier (fun x => (f x)^2) := by
  simpa only [pow_two] using hf.mul hf

theorem cosMode (n : Fin 3 → ℤ) :
    FiniteRealFourier (fun x => (mFourier n x).re) := by
  refine ⟨[(n,(1/2 : ℂ)),(-n,(1/2 : ℂ))],fun x => ?_⟩
  simp only [evalTerms,evalTerm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    mFourier_neg,Complex.re_eq_add_conj]
  ring

theorem sinMode (n : Fin 3 → ℤ) :
    FiniteRealFourier (fun x => (mFourier n x).im) := by
  refine ⟨[(n,-Complex.I/2),(-n,Complex.I/2)],fun x => ?_⟩
  apply Complex.ext
  · simp [evalTerms,evalTerm,mFourier_neg,Complex.mul_re]
    ring
  · simp [evalTerms,evalTerm,mFourier_neg,Complex.mul_im]
    ring

end FiniteRealFourier

open FiniteRealFourier

theorem finiteRealFourier_opticalCosine {z q : OpticalCell → ℝ}
    (hz : FiniteRealFourier z) (hq : FiniteRealFourier q) :
    FiniteRealFourier (fun x => opticalCosine (z x) (q x)) :=
  hz.add (hq.mul ((const 1).sub hz.sq))

theorem finiteRealFourier_opticalRadicand {z q : OpticalCell → ℝ}
    (hz : FiniteRealFourier z) (hq : FiniteRealFourier q) :
    FiniteRealFourier (fun x => opticalRadicand (z x) (q x)) :=
  ((const 1).sub (((const 2).mul hq).mul hz)).sub (hq.sq.mul ((const 1).sub hz.sq))

theorem finiteRealFourier_opticalAngularJacobian {z q : OpticalCell → ℝ}
    (hz : FiniteRealFourier z) (hq : FiniteRealFourier q) :
    FiniteRealFourier (fun x => opticalAngularJacobian (z x) (q x)) :=
  (const 1).sub (((const 2).mul hq).mul hz)

/-- The cleared optical formula has finite Fourier support in every
entry whenever its longitudinal and transverse polynomial inputs do. -/
theorem finiteRealFourier_clearedOpticalTensor
    {m a b c j₁ j₂ R f₀ : OpticalCell → ℝ} (d β : ℝ)
    (hm : FiniteRealFourier m) (ha : FiniteRealFourier a) (hb : FiniteRealFourier b)
    (hc : FiniteRealFourier c) (hj₁ : FiniteRealFourier j₁) (hj₂ : FiniteRealFourier j₂)
    (hR : FiniteRealFourier R) (hf₀ : FiniteRealFourier f₀) (i j : Fin 3) :
    FiniteRealFourier (fun x => clearedOpticalTensor (m x) d β (a x) (b x) (c x)
      (j₁ x) (j₂ x) (R x) (f₀ x) i j) := by
  have hU (i : Fin 3) : FiniteRealFourier (fun x => clearedSColumn (j₂ x) i) := by
    fin_cases i
    · exact hj₂
    · exact const 0
    · exact const 0
  have hV (i : Fin 3) :
      FiniteRealFourier (fun x => clearedYColumn (a x) (b x) (c x) (j₁ x) (j₂ x) i) := by
    fin_cases i
    · exact (hb.neg.mul hj₂).add (hc.mul hj₁)
    · exact ha.mul hj₂
    · exact ha.neg.mul hj₁
  have hW (i : Fin 3) : FiniteRealFourier (fun x => clearedZColumn (a x) (c x) i) := by
    fin_cases i
    · exact hc.neg
    · exact const 0
    · exact ha
  exact hf₀.sq.mul (((hU i).mul (hU j)).add ((const (d^2*β)).mul
    (((hU i).mul (hV j)).add ((hV i).mul (hU j)))) |>.add
      (((const (d^2)).mul hm.sq).mul (((hV i).mul (hV j)).add ((hR.mul (hW i)).mul (hW j)))))

/-- The literal optical inputs. The first two functions are the cosine and
sine of the laboratory Y₂ coordinate, and `u₁` is the derivative of `u`
in the Y₁ coordinate. The functions `a,b,c` are the derivatives of
the longitudinal coordinate. -/
def literalOpticalTensor (m₀ contrast ε d β : ℝ)
    (z ζ u u₁ a b c f₀ : OpticalCell → ℝ) (x : OpticalCell) : Matrix (Fin 3) (Fin 3) ℝ :=
  clearedOpticalTensor (m₀+contrast*opticalCosine (z x) (ε*u x)) d β (a x) (b x) (c x)
    (-ε*u₁ x*ζ x/(2*Real.pi)) (opticalAngularJacobian (z x) (ε*u x))
    (opticalRadicand (z x) (ε*u x)) (f₀ x)

/-- Every entry of Class 31's optical coefficient has an exact finite
Fourier expansion. This statement is independent of the positivity
conditions needed for the associated differential operator. -/
theorem finiteRealFourier_literalOpticalTensor
    (m₀ contrast ε d β : ℝ) {z ζ u u₁ a b c f₀ : OpticalCell → ℝ}
    (hz : FiniteRealFourier z) (hζ : FiniteRealFourier ζ)
    (hu : FiniteRealFourier u) (hu₁ : FiniteRealFourier u₁)
    (ha : FiniteRealFourier a) (hb : FiniteRealFourier b) (hc : FiniteRealFourier c)
    (hf₀ : FiniteRealFourier f₀) (i j : Fin 3) :
    FiniteRealFourier (fun x => literalOpticalTensor m₀ contrast ε d β z ζ u u₁ a b c f₀ x i j) := by
  have hq : FiniteRealFourier (fun x => ε*u x) := (const ε).mul hu
  have hm : FiniteRealFourier (fun x => m₀+contrast*opticalCosine (z x) (ε*u x)) :=
    (const m₀).add ((const contrast).mul (finiteRealFourier_opticalCosine hz hq))
  have hj₁ : FiniteRealFourier (fun x => -ε*u₁ x*ζ x/(2*Real.pi)) := by
    simpa only [div_eq_mul_inv] using
      ((((const (-ε)).mul hu₁).mul hζ).mul (const (2*Real.pi)⁻¹))
  exact finiteRealFourier_clearedOpticalTensor d β hm ha hb hc hj₁
    (finiteRealFourier_opticalAngularJacobian hz hq) (finiteRealFourier_opticalRadicand hz hq) hf₀ i j

end PeriodicAcoustic.Class31
