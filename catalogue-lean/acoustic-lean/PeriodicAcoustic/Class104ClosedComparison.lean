import PeriodicAcoustic.Class201LiteralPassiveProfile
import PeriodicAcoustic.PointwiseArrayEllipticity

/-! The literal boundary example for the closed constant-substitution test. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class104

def amplitude : ℝ := Real.sqrt (2/5)

theorem amplitude_sq : amplitude^2 = 2/5 := Real.sq_sqrt (by norm_num)

theorem amplitude_pos : 0 < amplitude := Real.sqrt_pos.2 (by norm_num)

def quadratic (a d s t x y z : ℝ) : ℝ :=
  a*x^2+y^2+z^2+2*d*x*y+2*d*t*x*z+2*((79/100)*t+(1/100)*s)*y*z

theorem square_completion {a d s t x y z : ℝ} (hd : d^2 = 2/5) :
    quadratic a d s t x y z =
      (x+d*y+d*t*z)^2 + (3/5)*y^2 + (1-(2/5)*t^2)*z^2 +
        2*((39/100)*t+(1/100)*s)*y*z + (a-1)*x^2 := by
  unfold quadratic
  linear_combination -(y+t*z)^2 * hd

private theorem sq_unitBound {t : ℝ} (ht : |t| ≤ 1) : t^2 ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have h : 0 ≤ (1-t)*(1+t) := mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hl])
  nlinarith only [h]

theorem quadratic_elliptic {a d s t : ℝ} (ha : 1 ≤ a) (hd : d^2 = 2/5)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (x y z : ℝ) :
    (1/13)*(x^2+y^2+z^2) ≤ quadratic a d s t x y z := by
  let u := x+d*y+d*t*z
  let k := (39/100)*t+(1/100)*s
  have hs' := abs_le.mp hs
  have ht' := abs_le.mp ht
  have hlo : 0 ≤ 2/5+k := by dsimp [k]; linarith only [hs'.1,ht'.1]
  have hhi : 0 ≤ 2/5-k := by dsimp [k]; linarith only [hs'.2,ht'.2]
  have ht₂ := sq_unitBound ht
  have hdiag : (3/5)*z^2 ≤ (1-(2/5)*t^2)*z^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [ht₂]) (sq_nonneg z)
  have hcross : -(2/5)*(y^2+z^2) ≤ 2*k*y*z := by
    nlinarith only [mul_nonneg hlo (sq_nonneg (y+z)),mul_nonneg hhi (sq_nonneg (y-z))]
  have hsum : u^2+(1/5)*(y^2+z^2) ≤ quadratic a d s t x y z := by
    rw [square_completion hd]
    change u^2+(1/5)*(y^2+z^2) ≤ u^2+(3/5)*y^2+(1-(2/5)*t^2)*z^2+2*k*y*z+(a-1)*x^2
    linarith only [hdiag,hcross,mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x)]
  have hty : (t*z)^2 ≤ z^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg z) ht₂
  have hsplit : (y+t*z)^2 ≤ 2*(y^2+z^2) := by
    nlinarith only [sq_nonneg (y-t*z),hty]
  have hx : x = u-d*(y+t*z) := by dsimp [u]; ring
  have hdsq : (d*(y+t*z))^2 ≤ (4/5)*(y^2+z^2) := by
    rw [mul_pow,hd]
    exact (mul_le_mul_of_nonneg_left hsplit (by norm_num : (0 : ℝ) ≤ 2/5)).trans_eq (by ring)
  have hx₂ : x^2 ≤ 2*u^2+(8/5)*(y^2+z^2) := by
    rw [hx]
    nlinarith only [sq_nonneg (u+d*(y+t*z)),hdsq]
  exact (show (1/13)*(x^2+y^2+z^2) ≤ u^2+(1/5)*(y^2+z^2) by
    nlinarith only [hx₂,sq_nonneg u]).trans hsum

private def axial (p : Cell) : ℝ :=
  1+(1-(mFourier (![1,0,0] : Index) p).re)/2

private def sine₂ (p : Cell) : ℝ := (mFourier (![0,1,0] : Index) p).im
private def sine₃ (p : Cell) : ℝ := (mFourier (![0,0,1] : Index) p).im
private def mixed (p : Cell) : ℝ := (79/100)*sine₃ p+(1/100)*sine₂ p

def literalField (p : Cell) : Fin 3 → Fin 3 → ℝ :=
  !![axial p, amplitude, amplitude*sine₃ p;
     amplitude, 1, mixed p;
     amplitude*sine₃ p, mixed p, 1]

private theorem norm_wave_le (n : Index) (p : Cell) : ‖mFourier n p‖ ≤ 1 :=
  ((mFourier n).norm_coe_le_norm p).trans_eq mFourier_norm

theorem literalField_finiteRealFourier (i j : Fin 3) :
    Class31.FiniteRealFourier (fun p => literalField p i j) := by
  have h₂ : Class31.FiniteRealFourier sine₂ := Class31.FiniteRealFourier.sinMode ![0,1,0]
  have h₃ : Class31.FiniteRealFourier sine₃ := Class31.FiniteRealFourier.sinMode ![0,0,1]
  have ha : Class31.FiniteRealFourier axial := by
    change Class31.FiniteRealFourier (fun p => 1+(1-(mFourier (![1,0,0] : Index) p).re)/2)
    simpa only [div_eq_mul_inv] using
      (Class31.FiniteRealFourier.const 1).add
        (((Class31.FiniteRealFourier.const 1).sub (Class31.FiniteRealFourier.cosMode ![1,0,0])).mul
          (Class31.FiniteRealFourier.const (2:ℝ)⁻¹))
  have hd : Class31.FiniteRealFourier (fun p => amplitude*sine₃ p) :=
    (Class31.FiniteRealFourier.const amplitude).mul h₃
  have hb : Class31.FiniteRealFourier mixed :=
    ((Class31.FiniteRealFourier.const (79/100)).mul h₃).add
      ((Class31.FiniteRealFourier.const (1/100)).mul h₂)
  fin_cases i <;> fin_cases j <;>
    first | exact ha | exact hd | exact hb | exact Class31.FiniteRealFourier.const _

private theorem mode_real (x : ℝ) :
    fourier 1 (x : UnitAddCircle) = Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I) := by
  simp only [fourier_coe_apply,Complex.ofReal_one,div_one,Int.cast_one,mul_one]
  congr 1
  push_cast
  ring

theorem axial_torusProjection (x : Phase) :
    axial (torusProjection x) = 1+(1-Real.cos (2*Real.pi*x 0))/2 := by
  have hw (p : Cell) : mFourier (![1,0,0] : Index) p = fourier 1 (p 0) := by
    simp [mFourier,Fin.prod_univ_three]
  rw [axial,hw]
  change 1+(1-(fourier 1 (x 0 : UnitAddCircle)).re)/2 = _
  rw [mode_real,Complex.exp_ofReal_mul_I_re]

theorem sine₂_torusProjection (x : Phase) :
    sine₂ (torusProjection x) = Real.sin (2*Real.pi*x 1) := by
  have hw (p : Cell) : mFourier (![0,1,0] : Index) p = fourier 1 (p 1) := by
    simp [mFourier,Fin.prod_univ_three]
  rw [sine₂,hw]
  change (fourier 1 (x 1 : UnitAddCircle)).im = _
  rw [mode_real,Complex.exp_ofReal_mul_I_im]

theorem sine₃_torusProjection (x : Phase) :
    sine₃ (torusProjection x) = Real.sin (2*Real.pi*x 2) := by
  have hw (p : Cell) : mFourier (![0,0,1] : Index) p = fourier 1 (p 2) := by
    simp [mFourier,Fin.prod_univ_three]
  rw [sine₃,hw]
  change (fourier 1 (x 2 : UnitAddCircle)).im = _
  rw [mode_real,Complex.exp_ofReal_mul_I_im]

private theorem axial_bounds (p : Cell) : 1 ≤ axial p ∧ axial p ≤ 2 := by
  have h := (Complex.abs_re_le_norm (mFourier (![1,0,0] : Index) p)).trans (norm_wave_le _ p)
  dsimp [axial]
  exact ⟨by linarith only [(abs_le.mp h).2],by linarith only [(abs_le.mp h).1]⟩

def normalizer (p : Cell) : ℝ := (axial p)⁻¹

theorem normalizer_interval (p : Cell) : 1/2 ≤ normalizer p ∧ normalizer p ≤ 1 := by
  obtain ⟨hl,hu⟩ := axial_bounds p
  have hp : 0 < axial p := zero_lt_one.trans_le hl
  rw [normalizer,← one_div]
  exact ⟨(le_div_iff₀ hp).2 (by linarith only [hu]),(div_le_iff₀ hp).2 (by linarith only [hl])⟩

theorem normalizer_endpoints :
    normalizer (torusProjection (0 : Phase)) = 1 ∧
      normalizer (torusProjection (![1/2,0,0] : Phase)) = 1/2 := by
  rw [normalizer,normalizer,axial_torusProjection,axial_torusProjection]
  change (1+(1-Real.cos (2*Real.pi*0))/2)⁻¹ = 1 ∧
    (1+(1-Real.cos (2*Real.pi*(1/2)))/2)⁻¹ = 1/2
  rw [mul_zero,Real.cos_zero,show 2*Real.pi*(1/2) = Real.pi by ring,Real.cos_pi]
  norm_num

theorem literal_reserve_exact :
    (∀ p, |normalizer p-3/4| ≤ 1/4) ∧ ∃ p, |normalizer p-3/4| = 1/4 := by
  refine ⟨fun p => abs_le.mpr ⟨?_,?_⟩,⟨torusProjection 0,?_⟩⟩
  · linarith only [(normalizer_interval p).1]
  · linarith only [(normalizer_interval p).2]
  · rw [normalizer_endpoints.1]
    norm_num

private theorem sine_extrema (s t : ℝ) (hs : s = -1 ∨ s = 1) (ht : t = -1 ∨ t = 1) :
    ∃ p : Cell, sine₂ p = s ∧ sine₃ p = t := by
  let x : Phase := ![0,s/4,t/4]
  refine ⟨torusProjection x,?_⟩
  rw [sine₂_torusProjection,sine₃_torusProjection]
  change Real.sin (2*Real.pi*(s/4)) = s ∧ Real.sin (2*Real.pi*(t/4)) = t
  have h (r : ℝ) (hr : r = -1 ∨ r = 1) : Real.sin (2*Real.pi*(r/4)) = r := by
    rcases hr with rfl | rfl
    · rw [show 2*Real.pi*(-1/4) = -(Real.pi/2) by ring,Real.sin_neg,Real.sin_pi_div_two]
    · rw [show 2*Real.pi*(1/4) = Real.pi/2 by ring,Real.sin_pi_div_two]
  exact ⟨h s hs,h t ht⟩

/-- Uniform ellipticity of the literal matrix on the physical torus. -/
theorem literalField_elliptic : RealElliptic literalField (1/13) := by
  intro p v
  have hA : 1 ≤ axial p := by
    have h := (Complex.abs_re_le_norm (mFourier (![1,0,0] : Index) p)).trans (norm_wave_le _ p)
    dsimp [axial]
    linarith only [(abs_le.mp h).2]
  have hs : |sine₂ p| ≤ 1 := (Complex.abs_im_le_norm _).trans (norm_wave_le _ p)
  have ht : |sine₃ p| ≤ 1 := (Complex.abs_im_le_norm _).trans (norm_wave_le _ p)
  have hQ := quadratic_elliptic hA amplitude_sq hs ht (v 0) (v 1) (v 2)
  simp only [Fin.sum_univ_three]
  change (1/13)*(v 0^2+v 1^2+v 2^2) ≤ _
  convert hQ using 1
  change axial p*(v 0*v 0)+amplitude*(v 0*v 1)+amplitude*sine₃ p*(v 0*v 2) +
    (amplitude*(v 1*v 0)+1*(v 1*v 1)+mixed p*(v 1*v 2)) +
    (amplitude*sine₃ p*(v 2*v 0)+mixed p*(v 2*v 1)+1*(v 2*v 2)) = _
  unfold quadratic mixed
  ring

def weight₃ (q : ℝ) : ℝ := if q = 1 then 7/5 else if q = -1 then 1/2 else 1

/-- The first margin is multiplied by the positive amplitude. The
remaining margins are in the original units. -/
def margin₁ (q u t : ℝ) : ℝ := 3/5+(2/5)*q+(2/5)*weight₃ q*q*u*t
def margin₂ (q u s t : ℝ) : ℝ := 17/20+(9/20)*q+weight₃ q*u*((79/100)*t+(1/100)*s)
def margin₃ (q u s t : ℝ) : ℝ := weight₃ q-3/20+u*((79/100+(9/20)*q)*t+(1/100)*s)

theorem literal_closed_margins {q u s t : ℝ}
    (hq : q = -1 ∨ q = 0 ∨ q = 1) (hu : u = -1 ∨ u = 1) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    (q ≠ 0 → 0 ≤ margin₁ q u t) ∧ 0 ≤ margin₂ q u s t ∧ 0 ≤ margin₃ q u s t := by
  obtain ⟨hsₗ,hsᵤ⟩ := abs_le.mp hs
  obtain ⟨htₗ,htᵤ⟩ := abs_le.mp ht
  rcases hq with rfl | rfl | rfl <;> rcases hu with rfl | rfl <;>
    norm_num [margin₁,margin₂,margin₃,weight₃] <;>
    (repeat' constructor) <;> linarith only [hsₗ,hsᵤ,htₗ,htᵤ]

/-- Actual Class 99 column comparisons with the specified boundary
weights, substitution 3/4, and its exact reserve 1/4. -/
theorem literal_field_closed_reserves (p : Cell) (σ₁ σ₂ σ₃ : ℝ)
    (hσ₁ : σ₁ = -1 ∨ σ₁ = 0 ∨ σ₁ = 1) (hσ₂ : σ₂ = -1 ∨ σ₂ = 1)
    (hσ₃ : σ₃ = -1 ∨ σ₃ = 1) :
    let μ := (3/5)/amplitude
    let w := weight₃ (σ₁*σ₂)
    (σ₁ ≠ 0 → 0 ≤ μ+σ₁*σ₂*amplitude+w*σ₁*σ₃*amplitude*sine₃ p) ∧
      (μ*(1/4)*amplitude ≤ 1+μ*(3/4)*σ₁*σ₂*amplitude+w*σ₂*σ₃*mixed p) ∧
      μ*(1/4)*amplitude ≤ w+μ*(3/4)*σ₁*σ₃*amplitude*sine₃ p+σ₂*σ₃*mixed p := by
  intro μ w
  let q := σ₁*σ₂
  let u := σ₂*σ₃
  have hq : q = -1 ∨ q = 0 ∨ q = 1 := by
    rcases hσ₁ with rfl | rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> norm_num [q]
  have hu : u = -1 ∨ u = 1 := by
    rcases hσ₂ with rfl | rfl <;> rcases hσ₃ with rfl | rfl <;> norm_num [u]
  have hσ₁₃ : σ₁*σ₃ = q*u := by
    rcases hσ₂ with rfl | rfl <;> dsimp only [q,u] <;> ring
  have hσ₂₀ : σ₂ ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hs : |sine₂ p| ≤ 1 := (Complex.abs_im_le_norm _).trans (norm_wave_le _ p)
  have ht : |sine₃ p| ≤ 1 := (Complex.abs_im_le_norm _).trans (norm_wave_le _ p)
  have hm := literal_closed_margins hq hu hs ht
  have hμ : μ*amplitude = 3/5 := div_mul_cancel₀ _ amplitude_pos.ne'
  have h1 : amplitude*(μ+σ₁*σ₂*amplitude+w*σ₁*σ₃*amplitude*sine₃ p) =
      margin₁ q u (sine₃ p) := by
    calc
      _ = μ*amplitude+amplitude^2*q+w*amplitude^2*(σ₁*σ₃)*sine₃ p := by dsimp only [q]; ring
      _ = _ := by rw [hμ,amplitude_sq,hσ₁₃]; unfold margin₁; ring
  have h2 : 1+μ*(3/4)*σ₁*σ₂*amplitude+w*σ₂*σ₃*mixed p-μ*(1/4)*amplitude =
      margin₂ q u (sine₂ p) (sine₃ p) := by
    calc
      _ = 1+(μ*amplitude)*(3/4)*q+w*u*mixed p-(μ*amplitude)*(1/4) := by
        dsimp only [q,u]
        ring
      _ = _ := by rw [hμ]; unfold margin₂ mixed; ring
  have h3 : w+μ*(3/4)*σ₁*σ₃*amplitude*sine₃ p+σ₂*σ₃*mixed p-μ*(1/4)*amplitude =
      margin₃ q u (sine₂ p) (sine₃ p) := by
    calc
      _ = w+(μ*amplitude)*(3/4)*(σ₁*σ₃)*sine₃ p+u*mixed p-(μ*amplitude)*(1/4) := by
        dsimp only [u]
        ring
      _ = _ := by rw [hμ,hσ₁₃]; unfold margin₃ mixed; ring
  refine ⟨fun h0 => nonneg_of_mul_nonneg_right ?_ amplitude_pos,?_,?_⟩
  · rw [h1]
    exact hm.1 (mul_ne_zero h0 hσ₂₀)
  · exact sub_nonneg.mp (h2.symm ▸ hm.2.1)
  · exact sub_nonneg.mp (h3.symm ▸ hm.2.2)

/-- Each negative-product column has a phase attaining the zero lower
bound, with the signs of the maximizing sines determined by the sector. -/
theorem negative_product_zero_margins {u : ℝ} (hu : u = -1 ∨ u = 1) :
    margin₁ (-1) u u = 0 ∧ margin₂ (-1) u (-u) (-u) = 0 ∧
      margin₃ (-1) u (-u) (-u) = 0 := by
  rcases hu with rfl | rfl <;> norm_num [margin₁,margin₂,margin₃,weight₃]

/-- Necessary inequalities from one negative-product sector cannot hold
for any positive same-sector weight ratios. -/
theorem strict_reserves_impossible {x w θ δ : ℝ} (hx : 0 < x)
    (hupper : 1 ≤ θ+δ) (hlower : θ-δ ≤ 1/2)
    (h₁ : (2/5)*(1+w) < x)
    (h₂ : x*(θ+δ)+(4/5)*w < 1)
    (h₃ : 4/5-x*(θ-δ) ≤ w) : False := by
  have h₂' : x+(4/5)*w < 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hupper hx.le,h₂]
  have h₃' : 4/5-(1/2)*x ≤ w := by
    nlinarith only [mul_le_mul_of_nonneg_left hlower hx.le,h₃]
  linarith only [h₁,h₂',h₃']

/-- At the fixed sector `(-1,+1,+1)`, strict margins for the literal
three columns contradict the exact endpoint reserve. The weights may
be chosen arbitrarily within this sector. -/
theorem literal_strict_reserves_impossible {μ₁ μ₂ μ₃ θ δ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hδ : ∀ p, |normalizer p-θ| ≤ δ)
    (h₁ : ∀ p, 0 < μ₁-μ₂*amplitude-μ₃*amplitude*sine₃ p)
    (h₂ : ∀ p, μ₁*δ*amplitude < μ₂-μ₁*θ*amplitude+μ₃*mixed p)
    (h₃ : ∀ p, μ₁*δ*amplitude < μ₃-μ₁*θ*amplitude*sine₃ p+μ₂*mixed p) : False := by
  have htop := abs_le.mp (hδ (torusProjection 0))
  rw [normalizer_endpoints.1] at htop
  have hbot := abs_le.mp (hδ (torusProjection (![1/2,0,0] : Phase)))
  rw [normalizer_endpoints.2] at hbot
  obtain ⟨p,_,hp⟩ := sine_extrema 1 1 (Or.inr rfl) (Or.inr rfl)
  obtain ⟨q,hq₂,hq₃⟩ := sine_extrema (-1) (-1) (Or.inl rfl) (Or.inl rfl)
  have hq : mixed q = -(4/5) := by unfold mixed; rw [hq₂,hq₃]; norm_num
  have h₁p := h₁ p
  rw [hp,mul_one] at h₁p
  have h₁d := mul_pos amplitude_pos h₁p
  have h₁' : (2/5)*(μ₂+μ₃) < μ₁*amplitude := by
    nlinarith only [h₁d, congrArg (fun X : ℝ => μ₂*X) amplitude_sq,
      congrArg (fun X : ℝ => μ₃*X) amplitude_sq]
  have h₂q := h₂ q
  rw [hq] at h₂q
  have h₃q := h₃ q
  rw [hq₃,hq] at h₃q
  let x := μ₁*amplitude/μ₂
  let w := μ₃/μ₂
  refine strict_reserves_impossible (x := x) (w := w) (θ := θ) (δ := δ)
    (div_pos (mul_pos hμ₁ amplitude_pos) hμ₂) (by linarith only [htop.2])
    (by linarith only [hbot.1]) ?_ ?_ ?_
  · have h := (div_lt_div_iff_of_pos_right hμ₂).2 h₁'
    have he : (2/5)*(1+w) = (2/5)*(μ₂+μ₃)/μ₂ := by
      dsimp [w]
      field_simp
    rwa [he]
  · have h := (div_lt_iff₀ hμ₂).2 (show (μ₁*amplitude)*(θ+δ)+(4/5)*μ₃ < 1*μ₂ by
      nlinarith only [h₂q])
    have he : x*(θ+δ)+(4/5)*w = ((μ₁*amplitude)*(θ+δ)+(4/5)*μ₃)/μ₂ := by
      dsimp [x,w]
      ring
    rwa [he]
  · have h : (4/5)*μ₂-(μ₁*amplitude)*(θ-δ) ≤ μ₃ := by nlinarith only [h₃q]
    have he : 4/5-x*(θ-δ) = ((4/5)*μ₂-(μ₁*amplitude)*(θ-δ))/μ₂ := by
      dsimp [x]
      field_simp
    rw [he]
    exact (div_le_div_iff_of_pos_right hμ₂).2 h

/-- Removing the reserve for a constant periodic normalization cannot
decrease the margin. -/
theorem replace_constant_factor_le (θ b σ B : ℝ) (hb : |b| ≤ B) (hσ : |σ| ≤ 1) :
    θ * σ * b - |1 - θ| * B ≤ σ*b := by
  have h : (θ-1)*σ*b ≤ |1 - θ| * B := calc
    _ ≤ |(θ-1)*σ*b| := le_abs_self _
    _ = |1 - θ| * (|σ| * |b|) := by rw [abs_mul,abs_mul,abs_sub_comm θ 1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hσ (abs_nonneg b)).trans (by simpa only [one_mul] using hb)) (abs_nonneg _)
  linarith only [h]

/-- Positive definiteness on the active principal submatrix forces a
strictly positive signed column somewhere at each point. -/
theorem active_sector_has_positive_column {ι : Type*} [Fintype ι] [Nonempty ι]
    (B : ι → ι → ℝ) (μ σ : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (hσ : ∀ i, σ i ≠ 0)
    (hB : ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ j, ∑ i, B i j*(v i*v j)) :
    ∃ j, 0 < σ j*(∑ i, μ i*σ i*B i j) := by
  let v (i : ι) := μ i*σ i
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hv : v ≠ 0 := fun h => (mul_ne_zero (hμ i).ne' (hσ i)) (congrFun h i)
  have hp := hB v hv
  by_contra! hbad
  have hn : ∑ j, μ j*(σ j*(∑ i, μ i*σ i*B i j)) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hμ j).le (hbad j)
  have he : (∑ j,∑ i,B i j*(v i*v j)) = ∑ j, μ j*(σ j*(∑ i, μ i*σ i*B i j)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i' _
    dsimp [v]
    ring
  rw [he] at hp
  exact hn.not_gt hp

end PeriodicAcoustic.Class104
