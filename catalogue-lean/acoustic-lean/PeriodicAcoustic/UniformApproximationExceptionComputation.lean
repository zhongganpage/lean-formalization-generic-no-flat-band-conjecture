import PeriodicAcoustic.UniformApproximationAffineCover
import PeriodicAcoustic.RationalIntervalCoverCode

/-! Computability of the exact affine exception checker from the Boolean
test and rational endpoint metadata of each rectangle. -/

open Encodable

namespace PeriodicAcoustic.UniformAffineCover

open Inertia.R159

/-- The standard rational encoding is primitive-recursively recognizable.
The decoder recovers the unique canonical rational represented by its input. -/
@[instance_reducible] def rationalPrimcodable : Primcodable ℚ where
  toEncodable := inferInstance
  prim := by
    have h : Primrec (fun n : ℕ =>
      bif (decode (α := ℚ) n).isSome then n+1 else 0) :=
      Primrec.cond primrec_rationalDecode_isSome Primrec.succ (Primrec.const 0)
    apply Primrec.nat_iff.mp (h.of_eq ?_)
    intro n
    cases he : decode (α := ℚ) n with
    | none => rfl
    | some q =>
      have hq := encode_rat_of_decode he
      simp only [Option.isSome_some,Bool.cond_true,encode_some,hq]

attribute [local instance] rationalPrimcodable

private theorem computable_listMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {xs : α → List β} {f : α → β → γ} (hxs : Computable xs) (hf : Computable₂ f) :
    Computable (fun a => (xs a).map (f a)) := by
  let X := α × (ℕ × List γ)
  let step (a : α) (p : ℕ × List γ) : List γ :=
    ((xs a)[p.1]?).elim p.2 fun b => p.2 ++ [f a b]
  have hget : Computable (fun p : X => (xs p.1)[p.2.1]?) :=
    Computable.list_getElem?.comp (hxs.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hcons : Computable₂ (fun (p : X) (b : β) => p.2.2 ++ [f p.1 b]) :=
    (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (hf.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂
  have hstep : Computable₂ step := by
    apply Computable.to₂ (f := fun p : X => step p.1 p.2)
    refine (Computable.option_casesOn hget (Computable.snd.comp Computable.snd) hcons).of_eq ?_
    intro p
    unfold step
    cases (xs p.1)[p.2.1]? <;> rfl
  refine (Computable.nat_rec (Computable.list_length.comp hxs) (Computable.const []) hstep).of_eq ?_
  intro a
  have h (n : ℕ) : Nat.rec (motive := fun _ => List γ) [] (fun k bs => step a (k,bs)) n =
      ((xs a).take n).map (f a) := by
    induction n with
    | zero => simp
    | succ k ih =>
      change step a (k,Nat.rec (motive := fun _ => List γ) [] (fun j bs => step a (j,bs)) k) = _
      rw [ih,List.take_add_one,List.map_append]
      unfold step
      cases (xs a)[k]? <;> simp
  simpa only [List.take_length] using h (xs a).length

private theorem computable_listAll {α β : Type*} [Primcodable α] [Primcodable β]
    {xs : α → List β} {f : α → β → Bool} (hxs : Computable xs) (hf : Computable₂ f) :
    Computable (fun a => (xs a).all (f a)) := by
  have h : Primrec (fun l : List Bool => l.all id) :=
    primrec_listAll Primrec.id Primrec₂.right
  exact (h.to_comp.comp (computable_listMap hxs hf)).of_eq (fun a => by simp [List.all_map])

private theorem computable_and {α : Type*} [Primcodable α]
    {f g : α → Bool} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a && g a) :=
  Primrec.and.to_comp.comp hf hg

private theorem computable_ratLe : Computable₂ (fun a b : ℚ => decide (a ≤ b)) :=
  ((primrec_ratLeCode.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd)).of_eq fun x => ratLeCode_encode x.1 x.2).to_comp.to₂

private theorem computable_ratLt : Computable₂ (fun a b : ℚ => decide (a < b)) :=
  ((primrec_ratLtCode.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd)).of_eq fun x => ratLtCode_encode x.1 x.2).to_comp.to₂

private theorem computable_ratSub : Computable₂ (fun a b : ℚ => a-b) :=
  (Computable.encode_iff.mp ((primrec_ratSubCode.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd)).to_comp.of_eq fun x => ratSubCode_encode x.1 x.2)).to₂

private theorem computable_ratMul : Computable₂ (fun a b : ℚ => a*b) :=
  (Computable.encode_iff.mp ((primrec_ratMulCode.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd)).to_comp.of_eq fun x => ratMulCode_encode x.1 x.2)).to₂

private theorem computable_dyadic : Computable (fun p : ℕ => (1/2 : ℚ)^p) := by
  refine (Computable.nat_rec Computable.id (Computable.const (1 : ℚ))
    (computable_ratMul.comp (Computable.snd.comp Computable.snd) (Computable.const (1/2 : ℚ))).to₂).of_eq ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    change Nat.rec (motive := fun _ => ℚ) 1 (fun _ q => q*(1/2)) n = _ at ih
    change (Nat.rec (motive := fun _ => ℚ) 1 (fun _ q => q*(1/2)) n)*(1/2) = _
    rw [ih,pow_succ]

private theorem computable_intervalCover :
    Computable (fun x : List (ℚ × ℚ) × ℚ × ℚ => RationalOpenIntervalCover.check x.1 x.2.1 x.2.2) := by
  have hI : Computable (fun p : ℚ × ℚ => RationalOpenIntervalCover.encodeInterval p) :=
    (Computable.encode.comp Computable.fst).pair (Computable.encode.comp Computable.snd)
  have hIs := computable_listMap (Computable.fst : Computable (Prod.fst : List (ℚ × ℚ) × ℚ × ℚ → List (ℚ × ℚ)))
    (hI.comp Computable.snd).to₂
  have hl := Computable.encode.comp (Computable.fst.comp (Computable.snd :
    Computable (Prod.snd : List (ℚ × ℚ) × ℚ × ℚ → ℚ × ℚ)))
  have hr := Computable.encode.comp (Computable.snd.comp (Computable.snd :
    Computable (Prod.snd : List (ℚ × ℚ) × ℚ × ℚ → ℚ × ℚ)))
  exact (RationalOpenIntervalCover.primrec_checkCode.to_comp.comp (hIs.pair (hl.pair hr))).of_eq
    fun x => RationalOpenIntervalCover.checkCode_encode x.1 x.2.1 x.2.2

private abbrev Endpoints := (ℚ × ℚ) × (ℚ × ℚ)

/-- The four canonical rational endpoint codes used by the geometry checker. -/
def encodedRectangleEndpoints (box : ℕ → EtaRationalRectangle) (c : ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  ((encode (box c).amplitudeLo,encode (box c).amplitudeHi),
    (encode (box c).energyLo,encode (box c).energyHi))

private def rectangleEndpoints (box : ℕ → EtaRationalRectangle) (c : ℕ) : Endpoints :=
  (((box c).amplitudeLo,(box c).amplitudeHi),((box c).energyLo,(box c).energyHi))

private theorem computable_rectangleEndpoints (box : ℕ → EtaRationalRectangle)
    (hbox : Computable (encodedRectangleEndpoints box)) : Computable (rectangleEndpoints box) := by
  have ha := Computable.fst.comp hbox
  have he := Computable.snd.comp hbox
  exact ((Computable.encode_iff.mp (Computable.fst.comp ha)).pair
    (Computable.encode_iff.mp (Computable.snd.comp ha))).pair
    ((Computable.encode_iff.mp (Computable.fst.comp he)).pair
      (Computable.encode_iff.mp (Computable.snd.comp he)))

private abbrev WindowInputs (T : Type) := (ℚ × ℚ) × (ℚ × ℚ) × T

private theorem computable_windowPanelCheck (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hbox : Computable (encodedRectangleEndpoints box)) (hpass : Computable pass) :
    Computable (fun x : WindowInputs (List ℕ) => windowPanelCheck box pass x.1 x.2.1 x.2.2) := by
  let X := WindowInputs (List ℕ)
  let Y := X × ℕ
  have hE := computable_rectangleEndpoints box hbox
  have hP : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
  have hI : Computable (fun x : X => x.1) := Computable.fst
  have hK : Computable (fun x : X => x.2.1) := Computable.fst.comp Computable.snd
  have hA : Computable (fun y : Y => (rectangleEndpoints box y.2).1) :=
    Computable.fst.comp (hE.comp Computable.snd)
  have hEs := computable_listMap hP ((Computable.snd.comp (hE.comp (Computable.snd : Computable (Prod.snd : Y → ℕ)))).to₂)
  have hIok := computable_ratLe.comp (Computable.fst.comp hI) (Computable.snd.comp hI)
  have hAL := computable_ratLt.comp (Computable.fst.comp hA)
    (Computable.fst.comp (hI.comp Computable.fst))
  have hAR := computable_ratLt.comp (Computable.snd.comp (hI.comp Computable.fst))
    (Computable.snd.comp hA)
  have hAs := computable_listAll hP (computable_and hAL hAR).to₂
  have hPs := computable_listAll hP (hpass.comp (Computable.snd : Computable (Prod.snd : Y → ℕ))).to₂
  have hC := computable_intervalCover.comp (hEs.pair hK)
  refine (computable_and hPs (computable_and (computable_and hIok hAs) hC)).of_eq fun x => ?_
  simp [windowPanelCheck,EtaRationalRectangle.windowCheck,rectangleEndpoints,List.all_map,
    List.map_map,Function.comp_def,Bool.decide_and]
  rfl

private theorem computable_windowPanelCode (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hbox : Computable (encodedRectangleEndpoints box)) (hpass : Computable pass) :
    Computable (fun x : WindowInputs ℕ => windowPanelCode box pass x.1 x.2.1 x.2.2) := by
  let X := WindowInputs ℕ
  let Y := X × List ℕ
  have hI : Computable (fun y : Y => y.1.1) := Computable.fst.comp Computable.fst
  have hK : Computable (fun y : Y => y.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hcode : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
  have hpanel := (computable_windowPanelCheck box pass hbox hpass).comp
    (hI.pair (hK.pair Computable.snd))
  refine (Computable.option_casesOn ((Computable.decode (α := List ℕ)).comp hcode)
    (Computable.const false) hpanel.to₂).of_eq fun x => ?_
  unfold windowPanelCode
  cases decode (α := List ℕ) x.2.2 <;> rfl

private abbrev IntervalPanel := (ℚ × ℚ) × ℕ

set_option backward.isDefEq.respectTransparency false in
private theorem computable_amplitudeCoverCheck (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hbox : Computable (encodedRectangleEndpoints box)) (hpass : Computable pass) :
    Computable (fun x : WindowInputs (List IntervalPanel) => amplitudeCoverCheck box pass x.1 x.2.1 x.2.2) := by
  let X := WindowInputs (List IntervalPanel)
  let Y := X × IntervalPanel
  have hP : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
  have hI : Computable (fun x : X => x.1) := Computable.fst
  have hK : Computable (fun y : Y => y.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hPI : Computable (fun y : Y => y.2.1) := Computable.fst.comp Computable.snd
  have hPC : Computable (fun y : Y => y.2.2) := Computable.snd.comp Computable.snd
  have hwindow : Computable₂ (fun (x : X) (p : IntervalPanel) =>
      windowPanelCode box pass p.1 x.2.1 p.2) :=
    ((computable_windowPanelCode box pass hbox hpass).comp (hPI.pair (hK.pair hPC))).to₂
  have hchecks : Computable (fun x : X => x.2.2.all (fun p => windowPanelCode box pass p.1 x.2.1 p.2)) :=
    computable_listAll hP hwindow
  have hIs : Computable (fun x : X => x.2.2.map Prod.fst) :=
    computable_listMap hP (Computable.fst.comp (Computable.snd : Computable (Prod.snd : Y → IntervalPanel))).to₂
  have hcover := computable_intervalCover.comp (hIs.pair hI)
  exact (computable_and hchecks hcover).of_eq fun _ => rfl

private theorem computable_amplitudeCoverCode (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hbox : Computable (encodedRectangleEndpoints box)) (hpass : Computable pass) :
    Computable (fun x : WindowInputs ℕ => amplitudeCoverCode box pass x.1 x.2.1 x.2.2) := by
  let X := WindowInputs ℕ
  let Y := X × List IntervalPanel
  have hI : Computable (fun y : Y => y.1.1) := Computable.fst.comp Computable.fst
  have hK : Computable (fun y : Y => y.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hcode : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
  have hpanel := (computable_amplitudeCoverCheck box pass hbox hpass).comp
    (hI.pair (hK.pair Computable.snd))
  refine (Computable.option_casesOn ((Computable.decode (α := List IntervalPanel)).comp hcode)
    (Computable.const false) hpanel.to₂).of_eq fun x => ?_
  unfold amplitudeCoverCode
  cases decode (α := List IntervalPanel) x.2.2 <;> rfl

private theorem computable_exceptionCandidateCheck (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hbox : Computable (encodedRectangleEndpoints box)) (hpass : Computable pass) (I K : ℚ × ℚ) :
    Computable (fun x : ℕ × ExceptionCandidate => exceptionCandidateCheck box pass I K x.1 x.2) := by
  let X := ℕ × ExceptionCandidate
  have hJ : Computable (fun x : X => x.2.1) := Computable.fst.comp Computable.snd
  have hL := Computable.fst.comp hJ
  have hR := Computable.snd.comp hJ
  have hprec : Computable (fun x : X => (1/2 : ℚ)^x.1) := computable_dyadic.comp Computable.fst
  have hIL := computable_ratLe.comp (Computable.const I.1) hL
  have hLR := computable_ratLt.comp hL hR
  have hRI := computable_ratLe.comp hR (Computable.const I.2)
  have hwidth := computable_ratLe.comp (computable_ratSub.comp hR hL) hprec
  have hCover := computable_amplitudeCoverCode box pass hbox hpass
  have hLeft := hCover.comp (((Computable.const I.1).pair hL).pair ((Computable.const K).pair
    (Computable.fst.comp (Computable.snd.comp (Computable.snd : Computable (Prod.snd : X → ExceptionCandidate))))))
  have hRight := hCover.comp ((hR.pair (Computable.const I.2)).pair ((Computable.const K).pair
    (Computable.snd.comp (Computable.snd.comp (Computable.snd : Computable (Prod.snd : X → ExceptionCandidate))))))
  refine (computable_and (computable_and (computable_and hIL (computable_and hLR
    (computable_and hRI hwidth))) hLeft) hRight).of_eq ?_
  intro x
  simp only [exceptionCandidateCheck,Bool.decide_and]

/-- The exact Boolean search test is computable from the rectangle checker
and its encoded metadata, including rejection of invalid candidate codes. -/
theorem computable_exceptionCodeCheck (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hbox : Computable (encodedRectangleEndpoints box)) (hpass : Computable pass) (I K : ℚ × ℚ) :
    Computable (fun x : ℕ × ℕ => exceptionCodeCheck box pass I K x.1 x.2) := by
  let X := ℕ × ℕ
  let Y := X × ExceptionCandidate
  have hD : Computable (fun x : X => decode (α := ExceptionCandidate) x.2) :=
    Computable.decode.comp Computable.snd
  have hP : Computable (fun y : Y => y.1.1) := Computable.fst.comp Computable.fst
  have hC : Computable (fun y : Y => y.1.2) := Computable.snd.comp Computable.fst
  have hCan : Computable (fun y : Y => decide (encode y.2 = y.1.2)) :=
    Primrec.eq.decide.to_comp.comp (Computable.encode.comp Computable.snd) hC
  have hTest := (computable_exceptionCandidateCheck box pass hbox hpass I K).comp (hP.pair Computable.snd)
  refine (Computable.option_casesOn hD (Computable.const false) (computable_and hCan hTest).to₂).of_eq ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [exceptionCodeCheck_iff]
  constructor
  · cases hd : decode (α := ExceptionCandidate) x.2 with
    | none => simp
    | some d =>
      intro h
      have hh : (decide (encode d = x.2) && exceptionCandidateCheck box pass I K x.1 d) = true := h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      exact ⟨d,hh.1,hh.2⟩
  · rintro ⟨d,hd,hp⟩
    have hdec : decode (α := ExceptionCandidate) x.2 = some d := by rw [← hd,encodek]
    simp [hdec,hd,hp]

theorem computablePred_exceptionCodeCheck (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hbox : Computable (encodedRectangleEndpoints box)) (hpass : Computable pass) (I K : ℚ × ℚ) :
    ComputablePred (fun x : ℕ × ℕ => exceptionCodeCheck box pass I K x.1 x.2 = true) :=
  ⟨inferInstance,(computable_exceptionCodeCheck box pass hbox hpass I K).of_eq (fun x => by simp)⟩

end PeriodicAcoustic.UniformAffineCover
