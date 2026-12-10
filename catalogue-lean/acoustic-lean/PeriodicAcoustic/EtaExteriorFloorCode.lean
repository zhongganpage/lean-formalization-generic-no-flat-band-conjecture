import PeriodicAcoustic.EtaExteriorRowsCode
import PeriodicAcoustic.RationalExteriorFloor

/-! Primitive recursive verification of the actual exterior-floor guard
in the real-phase amplitude–energy rectangle checker. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable

private def cubeWidth (N : ℕ) : ℕ := 2*N+1

private theorem primrec_cubeWidth : Primrec cubeWidth :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)

private def cubeCoordinateCodes (N : ℕ) : List ℕ :=
  (List.range (cubeWidth N)).map (fun i => intAddCode (2*i) (intNegCode (2*N)))

private theorem primrec_cubeCoordinateCodes : Primrec cubeCoordinateCodes := by
  have h₂ : Primrec (fun n : ℕ => 2*n) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact Primrec.list_map (Primrec.list_range.comp primrec_cubeWidth)
    (primrec_intAddCode.comp (h₂.comp Primrec.snd) (primrec_intNegCode.comp (h₂.comp Primrec.fst))).to₂

private theorem cubeCoordinateCodes_mem (N c : ℕ) : c ∈ cubeCoordinateCodes N ↔
    ∃ z : ℤ, -(N : ℤ) ≤ z ∧ z ≤ (N : ℤ) ∧ encode z = c := by
  have hform (i : ℕ) : intAddCode (2*i) (intNegCode (2*N)) = encode ((i : ℤ)-(N : ℤ)) := by
    change intAddCode (encode (i : ℤ)) (intNegCode (encode (N : ℤ))) = _
    simp only [intNegCode_encode,intAddCode_encode,sub_eq_add_neg]
  simp only [cubeCoordinateCodes,List.mem_map,List.mem_range,hform,cubeWidth]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(i : ℤ)-(N : ℤ),by omega,by omega,rfl⟩
  · rintro ⟨z,hl,hr,rfl⟩
    have hcoord : (((z+(N : ℤ)).toNat : ℕ) : ℤ) - (N : ℤ) = z := by omega
    exact ⟨(z+(N : ℤ)).toNat,by omega,congrArg encode hcoord⟩

/-- Enumerate the signed codes of the integer cube, including the boundary. -/
def etaCubeModesCode (N : ℕ) : List ModeCode :=
  let C := cubeCoordinateCodes N
  C.flatMap (fun i => C.flatMap (fun j => C.map (fun k => (i,j,k))))

theorem primrec_etaCubeModesCode : Primrec etaCubeModesCode := by
  let X := ℕ × ℕ
  let Y := X × ℕ
  have hc₃ : Primrec (fun y : Y => cubeCoordinateCodes y.1.1) :=
    primrec_cubeCoordinateCodes.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec₂ (fun (y : Y) (k : ℕ) => (y.1.2,y.2,k)) :=
    ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  exact Primrec.list_flatMap primrec_cubeCoordinateCodes
    (Primrec.list_flatMap (primrec_cubeCoordinateCodes.comp (Primrec.fst : Primrec (Prod.fst : X → ℕ)))
      (Primrec.list_map hc₃ ht).to₂).to₂

theorem etaCubeModesCode_mem_iff (N : ℕ) (c : ModeCode) : c ∈ etaCubeModesCode N ↔
    ∃ n ∈ RationalTensor.cube N, encodeMode n = c := by
  have hmk (i j k : ℤ) : encodeMode (Class49.g i j k) = (encode i,encode j,encode k) := rfl
  simp only [etaCubeModesCode,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,rfl⟩
    obtain ⟨x,hxl,hxu,rfl⟩ := (cubeCoordinateCodes_mem N i).mp hi
    obtain ⟨y,hyl,hyu,rfl⟩ := (cubeCoordinateCodes_mem N j).mp hj
    obtain ⟨z,hzl,hzu,rfl⟩ := (cubeCoordinateCodes_mem N k).mp hk
    refine ⟨Class49.g x y z,?_,hmk x y z⟩
    rw [RationalTensor.cube_eq_modeCube,modeCube,Fintype.mem_piFinset]
    intro l
    fin_cases l
    · exact Finset.mem_Icc.mpr ⟨hxl,hxu⟩
    · exact Finset.mem_Icc.mpr ⟨hyl,hyu⟩
    · exact Finset.mem_Icc.mpr ⟨hzl,hzu⟩
  · rintro ⟨n,hn,rfl⟩
    rw [RationalTensor.cube_eq_modeCube,modeCube,Fintype.mem_piFinset] at hn
    have hmem (i : Fin 3) : encode (n i) ∈ cubeCoordinateCodes N := by
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (hn i)
      exact (cubeCoordinateCodes_mem N _).mpr ⟨n i,hl,hu,rfl⟩
    exact ⟨encode (n 0),hmem 0,encode (n 1),hmem 1,encode (n 2),hmem 2,rfl⟩

private def rationalNatCode (N : ℕ) : ℕ := Nat.pair (2*N) 1

private theorem primrec_rationalNatCode : Primrec rationalNatCode :=
  Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)

private theorem rationalNatCode_encode (N : ℕ) : rationalNatCode N = encode (N : ℚ) := by
  change Nat.pair (encode (N : ℤ)) 1 = Nat.pair (encode (N : ℚ).num) (N : ℚ).den
  simp

private def phaseBoundCode (q K : ℕ) : Bool := ratLeCode (ratNegCode K) q && ratLeCode q K

private theorem primrec_phaseBoundCode : Primrec₂ phaseBoundCode :=
  (Primrec.and.comp (primrec_ratLeCode.comp (primrec_ratNegCode.comp Primrec.snd) Primrec.fst)
    primrec_ratLeCode).to₂

private theorem phaseBoundCode_encode (q K : ℚ) : phaseBoundCode (encode q) (encode K) =
    decide (|q| ≤ K) := by
  simp [phaseBoundCode,ratNegCode_encode,ratLeCode_encode,abs_le]

abbrev ExteriorFloorCodeInput := ℕ × ℕ × PhaseCode × List ModeCode × ℕ × ℕ

/-- Coded real-phase guard for exterior positivity in a common energy chart. -/
def etaExteriorFloorCode (x : ExteriorFloorCodeInput) : Bool :=
  let (a,cap,k,S,N,K) := x
  let N₁ := rationalNatCode (N+1)
  let d := ratSubCode N₁ K
  ratLtCode (encode (0 : ℚ)) a && ratLeCode K N₁ &&
    phaseBoundCode k.1.1 K && phaseBoundCode k.2.1.1 K && phaseBoundCode k.2.2.1 K &&
    ratLtCode cap (ratMulCode a (ratMulCode d d)) &&
    (etaCubeModesCode N).all (fun n =>
      decide (n ∈ S) || ratLtCode (encode (0 : ℚ)) (etaExteriorWeightCode (a,cap,k,n)))

theorem primrec_etaExteriorFloorCode : Primrec etaExteriorFloorCode := by
  let X := ExteriorFloorCodeInput
  let Y := X × ModeCode
  have ha : Primrec (fun x : X => x.1) := Primrec.fst
  have hcap : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have htail : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hk : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp htail
  have hS : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp htail)
  have hNK : Primrec (fun x : X => x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp htail)
  have hN := Primrec.fst.comp hNK
  have hK := Primrec.snd.comp hNK
  have hN₁ := primrec_rationalNatCode.comp (Primrec.nat_add.comp hN (Primrec.const 1))
  have hd := primrec_ratSubCode.comp hN₁ hK
  have hz : Primrec (fun y : Y => etaExteriorWeightCode (y.1.1,y.1.2.1,y.1.2.2.1,y.2)) :=
    primrec_etaExteriorWeightCode.comp ((ha.comp Primrec.fst).pair ((hcap.comp Primrec.fst).pair
      ((hk.comp Primrec.fst).pair Primrec.snd)))
  have htest : Primrec₂ (fun (x : X) (n : ModeCode) => decide (n ∈ x.2.2.2.1) ||
      ratLtCode (encode (0 : ℚ)) (etaExteriorWeightCode (x.1,x.2.1,x.2.2.1,n))) :=
    (Primrec.or.comp (primrec_mem_modeList.comp Primrec.snd (hS.comp Primrec.fst)).decide
      (primrec_ratLtCode.comp (Primrec.const _) hz)).to₂
  have hw := primrec_listAll (primrec_etaCubeModesCode.comp hN) htest
  have hs₀ := primrec_phaseBoundCode.comp (Primrec.fst.comp (Primrec.fst.comp hk)) hK
  have hs₁ := primrec_phaseBoundCode.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hk))) hK
  have hs₂ := primrec_phaseBoundCode.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hk))) hK
  have hcapBound := primrec_ratLtCode.comp hcap (primrec_ratMulCode.comp ha (primrec_ratMulCode.comp hd hd))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (primrec_ratLtCode.comp (Primrec.const _) ha) (primrec_ratLeCode.comp hK hN₁))
      hs₀) hs₁) hs₂) hcapBound) hw

private theorem etaExteriorFloorMembers_encode (a cap : ℚ) (k : Fin 3 → ℚ) (S : List Index) (N : ℕ) :
    (etaCubeModesCode N).all (fun n => decide (n ∈ S.map encodeMode) ||
      ratLtCode (encode (0 : ℚ))
        (etaExteriorWeightCode (encode a,encode cap,encodePhase (fun i => QuadraticAlgebra.C (k i)),n))) = true ↔
    ∀ n : (RationalTensor.cube N \ S.toFinset : Finset Index),
      0 < rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n.val := by
  have hm (n : Index) : encodeMode n ∈ S.map encodeMode ↔ n ∈ S := by
    simp [List.mem_map,encodeMode_injective.eq_iff]
  rw [List.all_eq_true]
  constructor
  · intro h n
    obtain ⟨hcube,hS⟩ := Finset.mem_sdiff.mp n.property
    have hh := h (encodeMode n.val) ((etaCubeModesCode_mem_iff _ _).mpr ⟨n.val,hcube,rfl⟩)
    have hs : n.val ∉ S := by simpa using hS
    simpa only [hm,hs,decide_false,Bool.false_or,etaExteriorWeightCode_encode,ratLtCode_encode,
      decide_eq_true_eq] using hh
  · intro h c hc
    obtain ⟨n,hcube,rfl⟩ := (etaCubeModesCode_mem_iff _ _).mp hc
    by_cases hS : n ∈ S
    · simp [hm,hS]
    · have he := h ⟨n,Finset.mem_sdiff.mpr ⟨hcube,by simpa using hS⟩⟩
      simpa only [hm,hS,decide_false,Bool.false_or,etaExteriorWeightCode_encode,ratLtCode_encode,
        decide_eq_true_eq] using he

/-- Exact agreement with the source guard, including every retained or
exterior label at the boundary of the test cube. -/
theorem etaExteriorFloorCode_encode (a cap : ℚ) (k : Fin 3 → ℚ) (S : List Index) (N : ℕ) (K : ℚ) :
    etaExteriorFloorCode (encode a,encode cap,encodePhase (fun i => QuadraticAlgebra.C (k i)),
      S.map encodeMode,N,encode K) =
    rationalExteriorFloorPasses a 0 cap k (fun _ => 0) S.toFinset N K := by
  apply Bool.eq_iff_iff.mpr
  have hmem := etaExteriorFloorMembers_encode a cap k S N
  simp only [encodePhase,GaussianRat.encodeCode,QuadraticAlgebra.re_C] at hmem
  have hk : (|k 0| ≤ K ∧ |k 1| ≤ K ∧ |k 2| ≤ K) ↔ ∀ i, |k i| ≤ K := by
    constructor
    · rintro ⟨h₀,h₁,h₂⟩ i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    · exact fun h => ⟨h 0,h 1,h 2⟩
  simp only [etaExteriorFloorCode,encodePhase,GaussianRat.encodeCode,QuadraticAlgebra.re_C,
    rationalNatCode_encode,Nat.cast_add,Nat.cast_one,ratSubCode_encode,ratMulCode_encode,
    phaseBoundCode_encode,ratLeCode_encode,ratLtCode_encode,Bool.and_eq_true,decide_eq_true_eq,
    hmem,rationalExteriorFloorPasses,zero_mul,zero_add,pow_two,← and_assoc]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨ha,hK⟩,h₀⟩,h₁⟩,h₂⟩,hcap⟩,hm⟩
    exact ⟨⟨⟨⟨ha,hK⟩,hk.mp ⟨h₀,h₁,h₂⟩⟩,hcap⟩,hm⟩
  · rintro ⟨⟨⟨⟨ha,hK⟩,hall⟩,hcap⟩,hm⟩
    obtain ⟨h₀,h₁,h₂⟩ := hk.mpr hall
    exact ⟨⟨⟨⟨⟨⟨ha,hK⟩,h₀⟩,h₁⟩,h₂⟩,hcap⟩,hm⟩

abbrev DecodedExteriorFloorInput := ℕ × ℕ × PhaseCode × ℕ × ℕ × ℕ

/-- Decode the standard retained-set code before applying the exterior guard. -/
def etaDecodedExteriorFloorCode (x : DecodedExteriorFloorInput) : Option Bool :=
  let (a,cap,k,s,N,K) := x
  (decodePencilModes s).map (fun S => etaExteriorFloorCode (a,cap,k,S,N,K))

theorem primrec_etaDecodedExteriorFloorCode : Primrec etaDecodedExteriorFloorCode := by
  let X := DecodedExteriorFloorInput
  let Y := X × List ModeCode
  have h₂ : Primrec (fun y : Y => y.1.2) := Primrec.snd.comp Primrec.fst
  have h₃ : Primrec (fun y : Y => y.1.2.2) := Primrec.snd.comp h₂
  have h₅ : Primrec (fun y : Y => y.1.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp h₃)
  have hcalc : Primrec₂ (fun (x : X) (S : List ModeCode) =>
      etaExteriorFloorCode (x.1,x.2.1,x.2.2.1,S,x.2.2.2.2.1,x.2.2.2.2.2)) :=
    (primrec_etaExteriorFloorCode.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp h₂).pair ((Primrec.fst.comp h₃).pair (Primrec.snd.pair h₅))))).to₂
  exact Primrec.option_map (primrec_decodePencilModes.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hcalc

theorem etaDecodedExteriorFloorCode_eq (a cap : ℚ) (k : Fin 3 → ℚ) (N : ℕ) (K : ℚ)
    {s : ℕ} {S : Finset Index} (h : decode (α := Finset Index) s = some S) :
    etaDecodedExteriorFloorCode (encode a,encode cap,encodePhase (fun i => QuadraticAlgebra.C (k i)),s,N,encode K) =
      some (rationalExteriorFloorPasses a 0 cap k (fun _ => 0) S N K) := by
  let e := (Encodable.fintypeEquivFin (α := S)).symm
  let L := List.ofFn (fun i => (e i).val)
  have he : encodeModes (fun i => (e i).val) = L.map encodeMode := by
    simp [encodeModes,L,Function.comp_def]
  have hL : L.toFinset = S := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hn)
      exact hi ▸ (e i).property
    · intro hn
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr
        ⟨e.symm ⟨n,hn⟩,congrArg Subtype.val (e.apply_symm_apply ⟨n,hn⟩)⟩)
  simp only [etaDecodedExteriorFloorCode,decodePencilModes_eq_of_decode h,Option.map_some]
  rw [he,etaExteriorFloorCode_encode,hL]

end PeriodicAcoustic.Inertia.R159
