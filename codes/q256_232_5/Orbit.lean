import Quantum
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
namespace Orbit

theorem shuffle (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  simp only [Nat.xor_assoc]
  rw [← Nat.xor_assoc b c d,Nat.xor_comm b c,Nat.xor_assoc]

-- A linear byte operator given by its eight basis images.
def lin : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | b::bs, i, x => (if x.testBit i then b else 0) ^^^ lin bs (i+1) x

theorem linX (bs : List Nat) (i x y : Nat) :
    lin bs i (x ^^^ y) = lin bs i x ^^^ lin bs i y := by
  induction bs generalizing i with
  | nil => simp [lin]
  | cons b bs ih =>
    simp only [lin,Nat.testBit_xor,ih]
    rw [shuffle (if x.testBit i then b else 0) (lin bs (i+1) x) (if y.testBit i then b else 0)]
    cases x.testBit i <;> cases y.testBit i <;> simp

def twice (x : Nat) := if x < 128 then 2*x else (2*x) ^^^ 285
def power : Nat → Nat
  | 0 => 1
  | n+1 => twice (power n)
def alpha (n : Nat) := power (n%255)
def basis (n : Nat) := (List.range 8).map (fun i => alpha (n+i))
def smallBasis := [1,alpha 85,alpha 17,alpha 102]
def encode4 (x : Nat) := ((List.range 16).find? fun i => lin smallBasis 0 i == x).getD 0
def highBasis := ([51,136,68,153].map (fun e => encode4 (alpha e))) ++ [16,32,64,128]
abbrev S := Nat × Nat × Nat
def cut (x : Nat) : S := (x &&& 255,(x >>> 8) &&& 255,x >>> 16)
def plus (x y : S) : S := (x.1 ^^^ y.1,x.2.1 ^^^ y.2.1,x.2.2 ^^^ y.2.2)
def move (x : S) : S := (lin (basis 3) 0 x.1,lin (basis 147) 0 x.2.1,lin highBasis 0 x.2.2)
theorem linear (x y : S) : move (plus x y) = plus (move x) (move y) := by
  simp only [move,plus,linX]

-- Byte clocks. The tables are definitions, not external input.
def table (n : Nat) := (List.range 255).foldl (fun w i =>
    w ||| ((i/3) <<< (8 * alpha (n*(i/3)+i%3)))) (0 : Nat)
def tick (n x : Nat) := (table n >>> (8*x)) &&& 255
def clock (x : S) := if x.1 = 0 then tick 147 x.2.1 else tick 3 x.1
def live (x : S) : Prop := x.1 ≠ 0 ∨ x.2.1 ≠ 0
def byteOK (n x : Nat) : Bool :=
  let y := lin (basis n) 0 x
  decide (y < 256 ∧ (y = 0 ↔ x = 0) ∧ tick n x < 85 ∧
          (x ≠ 0 → tick n y = (tick n x + 1)%85))

theorem clockTable : (List.range 256).all (fun x => byteOK 3 x && byteOK 147 x) = true := by
  decide +kernel

theorem advance (x : S) (hx : x.1 < 256) (hy : x.2.1 < 256) (h : live x) :
    live (move x) ∧ clock (move x) = (clock x + 1)%85 := by
  have xp := List.all_eq_true.mp clockTable _ (List.mem_range.mpr hx)
  have yp := List.all_eq_true.mp clockTable _ (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true] at xp yp
  have p := xp.1
  have q := yp.2
  simp only [byteOK,decide_eq_true_eq] at p q
  unfold live at h ⊢
  unfold clock
  by_cases z : x.1 = 0
  · have zero : (move x).1 = 0 := p.2.1.mpr z
    rw [ite_eq_left zero,ite_eq_left z]
    exact ⟨Or.inr (fun e => h.resolve_left (fun e => e z) (q.2.1.mp e)),
           q.2.2.2 (h.resolve_left (fun e => e z))⟩
  · have nz : (move x).1 ≠ 0 := mt p.2.1.mp z
    rw [ite_eq_right nz,ite_eq_right z]
    exact ⟨Or.inl nz,p.2.2.2 z⟩

-- j=3*block+Pauli index, 9..11 are parity, 12 is identity.
def vec (j i : Nat) : Nat :=
  if j = 12 then 0 else
  let pos := if j < 9 then 85*(j/3)+i%85 else 255
  let f := j%3+1
  ((f%2) <<< pos) ||| ((f/2) <<< (256+pos))
def atom (j i : Nat) := cut (Cert.syndrome (vec j (i%85)))

theorem atoms : (List.range 13).all (fun j => (List.range 85).all fun i =>
    decide (atom j (i+1) = move (atom j i))) = true := by decide +kernel

theorem atomStep (j i : Nat) (hj : j < 13) : atom j (i+1) = move (atom j i) := by
  have h := List.all_eq_true.mp atoms _ (List.mem_range.mpr hj)
  have t := of_decide_eq_true (List.all_eq_true.mp h (i%85) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  unfold atom at *
  rw [show (i%85+1)%85 = (i+1)%85 by omega, Nat.mod_mod] at t
  exact t

abbrev Rep := Nat × Nat × Nat
def sig (r : Rep) (i : Nat) := plus (atom r.1 i) (atom r.2.1 (i+r.2.2))
def reps : List Rep :=
  ((List.range 9).flatMap fun a =>
    ((List.range 9).flatMap fun b =>
      if a/3 = b/3 then (List.range 42).map fun t => (a,b,t+1)
      else if a/3 < b/3 then (List.range 85).map fun t => (a,b,t)
      else []) ++ (List.range 4).map (fun j => (a,9+j,0))) ++
    (List.range 4).map (fun j => (12,9+j,0))

def ok (r : Rep) := decide (r.1 < 13 ∧ r.2.1 < 13 ∧
  (r.1 < 9 ↔ (sig r 0).1 ≠ 0 ∨ (sig r 0).2.1 ≠ 0))
theorem census : reps.length = 3469 ∧ reps.all ok = true ∧ 3465*85+4 = 294529 := by
  decide +kernel

theorem valid (r : Rep) (h : r ∈ reps) : r.1 < 13 ∧ r.2.1 < 13 ∧ (r.1 < 9 ↔ live (sig r 0)) := by
  have t := List.all_eq_true.mp census.2.1 r h
  simp only [ok,decide_eq_true_eq] at t
  exact t

theorem step (r : Rep) (h : r ∈ reps) (i : Nat) : sig r (i+1) = move (sig r i) := by
  obtain ⟨ha,hb,_⟩ := valid r h
  unfold sig
  rw [linear,show i+1+r.2.2 = i+r.2.2+1 by omega,atomStep _ _ ha,atomStep _ _ hb]

theorem cycleSig (r : Rep) (i : Nat) : sig r i = sig r (i%85) := by
  unfold sig atom
  rw [Nat.mod_mod,show (i%85+r.2.2)%85 = (i+r.2.2)%85 by omega]

theorem phase (r : Rep) (hr : r ∈ reps) (hm : r.1 < 9) (i : Nat) :
    live (sig r i) ∧ clock (sig r i) = (clock (sig r 0)+i)%85 := by
  have byte (x : Nat) : x &&& 255 < 2^8 := Nat.and_lt_two_pow x (by decide)
  have small (i : Nat) : (sig r i).1 < 256 ∧ (sig r i).2.1 < 256 := by
    unfold sig plus atom cut
    exact ⟨Nat.xor_lt_two_pow (n:=8) (byte _) (byte _), Nat.xor_lt_two_pow (n:=8) (byte _) (byte _)⟩
  induction i with
  | zero =>
    have c := small 0
    have bound (x : Nat) (hx : x < 256) : tick 3 x < 85 ∧ tick 147 x < 85 := by
      have t := List.all_eq_true.mp clockTable _ (List.mem_range.mpr hx)
      simp only [Bool.and_eq_true,byteOK,decide_eq_true_eq] at t
      exact ⟨t.1.2.2.1,t.2.2.2.1⟩
    refine ⟨(valid r hr).2.2.mp hm, (Nat.mod_eq_of_lt ?_).symm⟩
    unfold clock
    split
    · exact (bound _ c.2).2
    · exact (bound _ c.1).1
  | succ i ih =>
    have t := advance _ (small i).1 (small i).2 ih.1
    rw [step r hr]
    exact ⟨t.1,by rw [t.2,ih.2]; omega⟩

def pack (s : S) := s.1 + 256*(s.2.1 + 256*s.2.2)
def key (r : Rep) := pack (sig r ((85-clock (sig r 0))%85))
-- Structural radix certificate. Equal keys always follow the same branch.
def tiny : List Rep → Bool
  | [] => true
  | [_] => true
  | _::_::_ => false

def branch (n : Nat) (r : Rep) : Bool := ((key r >>> (23-n)) &&& 1) == 1

def apart : Nat → List Rep → Bool
  | 0, xs => tiny xs
  | n+1, xs => if tiny xs then true else
      apart n (xs.filter (branch n)) && apart n (xs.filter (fun r => !(branch n r)))

theorem separation : apart 24 reps = true := by decide +kernel

theorem singletonKey (xs : List Rep) (h : tiny xs = true) (a b : Rep)
    (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at ha
  | cons c cs =>
    cases cs with
    | nil => simp only [List.mem_singleton] at ha hb; exact ha.trans hb.symm
    | cons d ds => simp [tiny] at h

theorem lookup (n : Nat) (xs : List Rep) (h : apart n xs = true)
    (a b : Rep) (ha : a ∈ xs) (hb : b ∈ xs) (e : key a = key b) : a = b := by
  induction n generalizing xs with
  | zero => exact singletonKey xs h a b ha hb
  | succ n ih =>
    by_cases small : tiny xs = true
    · exact singletonKey xs small a b ha hb
    · simp only [apart,ite_eq_right small,Bool.and_eq_true] at h
      have eq : branch n a = branch n b := by unfold branch; rw [e]
      cases bit : branch n a with
      | true =>
        exact ih _ h.1 (List.mem_filter.mpr ⟨ha,bit⟩)
          (List.mem_filter.mpr ⟨hb,eq.symm.trans bit⟩)
      | false =>
        exact ih _ h.2 (List.mem_filter.mpr ⟨ha,by simp [bit]⟩)
          (List.mem_filter.mpr ⟨hb,by simp [← eq,bit]⟩)

def legal (r : Rep) (i : Nat) := r ∈ reps ∧ i < 85 ∧ (r.1 ≥ 9 → i = 0)

theorem align (r : Rep) (i : Nat) (h : legal r i) :
    (i + (85-clock (sig r i)))%85 = (85-clock (sig r 0))%85 := by
  by_cases hm : r.1 < 9
  · have p := (phase r h.1 hm i).2
    have q := (phase r h.1 hm 0).2
    omega
  · rw [h.2.2 (by omega),Nat.zero_add]

theorem inject (r s : Rep) (i j : Nat) (hr : legal r i) (hs : legal s j)
    (e : sig r i = sig s j) : r = s ∧ i = j := by
  have shift (n : Nat) : sig r (i+n) = sig s (j+n) := by
    induction n with
    | zero => exact e
    | succ n ih =>
      change sig r ((i+n)+1) = sig s ((j+n)+1)
      rw [step r hr.1,step s hs.1,ih]
  have t := shift (85-clock (sig r i))
  rw [cycleSig r,cycleSig s,align r i hr,e,align s j hs] at t
  have same := lookup 24 reps separation r s hr.1 hs.1 (congrArg pack t)
  subst s
  refine ⟨rfl,?_⟩
  by_cases hm : r.1 < 9
  · have a := (phase r hr.1 hm i).2
    have b := (phase r hs.1 hm j).2
    rw [e] at a
    have := hr.2.1
    have := hs.2.1
    omega
  · exact (hr.2.2 (by omega)).trans (hs.2.2 (by omega)).symm

open Cert

theorem foldAdd (x y j : Nat) : foldX (x ^^^ y) j = foldX x j ^^^ foldX y j := by
  unfold foldX
  rw [Nat.shiftRight_xor_distrib,shuffle]

theorem symAdd (x y r : Nat) : sym (x ^^^ y) r = sym x r ^^^ sym y r := by
  simp only [sym,dot,parity,Nat.and_xor_distrib_right,foldAdd]

theorem digit (a b u v : Nat) (hu : u < 2) (hv : v < 2) :
    2*(a ^^^ b)+(u ^^^ v) = (2*a+u) ^^^ (2*b+v) := by
  have huv : u ^^^ v < 2^1 := Nat.xor_lt_two_pow (n:=1) hu hv
  apply Nat.eq_of_testBit_eq
  intro i
  have bit (p q : Nat) (hq : q < 2) : (2*p+q).testBit i =
      (if i < 1 then q.testBit i else p.testBit (i-1)) :=
    Nat.testBit_two_pow_mul_add p (i:=1) hq i
  rw [Nat.testBit_xor (2*a+u) (2*b+v) i,bit _ _ huv,bit _ _ hu,bit _ _ hv]
  split <;> simp only [Nat.testBit_xor]

def syn (rows : List Nat) (x : Nat) := rows.foldr (fun r v => 2*v+sym x r) 0

theorem addRows (rows : List Nat) (x y : Nat) : syn rows (x ^^^ y) = syn rows x ^^^ syn rows y := by
  have bd (z r : Nat) : sym z r < 2 := by
    unfold sym dot parity
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2)
  induction rows with
  | nil => simp [syn]
  | cons r rs ih =>
    change 2*syn rs (x ^^^ y)+sym (x ^^^ y) r = (2*syn rs x+sym x r) ^^^ (2*syn rs y+sym y r)
    rw [ih,symAdd,digit _ _ _ _ (bd _ _) (bd _ _)]

theorem additive (x y : Nat) : syndrome (x ^^^ y) = syndrome x ^^^ syndrome y := addRows checks x y

def raw (r : Rep) (i : Nat) := vec r.1 i ^^^ vec r.2.1 (i+r.2.2)

theorem period (a i : Nat) : vec a (i%85) = vec a i := by simp only [vec,Nat.mod_mod]

theorem bridge (r : Rep) (i : Nat) : cut (syndrome (raw r i)) = sig r i := by
  simp only [raw,additive,sig,atom,period,cut,plus,Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right]

-- Local orientation is independent of syndrome values.
def directed (a i b j : Nat) : Prop :=
  (a < 9 ∧ b < 9 ∧ (a/3 < b/3 ∨ (a/3 = b/3 ∧ 0 < (j+85-i)%85 ∧ (j+85-i)%85 ≤ 42))) ∨
  (a < 9 ∧ 9 ≤ b ∧ b < 13) ∨ (a = 12 ∧ 9 ≤ b ∧ b < 13)

def ball (x : Nat) := ∃ a i b j : Nat, a < 13 ∧ i < 85 ∧ b < 13 ∧ j < 85 ∧
  (a < 9 ∨ b < 9 ∨ a = 12 ∨ b = 12) ∧
  (a < 9 → b < 9 → a/3 = b/3 → i ≠ j) ∧ x = vec a i ^^^ vec b j

theorem fixed (a i : Nat) (ha : 9 ≤ a) : vec a i = vec a 0 := by
  simp only [vec,ite_eq_right (show ¬a < 9 by omega)]

theorem oriented (a i b j : Nat) (hi : i < 85) (hj : j < 85) (h : directed a i b j) :
    ∃ r k, legal r k ∧ vec a i ^^^ vec b j = raw r k := by
  rcases h with ⟨ha,hb,hg⟩|⟨ha,hb,hu⟩|⟨ha,hb,hu⟩
  · let d := (j+85-i)%85
    refine ⟨(a,b,d),i,⟨?_,hi,fun hh => False.elim (Nat.not_le_of_lt ha hh)⟩,?_⟩
    · apply List.mem_append.mpr; left
      refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_append.mpr (Or.inl ?_)⟩
      refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,?_⟩
      by_cases eq : a/3 = b/3
      · rw [ite_eq_left eq]
        exact List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by unfold d; omega),by
          have : d-1+1 = d := by unfold d; omega
          rw [this]⟩
      · rw [ite_eq_right eq,ite_eq_left (show a/3 < b/3 by omega)]
        exact List.mem_map.mpr ⟨d,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
    · change vec a i ^^^ vec b j = vec a i ^^^ vec b (i+d)
      rw [← period b (i+d),show (i+d)%85 = j by unfold d; omega]
  · refine ⟨(a,b,0),i,⟨?_,hi,fun hh => False.elim (Nat.not_le_of_lt ha hh)⟩,?_⟩
    · apply List.mem_append.mpr; left
      refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_append.mpr (Or.inr ?_)⟩
      exact List.mem_map.mpr ⟨b-9,List.mem_range.mpr (by omega),by simp [show 9+(b-9)=b by omega]⟩
    · change vec a i ^^^ vec b j = vec a i ^^^ vec b i
      rw [fixed b j hb,fixed b i hb]
  · subst a
    refine ⟨(12,b,0),0,⟨?_,by decide,fun _ => rfl⟩,?_⟩
    · apply List.mem_append.mpr; right
      exact List.mem_map.mpr ⟨b-9,List.mem_range.mpr (by omega),by simp [show 9+(b-9)=b by omega]⟩
    · change vec 12 i ^^^ vec b j = vec 12 0 ^^^ vec b 0
      rw [fixed 12 i (by decide),fixed b j hb]

theorem coverage (x : Nat) (h : ball x) : ∃ r i, legal r i ∧ x = raw r i := by
  obtain ⟨a,i,b,j,ha,hi,hb,hj,hp,hd,rfl⟩ := h
  have dir : directed a i b j ∨ directed b j a i := by unfold directed; omega
  rcases dir with e|e
  · exact oriented _ _ _ _ hi hj e
  · rw [Nat.xor_comm]; exact oriented _ _ _ _ hj hi e

theorem unique (x y : Nat) (hx : ball x) (hy : ball y) (e : syndrome x = syndrome y) : x = y := by
  obtain ⟨r,i,hr,rfl⟩ := coverage _ hx
  obtain ⟨s,j,hs,rfl⟩ := coverage _ hy
  have t := congrArg cut e
  rw [bridge,bridge] at t
  obtain ⟨rfl,rfl⟩ := inject r s i j hr hs t
  rfl

def boundedFour (x : Nat) := ∃ u v, ball u ∧ ball v ∧ x = u ^^^ v

theorem pureLower (x : Nat) (h : boundedFour x) (zero : syndrome x = 0) : x = 0 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  rw [additive] at zero
  have e := congrArg (fun w => w ^^^ syndrome v) zero
  simp [Nat.xor_assoc] at e
  rw [unique u v hu hv e,Nat.xor_self]

theorem exactCertificate :
    (checks.length = 24 ∧ checks.all allZero = true) ∧ rightInverse = true ∧
    (∀ x, boundedFour x → syndrome x = 0 → x = 0) ∧
    (allZero Cert.a = true ∧ allZero Cert.b = true ∧ sym Cert.a Cert.b = 1 ∧
      five Cert.a = true ∧ five Cert.b = true) :=
  ⟨commutes,fullRankCertificate,pureLower,logicalPair⟩
end Orbit
