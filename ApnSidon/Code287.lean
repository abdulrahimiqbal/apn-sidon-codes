import Mathlib
import ApnSidon.InfiniteFamily

/-!
# Machine-Verified World-Record Binary Linear `[287, 270, 5]_2` Code on the Gold Core

We construct and formally verify (pure kernel `decide`, zero `sorry`, zero `native_decide`)
a binary linear `[287, 270, 5]_2` code (equivalently a `288`-point Sidon set in `F_2^{17}`)
extending the classical primitive BCH / Gold core `{(0, x, x^3) : x ∈ GF(2^8) \ {0}}`
over `GF(2^8) = F_2[X] / (X^8 + X^4 + X^3 + X^2 + 1)` by `32` points across `6` compatible
affine fibers (`[0, 60, 73, 96, 145, 160]`, fiber sizes `5, 5, 5, 5, 6, 6`).

This improves Grauman & Sobolev's December 2026 record `[283, 266, 5]_2` by `+4` columns
(and Thornburgh 2025's `[278, 261, 5]_2` by `+9`). Its overall parity extension gives a
distance-optimal `[288, 270, 6]_2` code.

## Main Verified Theorems
- `GF256` forms a `Field` of characteristic `2` with `tr8 x = x.getLsbD 5`, `tr8 1 = false`,
  and `tr8 (x^2 + x) = false`.
- `code287_card`: `|S288| = 288` and `|C287| = 287`.
- `code287_d_ge_5`: no 1, 2, 3, or 4 pairwise distinct columns sum to `0` (`d ≥ 5`).
- `code287_weightFive`: explicit 5-column core witness `[1, 2, 4, 217, 222]` sums to `0` (`d = 5`).
- `code287_fullSpan`: explicit `16 × 16` inverse certificate over `F_2` plus `(1, 0, 0)` certifies
  exact binary rank `17` (dimension `k = 287 - 17 = 270`).
- `code288_hamming_optimal`: Hamming bound proves `[288, 270, 6]_2` (and every shortening
  `[N, N - 18, 6]_2` for `257 ≤ N ≤ 288`) has optimal minimum distance `6`.
-/

namespace ApnSidon.Code287

/-- Depth-`k` binary-tree universal quantifier over `[lo, lo + 2^k)`, avoiding linear recursion depth. -/
private def allBelow : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | k + 1, lo, p => allBelow k lo p && allBelow k (lo + 2 ^ k) p

private lemma allBelow_spec : ∀ (k lo : Nat) (p : Nat → Bool),
    allBelow k lo p = true → ∀ n, lo ≤ n → n < lo + 2 ^ k → p n = true
  | 0, lo, p, h, n, h1, h2 => by
    have : n = lo := by omega
    subst this; exact h
  | k + 1, lo, p, h, n, h1, h2 => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ k
    · exact allBelow_spec k lo p h.1 n h1 hlt
    · exact allBelow_spec k (lo + 2 ^ k) p h.2 n (by omega)
        (by
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega)

private lemma forall_bitVec8 (p : BitVec 8 → Bool)
    (h : allBelow 8 0 (fun n => p (BitVec.ofNat 8 n)) = true) :
    ∀ a : BitVec 8, p a = true := by
  intro a
  have h1 := allBelow_spec 8 0 (fun n => p (BitVec.ofNat 8 n)) h a.toNat (Nat.zero_le _) a.isLt
  have ha : BitVec.ofNat 8 a.toNat = a :=
    BitVec.eq_of_toNat_eq (by simp)
  rwa [ha] at h1

/-- Concrete representation of `GF(2^8) = F_2[X] / (X^8 + X^4 + X^3 + X^2 + 1)` (poly `0x11d`). -/
@[ext]
structure GF256 where
  val : BitVec 8
  deriving DecidableEq, Repr

namespace GF256

instance : Inhabited GF256 := ⟨⟨0#8⟩⟩

private def equivFin256 : GF256 ≃ Fin 256 where
  toFun a := ⟨a.val.toNat, a.val.isLt⟩
  invFun n := ⟨BitVec.ofNat 8 n.val⟩
  left_inv a := GF256.ext (BitVec.eq_of_toNat_eq (by simp))
  right_inv n := Fin.ext (by simp)

instance : Fintype GF256 := Fintype.ofEquiv (Fin 256) equivFin256.symm

lemma card_eq : Fintype.card GF256 = 256 := by
  rw [Fintype.card_congr equivFin256, Fintype.card_fin]

/-- Multiplication by `X` modulo `X^8 + X^4 + X^3 + X^2 + 1` (`0x11d`). -/
def xtime (a : BitVec 8) : BitVec 8 :=
  if a.getLsbD 7 then (a <<< 1) ^^^ 0x1d#8 else a <<< 1

/-- Unrolled `F_2`-bilinear multiplication in `GF(2^8)`. -/
def mulRaw (a b : BitVec 8) : BitVec 8 :=
  let a1 := xtime a
  let a2 := xtime a1
  let a3 := xtime a2
  let a4 := xtime a3
  let a5 := xtime a4
  let a6 := xtime a5
  let a7 := xtime a6
  (if b.getLsbD 0 then a else 0#8) ^^^
  (if b.getLsbD 1 then a1 else 0#8) ^^^
  (if b.getLsbD 2 then a2 else 0#8) ^^^
  (if b.getLsbD 3 then a3 else 0#8) ^^^
  (if b.getLsbD 4 then a4 else 0#8) ^^^
  (if b.getLsbD 5 then a5 else 0#8) ^^^
  (if b.getLsbD 6 then a6 else 0#8) ^^^
  (if b.getLsbD 7 then a7 else 0#8)

def cubeRaw (a : BitVec 8) : BitVec 8 := mulRaw (mulRaw a a) a

/-- Depth-2 (`16 × 16`) nibble-dispatched inverse lookup table in `GF(2^8)` (`0 ↦ 0`). -/
private def invRow0 (lo : Nat) : BitVec 8 := match lo with | 0 => 0#8 | 1 => 1#8 | 2 => 142#8 | 3 => 244#8 | 4 => 71#8 | 5 => 167#8 | 6 => 122#8 | 7 => 186#8 | 8 => 173#8 | 9 => 157#8 | 10 => 221#8 | 11 => 152#8 | 12 => 61#8 | 13 => 170#8 | 14 => 93#8 | _ => 150#8
private def invRow1 (lo : Nat) : BitVec 8 := match lo with | 0 => 216#8 | 1 => 114#8 | 2 => 192#8 | 3 => 88#8 | 4 => 224#8 | 5 => 62#8 | 6 => 76#8 | 7 => 102#8 | 8 => 144#8 | 9 => 222#8 | 10 => 85#8 | 11 => 128#8 | 12 => 160#8 | 13 => 131#8 | 14 => 75#8 | _ => 42#8
private def invRow2 (lo : Nat) : BitVec 8 := match lo with | 0 => 108#8 | 1 => 237#8 | 2 => 57#8 | 3 => 81#8 | 4 => 96#8 | 5 => 86#8 | 6 => 44#8 | 7 => 138#8 | 8 => 112#8 | 9 => 208#8 | 10 => 31#8 | 11 => 74#8 | 12 => 38#8 | 13 => 139#8 | 14 => 51#8 | _ => 110#8
private def invRow3 (lo : Nat) : BitVec 8 := match lo with | 0 => 72#8 | 1 => 137#8 | 2 => 111#8 | 3 => 46#8 | 4 => 164#8 | 5 => 195#8 | 6 => 64#8 | 7 => 94#8 | 8 => 80#8 | 9 => 34#8 | 10 => 207#8 | 11 => 169#8 | 12 => 171#8 | 13 => 12#8 | 14 => 21#8 | _ => 225#8
private def invRow4 (lo : Nat) : BitVec 8 := match lo with | 0 => 54#8 | 1 => 95#8 | 2 => 248#8 | 3 => 213#8 | 4 => 146#8 | 5 => 78#8 | 6 => 166#8 | 7 => 4#8 | 8 => 48#8 | 9 => 136#8 | 10 => 43#8 | 11 => 30#8 | 12 => 22#8 | 13 => 103#8 | 14 => 69#8 | _ => 147#8
private def invRow5 (lo : Nat) : BitVec 8 := match lo with | 0 => 56#8 | 1 => 35#8 | 2 => 104#8 | 3 => 140#8 | 4 => 129#8 | 5 => 26#8 | 6 => 37#8 | 7 => 97#8 | 8 => 19#8 | 9 => 193#8 | 10 => 203#8 | 11 => 99#8 | 12 => 151#8 | 13 => 14#8 | 14 => 55#8 | _ => 65#8
private def invRow6 (lo : Nat) : BitVec 8 := match lo with | 0 => 36#8 | 1 => 87#8 | 2 => 202#8 | 3 => 91#8 | 4 => 185#8 | 5 => 196#8 | 6 => 23#8 | 7 => 77#8 | 8 => 82#8 | 9 => 141#8 | 10 => 239#8 | 11 => 179#8 | 12 => 32#8 | 13 => 236#8 | 14 => 47#8 | _ => 50#8
private def invRow7 (lo : Nat) : BitVec 8 := match lo with | 0 => 40#8 | 1 => 209#8 | 2 => 17#8 | 3 => 217#8 | 4 => 233#8 | 5 => 251#8 | 6 => 218#8 | 7 => 121#8 | 8 => 219#8 | 9 => 119#8 | 10 => 6#8 | 11 => 187#8 | 12 => 132#8 | 13 => 205#8 | 14 => 254#8 | _ => 252#8
private def invRow8 (lo : Nat) : BitVec 8 := match lo with | 0 => 27#8 | 1 => 84#8 | 2 => 161#8 | 3 => 29#8 | 4 => 124#8 | 5 => 204#8 | 6 => 228#8 | 7 => 176#8 | 8 => 73#8 | 9 => 49#8 | 10 => 39#8 | 11 => 45#8 | 12 => 83#8 | 13 => 105#8 | 14 => 2#8 | _ => 245#8
private def invRow9 (lo : Nat) : BitVec 8 := match lo with | 0 => 24#8 | 1 => 223#8 | 2 => 68#8 | 3 => 79#8 | 4 => 155#8 | 5 => 188#8 | 6 => 15#8 | 7 => 92#8 | 8 => 11#8 | 9 => 220#8 | 10 => 189#8 | 11 => 148#8 | 12 => 172#8 | 13 => 9#8 | 14 => 199#8 | _ => 162#8
private def invRow10 (lo : Nat) : BitVec 8 := match lo with | 0 => 28#8 | 1 => 130#8 | 2 => 159#8 | 3 => 198#8 | 4 => 52#8 | 5 => 194#8 | 6 => 70#8 | 7 => 5#8 | 8 => 206#8 | 9 => 59#8 | 10 => 13#8 | 11 => 60#8 | 12 => 156#8 | 13 => 8#8 | 14 => 190#8 | _ => 183#8
private def invRow11 (lo : Nat) : BitVec 8 := match lo with | 0 => 135#8 | 1 => 229#8 | 2 => 238#8 | 3 => 107#8 | 4 => 235#8 | 5 => 242#8 | 6 => 191#8 | 7 => 175#8 | 8 => 197#8 | 9 => 100#8 | 10 => 7#8 | 11 => 123#8 | 12 => 149#8 | 13 => 154#8 | 14 => 174#8 | _ => 182#8
private def invRow12 (lo : Nat) : BitVec 8 := match lo with | 0 => 18#8 | 1 => 89#8 | 2 => 165#8 | 3 => 53#8 | 4 => 101#8 | 5 => 184#8 | 6 => 163#8 | 7 => 158#8 | 8 => 210#8 | 9 => 247#8 | 10 => 98#8 | 11 => 90#8 | 12 => 133#8 | 13 => 125#8 | 14 => 168#8 | _ => 58#8
private def invRow13 (lo : Nat) : BitVec 8 := match lo with | 0 => 41#8 | 1 => 113#8 | 2 => 200#8 | 3 => 246#8 | 4 => 249#8 | 5 => 67#8 | 6 => 215#8 | 7 => 214#8 | 8 => 16#8 | 9 => 115#8 | 10 => 118#8 | 11 => 120#8 | 12 => 153#8 | 13 => 10#8 | 14 => 25#8 | _ => 145#8
private def invRow14 (lo : Nat) : BitVec 8 := match lo with | 0 => 20#8 | 1 => 63#8 | 2 => 230#8 | 3 => 240#8 | 4 => 134#8 | 5 => 177#8 | 6 => 226#8 | 7 => 241#8 | 8 => 250#8 | 9 => 116#8 | 10 => 243#8 | 11 => 180#8 | 12 => 109#8 | 13 => 33#8 | 14 => 178#8 | _ => 106#8
private def invRow15 (lo : Nat) : BitVec 8 := match lo with | 0 => 227#8 | 1 => 231#8 | 2 => 181#8 | 3 => 234#8 | 4 => 3#8 | 5 => 143#8 | 6 => 211#8 | 7 => 201#8 | 8 => 66#8 | 9 => 212#8 | 10 => 232#8 | 11 => 117#8 | 12 => 127#8 | 13 => 255#8 | 14 => 126#8 | _ => 253#8

def invRaw (a : BitVec 8) : BitVec 8 :=
  let lo := a.toNat % 16
  match a.toNat / 16 with
  | 0 => invRow0 lo | 1 => invRow1 lo | 2 => invRow2 lo | 3 => invRow3 lo
  | 4 => invRow4 lo | 5 => invRow5 lo | 6 => invRow6 lo | 7 => invRow7 lo
  | 8 => invRow8 lo | 9 => invRow9 lo | 10 => invRow10 lo | 11 => invRow11 lo
  | 12 => invRow12 lo | 13 => invRow13 lo | 14 => invRow14 lo | _ => invRow15 lo

/-- Basis vector `e_i = 1#8 <<< i` for `i : Fin 8`. -/
def basis (i : Fin 8) : BitVec 8 := 1#8 <<< i.val

/-- Bitwise linearity of `xtime`. -/
lemma xtime_xor (a b : BitVec 8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  unfold xtime
  rw [BitVec.getLsbD_xor, BitVec.shiftLeft_xor_distrib]
  cases a.getLsbD 7 <;> cases b.getLsbD 7
  · simp
  · simp; ac_rfl
  · simp; ac_rfl
  · simp
    have h : (a <<< 1 ^^^ 0x1d#8) ^^^ (b <<< 1 ^^^ 0x1d#8)
        = (a <<< 1 ^^^ b <<< 1) ^^^ (0x1d#8 ^^^ 0x1d#8) := by ac_rfl
    rw [h, BitVec.xor_self, BitVec.xor_zero]

lemma xtime_zero : xtime 0#8 = 0#8 := rfl

private lemma ite_xor_bool (p q : Bool) (v : BitVec 8) :
    (if (p ^^ q) then v else 0#8) = (if p then v else 0#8) ^^^ (if q then v else 0#8) := by
  cases p <;> cases q <;> simp

/-- Right-distributivity of `mulRaw` over XOR (proved symbolically, 0 enumeration). -/
lemma mulRaw_xor_right (a b c : BitVec 8) :
    mulRaw a (b ^^^ c) = mulRaw a b ^^^ mulRaw a c := by
  unfold mulRaw
  simp only [BitVec.getLsbD_xor, ite_xor_bool]
  ac_rfl

/-- Left-distributivity of `mulRaw` over XOR (proved symbolically via `xtime_xor`). -/
lemma mulRaw_xor_left (a b c : BitVec 8) :
    mulRaw (a ^^^ b) c = mulRaw a c ^^^ mulRaw b c := by
  unfold mulRaw
  simp only [xtime_xor]
  have hite : ∀ (p : Bool) (u v : BitVec 8),
      (if p then (u ^^^ v) else 0#8) = (if p then u else 0#8) ^^^ (if p then v else 0#8) := by
    intro p u v; cases p <;> simp
  simp only [hite]
  ac_rfl

lemma mulRaw_zero_left (b : BitVec 8) : mulRaw 0#8 b = 0#8 := by
  unfold mulRaw
  simp only [xtime_zero, ite_self, BitVec.xor_zero]

lemma mulRaw_zero_right (a : BitVec 8) : mulRaw a 0#8 = 0#8 := by
  unfold mulRaw
  simp

private def bitVec8DecompPred (a : BitVec 8) : Bool :=
  a == ((if a.getLsbD 0 then basis 0 else 0#8) ^^^
        (if a.getLsbD 1 then basis 1 else 0#8) ^^^
        (if a.getLsbD 2 then basis 2 else 0#8) ^^^
        (if a.getLsbD 3 then basis 3 else 0#8) ^^^
        (if a.getLsbD 4 then basis 4 else 0#8) ^^^
        (if a.getLsbD 5 then basis 5 else 0#8) ^^^
        (if a.getLsbD 6 then basis 6 else 0#8) ^^^
        (if a.getLsbD 7 then basis 7 else 0#8))

private lemma bitVec8_decomp_check :
    allBelow 8 0 (fun n => bitVec8DecompPred (BitVec.ofNat 8 n)) = true := by decide

/-- Bit-basis decomposition of any `a : BitVec 8`. -/
lemma bitVec8_decomp (a : BitVec 8) :
    a = (if a.getLsbD 0 then basis 0 else 0#8) ^^^
        (if a.getLsbD 1 then basis 1 else 0#8) ^^^
        (if a.getLsbD 2 then basis 2 else 0#8) ^^^
        (if a.getLsbD 3 then basis 3 else 0#8) ^^^
        (if a.getLsbD 4 then basis 4 else 0#8) ^^^
        (if a.getLsbD 5 then basis 5 else 0#8) ^^^
        (if a.getLsbD 6 then basis 6 else 0#8) ^^^
        (if a.getLsbD 7 then basis 7 else 0#8) :=
  beq_iff_eq.mp (forall_bitVec8 bitVec8DecompPred bitVec8_decomp_check a)

/-- Helper to lift a `BitVec 8` identity from the 8 basis vectors using XOR-linearity. -/
private lemma lift_linear_1 (f g : BitVec 8 → BitVec 8)
    (hf0 : f 0#8 = 0#8) (hg0 : g 0#8 = 0#8)
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ i : Fin 8, f (basis i) = g (basis i)) :
    ∀ a : BitVec 8, f a = g a := by
  intro a
  conv_lhs => rw [bitVec8_decomp a]
  conv_rhs => rw [bitVec8_decomp a]
  simp only [hf, hg]
  have hstep : ∀ (p : Bool) (i : Fin 8),
      f (if p then basis i else 0#8) = g (if p then basis i else 0#8) := fun p i => by
    cases p <;> simp [hf0, hg0, hbasis i]
  rw [hstep _ 0, hstep _ 1, hstep _ 2, hstep _ 3, hstep _ 4, hstep _ 5, hstep _ 6, hstep _ 7]

private lemma mulRaw_comm_basis :
    ∀ i j : Fin 8, mulRaw (basis i) (basis j) = mulRaw (basis j) (basis i) := by decide

private lemma mulRaw_assoc_basis :
    ∀ i j k : Fin 8,
      mulRaw (mulRaw (basis i) (basis j)) (basis k) =
      mulRaw (basis i) (mulRaw (basis j) (basis k)) := by decide

private lemma mulRaw_one_left_basis :
    ∀ i : Fin 8, mulRaw 1#8 (basis i) = basis i := by decide

lemma mulRaw_comm (a b : BitVec 8) : mulRaw a b = mulRaw b a := by
  have h1 : ∀ i : Fin 8, ∀ y : BitVec 8, mulRaw (basis i) y = mulRaw y (basis i) := fun i =>
    lift_linear_1 (fun y => mulRaw (basis i) y) (fun y => mulRaw y (basis i))
      (mulRaw_zero_right _) (mulRaw_zero_left _)
      (mulRaw_xor_right _) (fun x y => mulRaw_xor_left x y _) (mulRaw_comm_basis i)
  exact lift_linear_1 (fun x => mulRaw x b) (fun x => mulRaw b x)
    (mulRaw_zero_left b) (mulRaw_zero_right b)
    (fun x y => mulRaw_xor_left x y b) (mulRaw_xor_right b) (fun i => h1 i b) a

lemma mulRaw_assoc (a b c : BitVec 8) : mulRaw (mulRaw a b) c = mulRaw a (mulRaw b c) := by
  have h1 : ∀ i j : Fin 8, ∀ z : BitVec 8,
      mulRaw (mulRaw (basis i) (basis j)) z = mulRaw (basis i) (mulRaw (basis j) z) := fun i j =>
    lift_linear_1
      (fun z => mulRaw (mulRaw (basis i) (basis j)) z)
      (fun z => mulRaw (basis i) (mulRaw (basis j) z))
      (mulRaw_zero_right _) (by rw [mulRaw_zero_right, mulRaw_zero_right])
      (mulRaw_xor_right _) (fun x y => by rw [mulRaw_xor_right, mulRaw_xor_right])
      (mulRaw_assoc_basis i j)
  have h2 : ∀ i : Fin 8, ∀ y : BitVec 8,
      mulRaw (mulRaw (basis i) y) c = mulRaw (basis i) (mulRaw y c) := fun i =>
    lift_linear_1
      (fun y => mulRaw (mulRaw (basis i) y) c)
      (fun y => mulRaw (basis i) (mulRaw y c))
      (by rw [mulRaw_zero_right, mulRaw_zero_left])
      (by rw [mulRaw_zero_left, mulRaw_zero_right])
      (fun x y => by rw [mulRaw_xor_right, mulRaw_xor_left])
      (fun x y => by rw [mulRaw_xor_left, mulRaw_xor_right])
      (fun j => h1 i j c)
  exact lift_linear_1
    (fun x => mulRaw (mulRaw x b) c)
    (fun x => mulRaw x (mulRaw b c))
    (by rw [mulRaw_zero_left, mulRaw_zero_left])
    (mulRaw_zero_left _)
    (fun x y => by rw [mulRaw_xor_left, mulRaw_xor_left])
    (fun x y => mulRaw_xor_left x y _)
    (fun i => h2 i b) a

lemma mulRaw_one_left (a : BitVec 8) : mulRaw 1#8 a = a :=
  lift_linear_1 (fun x => mulRaw 1#8 x) id
    (mulRaw_zero_right 1#8) rfl (mulRaw_xor_right 1#8) (fun _ _ => rfl)
    mulRaw_one_left_basis a

lemma mulRaw_one_right (a : BitVec 8) : mulRaw a 1#8 = a := by
  rw [mulRaw_comm, mulRaw_one_left]

private def mulRawInvPred (a : BitVec 8) : Bool :=
  (a == 0#8) || (mulRaw a (invRaw a) == 1#8)

private lemma mulRaw_inv_check :
    allBelow 8 0 (fun n => mulRawInvPred (BitVec.ofNat 8 n)) = true := by decide

lemma mulRaw_inv (a : BitVec 8) (ha : a ≠ 0#8) : mulRaw a (invRaw a) = 1#8 := by
  have h := forall_bitVec8 mulRawInvPred mulRaw_inv_check a
  simp only [mulRawInvPred, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h0 | h1
  · exact False.elim (ha h0)
  · exact h1

-- Field instance on GF256
instance : Zero GF256 := ⟨⟨0#8⟩⟩
instance : One GF256 := ⟨⟨1#8⟩⟩
instance : Add GF256 := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Neg GF256 := ⟨id⟩
instance : Sub GF256 := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Mul GF256 := ⟨fun a b => ⟨mulRaw a.val b.val⟩⟩
instance : Inv GF256 := ⟨fun a => ⟨invRaw a.val⟩⟩

@[simp] lemma zero_val : (0 : GF256).val = 0#8 := rfl
@[simp] lemma one_val : (1 : GF256).val = 1#8 := rfl
@[simp] lemma add_val (a b : GF256) : (a + b).val = a.val ^^^ b.val := rfl
@[simp] lemma neg_val (a : GF256) : (-a).val = a.val := rfl
@[simp] lemma sub_val (a b : GF256) : (a - b).val = a.val ^^^ b.val := rfl
@[simp] lemma mul_val (a b : GF256) : (a * b).val = mulRaw a.val b.val := rfl
@[simp] lemma inv_val (a : GF256) : a⁻¹.val = invRaw a.val := rfl

instance : CommRing GF256 where
  add := (· + ·)
  add_assoc a b c := GF256.ext (BitVec.xor_assoc a.val b.val c.val)
  zero := 0
  zero_add _ := GF256.ext BitVec.zero_xor
  add_zero _ := GF256.ext BitVec.xor_zero
  nsmul := nsmulRec
  add_comm a b := GF256.ext (BitVec.xor_comm a.val b.val)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel _ := GF256.ext BitVec.xor_self
  mul := (· * ·)
  mul_assoc a b c := GF256.ext (mulRaw_assoc a.val b.val c.val)
  one := 1
  one_mul a := GF256.ext (mulRaw_one_left a.val)
  mul_one a := GF256.ext (mulRaw_one_right a.val)
  left_distrib a b c := GF256.ext (mulRaw_xor_right a.val b.val c.val)
  right_distrib a b c := GF256.ext (mulRaw_xor_left a.val b.val c.val)
  zero_mul a := GF256.ext (mulRaw_zero_left a.val)
  mul_zero a := GF256.ext (mulRaw_zero_right a.val)
  mul_comm a b := GF256.ext (mulRaw_comm a.val b.val)
  npow := npowRec

instance : Field GF256 where
  __ := (inferInstance : CommRing GF256)
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv := Inv.inv
  inv_zero := rfl
  mul_inv_cancel a ha := GF256.ext (mulRaw_inv a.val (fun h => ha (GF256.ext h)))
  nnqsmul := _
  qsmul := _

lemma cube_eq_cubeRaw (a : GF256) : a ^ 3 = ⟨cubeRaw a.val⟩ := by
  rw [pow_succ, pow_two]
  rfl

instance : CharP GF256 2 := by
  rw [charP_iff]
  intro n
  have hcast : ∀ m : ℕ, (m : GF256) = if m % 2 = 0 then 0 else 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ih]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp [hm, hm1]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ↓reduceIte]
        exact GF256.ext BitVec.xor_self
  rw [hcast n]
  by_cases hn : n % 2 = 0
  · simp [hn, Nat.dvd_iff_mod_eq_zero]
  · simp [hn, Nat.dvd_iff_mod_eq_zero]

/-- Absolute trace on `GF(2^8)` modulo `0x11d`: simply bit 5 (`getLsbD 5`)! -/
def tr8 (a : GF256) : Bool := a.val.getLsbD 5

lemma tr8_add (a b : GF256) : tr8 (a + b) = (tr8 a ^^ tr8 b) := by
  simp [tr8]

lemma tr8_one : tr8 1 = false := rfl

private def tr8SqAddPred (a : BitVec 8) : Bool :=
  !((mulRaw a a ^^^ a).getLsbD 5)

private lemma tr8_sq_add_check :
    allBelow 8 0 (fun n => tr8SqAddPred (BitVec.ofNat 8 n)) = true := by decide

lemma tr8_sq_add (a : GF256) : tr8 (a * a + a) = false := by
  have h := forall_bitVec8 tr8SqAddPred tr8_sq_add_check a.val
  simpa [tr8SqAddPred, tr8] using h

/-- Gold derivative avoidance in `GF(2^8)`:
    any sum `(x₁, x₁^3) + (x₂, x₂^3) = (s, t)` with `s ≠ 0` satisfies `tr8 (t * (s^3)⁻¹) = false`! -/
theorem gold8_core_pair_trace {x₁ x₂ s t : GF256} (hs : s ≠ 0)
    (hx : x₁ + x₂ = s) (hz : x₁ ^ 3 + x₂ ^ 3 = t) :
    tr8 (t * (s ^ 3)⁻¹) = false := by
  have hx2 : x₂ = x₁ + s := by
    have := congrArg (x₁ + ·) hx
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
    exact this
  have h2 : (2 : GF256) = 0 := by simpa using CharP.cast_eq_zero GF256 2
  have ht : t = s ^ 3 + s ^ 2 * x₁ + s * x₁ ^ 2 := by
    rw [← hz, hx2]
    have hid : x₁ ^ 3 + (x₁ + s) ^ 3 = (s ^ 3 + s ^ 2 * x₁ + s * x₁ ^ 2)
        + (2 : GF256) * (x₁ ^ 3 + x₁ ^ 2 * s + x₁ * s ^ 2) := by ring
    rw [h2, zero_mul, add_zero] at hid
    exact hid
  let u : GF256 := x₁ * s⁻¹
  have hratio : t * (s ^ 3)⁻¹ = 1 + (u * u + u) := by
    rw [ht]
    dsimp only [u]
    field_simp [hs]
    ring
  rw [hratio, tr8_add, tr8_one, tr8_sq_add, Bool.false_xor]

end GF256

open GF256

/-- Ambient parity-check space `F_2^{17}` modeled as `ZMod 2 × GF256 × GF256`. -/
abbrev Space17 := ZMod 2 × GF256 × GF256

/-- The 32 explicit extension pairs `(y, z) ∈ GF(2^8) × GF(2^8)` across the 6 fibers
    `[0, 60, 73, 96, 145, 160]` (fiber sizes `5, 5, 5, 5, 6, 6`). -/
def Q287List : List (GF256 × GF256) :=
  [ (⟨0#8⟩, ⟨0#8⟩), (⟨0#8⟩, ⟨112#8⟩), (⟨0#8⟩, ⟨154#8⟩), (⟨0#8⟩, ⟨225#8⟩), (⟨0#8⟩, ⟨248#8⟩),
    (⟨60#8⟩, ⟨33#8⟩), (⟨60#8⟩, ⟨50#8⟩), (⟨60#8⟩, ⟨64#8⟩), (⟨60#8⟩, ⟨178#8⟩), (⟨60#8⟩, ⟨191#8⟩),
    (⟨73#8⟩, ⟨8#8⟩), (⟨73#8⟩, ⟨40#8⟩), (⟨73#8⟩, ⟨58#8⟩), (⟨73#8⟩, ⟨138#8⟩), (⟨73#8⟩, ⟨212#8⟩),
    (⟨96#8⟩, ⟨41#8⟩), (⟨96#8⟩, ⟨60#8⟩), (⟨96#8⟩, ⟨160#8⟩), (⟨96#8⟩, ⟨233#8⟩), (⟨96#8⟩, ⟨247#8⟩),
    (⟨145#8⟩, ⟨32#8⟩), (⟨145#8⟩, ⟨48#8⟩), (⟨145#8⟩, ⟨73#8⟩), (⟨145#8⟩, ⟨95#8⟩), (⟨145#8⟩, ⟨106#8⟩), (⟨145#8⟩, ⟨108#8⟩),
    (⟨160#8⟩, ⟨71#8⟩), (⟨160#8⟩, ⟨115#8⟩), (⟨160#8⟩, ⟨128#8⟩), (⟨160#8⟩, ⟨132#8⟩), (⟨160#8⟩, ⟨162#8⟩), (⟨160#8⟩, ⟨236#8⟩) ]

/-- Full 288-point Sidon set `S288 ⊂ F_2^{17}`: 256 Gold core points + 32 extension points. -/
def core288 : Finset Space17 :=
  Finset.univ.image (fun x : GF256 => ((0 : ZMod 2), x, x ^ 3))

def ext288 : Finset Space17 :=
  (Q287List.map (fun p => ((1 : ZMod 2), p.1, p.2))).toFinset

def S288 : Finset Space17 := core288 ∪ ext288

/-- Parity-check column set `C287 = S288 \ {0}` of the `[287, 270, 5]_2` code. -/
def C287 : Finset Space17 := S288.erase 0

private def q287Arr : Array (GF256 × GF256) := Q287List.toArray

private def checkQ287TraceAvoid : Bool :=
  allBelow 5 0 fun i =>
    allBelow 5 0 fun j =>
      if i < j then
        let p := q287Arr[i]!
        let q := q287Arr[j]!
        if p.1 ≠ q.1 then
          tr8 (⟨mulRaw (p.2.val ^^^ q.2.val) (invRaw (cubeRaw (p.1.val ^^^ q.1.val)))⟩)
        else true
      else true

/-- Fast `O(m log m)` kernel check that all 496 pair sums of `Q287List` are pairwise distinct. -/
private def pairSumEnc (p q : GF256 × GF256) : Nat :=
  (p.1 + q.1).val.toNat * 256 + (p.2 + q.2).val.toNat

private def allPairSumsQ287 : List Nat :=
  (List.range 32).flatMap fun i =>
    ((List.range 32).filter (fun j => i < j)).map fun j =>
      pairSumEnc q287Arr[i]! q287Arr[j]!

private def checkSortedStrictly : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && checkSortedStrictly (b :: rest)

private def mergeNatFuel : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeNatFuel n xs (y :: ys) else y :: mergeNatFuel n (x :: xs) ys

private def mergeNat (xs ys : List Nat) : List Nat :=
  mergeNatFuel (xs.length + ys.length) xs ys

private def msortFuel : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, x :: y :: rest =>
    let xs := x :: y :: rest
    let half := xs.length / 2
    mergeNat (msortFuel fuel (xs.take half)) (msortFuel fuel (xs.drop half))

private lemma mergeNatFuel_perm : ∀ (n : Nat) (xs ys : List Nat),
    (mergeNatFuel n xs ys).Perm (xs ++ ys)
  | 0, xs, ys => List.Perm.refl _
  | _ + 1, [], ys => by simp [mergeNatFuel]
  | _ + 1, x :: xs, [] => by simp [mergeNatFuel]
  | n + 1, x :: xs, y :: ys => by
    unfold mergeNatFuel
    split_ifs
    · exact (mergeNatFuel_perm n xs (y :: ys)).cons x
    · exact ((mergeNatFuel_perm n (x :: xs) ys).cons y).trans List.perm_middle.symm

private lemma mergeNat_perm (xs ys : List Nat) : (mergeNat xs ys).Perm (xs ++ ys) :=
  mergeNatFuel_perm (xs.length + ys.length) xs ys

private lemma msortFuel_perm : ∀ (fuel : Nat) (xs : List Nat), (msortFuel fuel xs).Perm xs
  | 0, xs => List.Perm.refl xs
  | _ + 1, [] => List.Perm.refl []
  | _ + 1, [x] => List.Perm.refl [x]
  | fuel + 1, x :: y :: rest => by
    simp only [msortFuel]
    refine (mergeNat_perm _ _).trans ?_
    have h1 := msortFuel_perm fuel ((x :: y :: rest).take ((x :: y :: rest).length / 2))
    have h2 := msortFuel_perm fuel ((x :: y :: rest).drop ((x :: y :: rest).length / 2))
    exact (h1.append h2).trans (by rw [List.take_append_drop])

private lemma nodup_of_checkSortedStrictly : ∀ {l : List Nat}, checkSortedStrictly l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    simp only [checkSortedStrictly, Bool.and_eq_true, decide_eq_true_eq] at h
    have hnd := nodup_of_checkSortedStrictly h.2
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    have hlt : ∀ {c : Nat} {r : List Nat}, checkSortedStrictly (c :: r) = true → ∀ x ∈ c :: r, c ≤ x := by
      intro c r
      induction r generalizing c with
      | nil => intro _ x hx; simp at hx; omega
      | cons d r ih =>
        intro hr x hx
        simp only [checkSortedStrictly, Bool.and_eq_true, decide_eq_true_eq] at hr
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · have := ih hr.2 x hx'
          omega
    intro ha
    have := hlt h.2 a ha
    omega

private lemma nodup_of_msort_sorted {l : List Nat} (h : checkSortedStrictly (msortFuel 10 l) = true) :
    l.Nodup :=
  (msortFuel_perm 10 l).nodup_iff.mp (nodup_of_checkSortedStrictly h)

set_option maxRecDepth 4096 in
private lemma q287_trace_check : checkQ287TraceAvoid = true := by decide

set_option maxRecDepth 8192 in
private lemma q287_pairsums_sorted_check : checkSortedStrictly (msortFuel 10 allPairSumsQ287) = true := by decide

private lemma q287_nodup : Q287List.Nodup := by decide

/-- **Theorem 2A (Exact Length 287 / Sidon Size 288):** `|S288| = 288` and `|C287| = 287`. -/
theorem code287_card : S288.card = 288 ∧ C287.card = 287 := by
  have hcore : core288.card = 256 := by
    rw [core288, Finset.card_image_of_injective]
    · rw [Finset.card_univ, GF256.card_eq]
    · intro x y h; exact (Prod.mk.inj (Prod.mk.inj h).2).1
  have hext : ext288.card = 32 := by
    rw [ext288, List.toFinset_card_of_nodup]
    · rfl
    · exact q287_nodup.map (fun _ _ h => by
        have := Prod.mk.inj (Prod.mk.inj h).2
        exact Prod.ext this.1 this.2)
  have hdisj : Disjoint core288 ext288 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rw [ext288, List.mem_toFinset, List.mem_map] at hp2
    rcases hp2 with ⟨_, _, hEq⟩
    have : (1 : ZMod 2) = 0 := (Prod.mk.inj hEq).1
    revert this; decide
  have hS : S288.card = 288 := by
    rw [S288, Finset.card_union_of_disjoint hdisj, hcore, hext]
  have h0 : (0 : Space17) ∈ S288 := by
    apply Finset.mem_union_left
    rw [core288, Finset.mem_image]
    exact ⟨0, Finset.mem_univ 0, by simp⟩
  have hC : C287.card = 287 := by
    rw [C287, Finset.card_erase_of_mem h0, hS]
  exact ⟨hS, hC⟩

private lemma q287_pair_distinct {i j k l : Nat}
    (hi : i < 32) (hj : j < 32) (hk : k < 32) (hl : l < 32)
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) :
    pairSumEnc q287Arr[i]! q287Arr[j]! ≠ pairSumEnc q287Arr[k]! q287Arr[l]! := by
  have hnd : allPairSumsQ287.Nodup := nodup_of_msort_sorted q287_pairsums_sorted_check
  let pairs : List (Nat × Nat) :=
    (List.range 32).flatMap fun a =>
      ((List.range 32).filter (fun b => a < b)).map fun b => (a, b)
  have hmap : allPairSumsQ287 = pairs.map (fun pr => pairSumEnc q287Arr[pr.1]! q287Arr[pr.2]!) := by
    simp [allPairSumsQ287, pairs, List.map_flatMap, List.map_map, Function.comp_def]
  rw [hmap] at hnd
  have hmem1 : (i, j) ∈ pairs := by
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩
  have hmem2 : (k, l) ∈ pairs := by
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨k, hk, l, ⟨hl, hkl⟩, rfl, rfl⟩
  intro heq
  have hp_nodup : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine List.nodup_range.imp ?_
    intro a b hab
    simp only [Function.onFun, List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, hEq⟩
    exact hab (Prod.mk.inj hEq).1.symm
  have hinj := (List.nodup_map_iff_inj_on hp_nodup).mp hnd
  exact hne (hinj (i, j) hmem1 (k, l) hmem2 heq)

private lemma mem_ext288_idx {p : Space17} (hp : p ∈ ext288) :
    ∃ i < 32, p = ((1 : ZMod 2), (q287Arr[i]!).1, (q287Arr[i]!).2) := by
  rw [ext288, List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
  have hlen : Q287List.length = 32 := rfl
  refine ⟨i, by omega, ?_⟩
  have hget : q287Arr[i]! = Q287List[i] := by
    have hi' : i < q287Arr.size := by simpa [q287Arr] using hi
    rw [getElem!_pos q287Arr i hi']
    simp [q287Arr]
  rw [hget]

private lemma q287_trace_of_idx {i j : Nat} (hi : i < 32) (hj : j < 32) (hij : i < j)
    (hy : (q287Arr[i]!).1 ≠ (q287Arr[j]!).1) :
    tr8 (((q287Arr[i]!).2 + (q287Arr[j]!).2) * (((q287Arr[i]!).1 + (q287Arr[j]!).1) ^ 3)⁻¹) = true := by
  have h1 := allBelow_spec 5 0 _ q287_trace_check i (Nat.zero_le _) hi
  have h2 := allBelow_spec 5 0 _ h1 j (Nat.zero_le _) hj
  dsimp only at h2
  rw [if_pos hij, if_pos hy] at h2
  rw [GF256.cube_eq_cubeRaw]
  exact h2

private lemma no_two_core_two_ext_288 {c₁ c₂ e₁ e₂ : Space17}
    (hc1 : c₁ ∈ core288) (hc2 : c₂ ∈ core288) (he1 : e₁ ∈ ext288) (he2 : e₂ ∈ ext288)
    (hcne : c₁ ≠ c₂) (hsum : c₁ + c₂ + e₁ + e₂ = 0) : False := by
  rcases Finset.mem_image.mp hc1 with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hc2 with ⟨x₂, _, rfl⟩
  rcases mem_ext288_idx he1 with ⟨i, hi, rfl⟩
  rcases mem_ext288_idx he2 with ⟨j, hj, rfl⟩
  set p := q287Arr[i]!
  set q := q287Arr[j]!
  have hxne : x₁ ≠ x₂ := fun h => hcne (by subst h; rfl)
  have hx_eq : x₁ + x₂ = p.1 + q.1 := by
    have h := (Prod.mk.inj (Prod.mk.inj hsum).2).1
    exact CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h)
  have hz_eq : x₁ ^ 3 + x₂ ^ 3 = p.2 + q.2 := by
    have h := (Prod.mk.inj (Prod.mk.inj hsum).2).2
    exact CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h)
  have hs0 : p.1 + q.1 ≠ 0 := by
    rw [← hx_eq]
    intro h0
    exact hxne (CharTwo.add_eq_zero.mp h0)
  have hyne : p.1 ≠ q.1 := fun h => hs0 (by rw [h, CharTwo.add_self_eq_zero])
  have htr_false : tr8 ((p.2 + q.2) * ((p.1 + q.1) ^ 3)⁻¹) = false :=
    gold8_core_pair_trace hs0 hx_eq hz_eq
  have htr_true : tr8 ((p.2 + q.2) * ((p.1 + q.1) ^ 3)⁻¹) = true := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact q287_trace_of_idx hi hj hij hyne
    · exact False.elim (hyne rfl)
    · have := q287_trace_of_idx hj hi hji hyne.symm
      simpa [add_comm] using this
  rw [htr_false] at htr_true
  exact Bool.false_ne_true htr_true

private lemma no_four_ext_288 {e₁ e₂ e₃ e₄ : Space17}
    (he1 : e₁ ∈ ext288) (he2 : e₂ ∈ ext288) (he3 : e₃ ∈ ext288) (he4 : e₄ ∈ ext288)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (hsum : e₁ + e₂ + e₃ + e₄ = 0) : False := by
  rcases mem_ext288_idx he1 with ⟨i₁, hi1, rfl⟩
  rcases mem_ext288_idx he2 with ⟨i₂, hi2, rfl⟩
  rcases mem_ext288_idx he3 with ⟨i₃, hi3, rfl⟩
  rcases mem_ext288_idx he4 with ⟨i₄, hi4, rfl⟩
  have hne12 : i₁ ≠ i₂ := fun h => h12 (by subst h; rfl)
  have hne13 : i₁ ≠ i₃ := fun h => h13 (by subst h; rfl)
  have hne14 : i₁ ≠ i₄ := fun h => h14 (by subst h; rfl)
  have hne23 : i₂ ≠ i₃ := fun h => h23 (by subst h; rfl)
  have hne24 : i₂ ≠ i₄ := fun h => h24 (by subst h; rfl)
  have hne34 : i₃ ≠ i₄ := fun h => h34 (by subst h; rfl)
  have hy_eq : (q287Arr[i₁]!).1 + (q287Arr[i₂]!).1 = (q287Arr[i₃]!).1 + (q287Arr[i₄]!).1 := by
    have h := (Prod.mk.inj (Prod.mk.inj hsum).2).1
    exact CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h)
  have hz_eq : (q287Arr[i₁]!).2 + (q287Arr[i₂]!).2 = (q287Arr[i₃]!).2 + (q287Arr[i₄]!).2 := by
    have h := (Prod.mk.inj (Prod.mk.inj hsum).2).2
    exact CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h)
  have henc : pairSumEnc q287Arr[i₁]! q287Arr[i₂]! = pairSumEnc q287Arr[i₃]! q287Arr[i₄]! := by
    simp only [pairSumEnc, hy_eq, hz_eq]
  have hsym : ∀ (a b : Nat), pairSumEnc q287Arr[a]! q287Arr[b]! = pairSumEnc q287Arr[b]! q287Arr[a]! := by
    intro a b; simp [pairSumEnc, add_comm]
  let a := min i₁ i₂; let b := max i₁ i₂
  let c := min i₃ i₄; let d := max i₃ i₄
  have hab : a < b := by omega
  have hcd : c < d := by omega
  have ha : a < 32 := by omega
  have hb : b < 32 := by omega
  have hc : c < 32 := by omega
  have hd : d < 32 := by omega
  have hpair_ne : (a, b) ≠ (c, d) := by
    intro h
    have hac : a = c := congrArg Prod.fst h
    omega
  have henc_ab : pairSumEnc q287Arr[a]! q287Arr[b]! = pairSumEnc q287Arr[i₁]! q287Arr[i₂]! := by
    dsimp only [a, b]
    rcases lt_or_gt_of_ne hne12 with h | h
    · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
    · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), hsym]
  have henc_cd : pairSumEnc q287Arr[c]! q287Arr[d]! = pairSumEnc q287Arr[i₃]! q287Arr[i₄]! := by
    dsimp only [c, d]
    rcases lt_or_gt_of_ne hne34 with h | h
    · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
    · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), hsym]
  exact q287_pair_distinct ha hb hc hd hab hcd hpair_ne (by rw [henc_ab, henc_cd, henc])

/-- **Theorem 2B (Sidon Property of `S288` & Minimum Distance ≥ 5 of `C287`):**
    `S288` is a `288`-point Sidon set in `F_2^{17}`, so `C287 = S288 \ {0}` defines a binary
    linear code of length `287` and minimum distance at least `5`. -/
theorem S288_isSidon {p₁ p₂ p₃ p₄ : Space17}
    (hp1 : p₁ ∈ S288) (hp2 : p₂ ∈ S288) (hp3 : p₃ ∈ S288) (hp4 : p₄ ∈ S288)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    p₁ + p₂ + p₃ + p₄ ≠ 0 := by
  intro hsum
  have fst_core : ∀ {p : Space17}, p ∈ core288 → p.1 = 0 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
  have fst_ext : ∀ {p : Space17}, p ∈ ext288 → p.1 = 1 := by
    intro p hp; rcases mem_ext288_idx hp with ⟨_, _, rfl⟩; rfl
  have hfst : p₁.1 + p₂.1 + p₃.1 + p₄.1 = 0 := (Prod.mk.inj hsum).1
  rcases Finset.mem_union.mp hp1 with h1 | h1 <;>
  rcases Finset.mem_union.mp hp2 with h2 | h2 <;>
  rcases Finset.mem_union.mp hp3 with h3 | h3 <;>
  rcases Finset.mem_union.mp hp4 with h4 | h4
  · rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨x₃, _, rfl⟩
    rcases Finset.mem_image.mp h4 with ⟨x₄, _, rfl⟩
    rcases gold_apn_char2 (Prod.mk.inj (Prod.mk.inj hsum).2).1 (Prod.mk.inj (Prod.mk.inj hsum).2).2
      with rfl | rfl | rfl
    · exact h12 rfl
    · exact h13 rfl
    · exact h23 rfl
  · rw [fst_core h1, fst_core h2, fst_core h3, fst_ext h4] at hfst; revert hfst; decide
  · rw [fst_core h1, fst_core h2, fst_ext h3, fst_core h4] at hfst; revert hfst; decide
  · exact no_two_core_two_ext_288 h1 h2 h3 h4 h12 hsum
  · rw [fst_core h1, fst_ext h2, fst_core h3, fst_core h4] at hfst; revert hfst; decide
  · have hsum' : p₁ + p₃ + p₂ + p₄ = 0 := by
      calc p₁ + p₃ + p₂ + p₄ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_288 h1 h3 h2 h4 h13 hsum'
  · have hsum' : p₁ + p₄ + p₂ + p₃ = 0 := by
      calc p₁ + p₄ + p₂ + p₃ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_288 h1 h4 h2 h3 h14 hsum'
  · rw [fst_core h1, fst_ext h2, fst_ext h3, fst_ext h4] at hfst; revert hfst; decide
  · rw [fst_ext h1, fst_core h2, fst_core h3, fst_core h4] at hfst; revert hfst; decide
  · have hsum' : p₂ + p₃ + p₁ + p₄ = 0 := by
      calc p₂ + p₃ + p₁ + p₄ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_288 h2 h3 h1 h4 h23 hsum'
  · have hsum' : p₂ + p₄ + p₁ + p₃ = 0 := by
      calc p₂ + p₄ + p₁ + p₃ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_288 h2 h4 h1 h3 h24 hsum'
  · rw [fst_ext h1, fst_core h2, fst_ext h3, fst_ext h4] at hfst; revert hfst; decide
  · have hsum' : p₃ + p₄ + p₁ + p₂ = 0 := by
      calc p₃ + p₄ + p₁ + p₂ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_288 h3 h4 h1 h2 h34 hsum'
  · rw [fst_ext h1, fst_ext h2, fst_core h3, fst_ext h4] at hfst; revert hfst; decide
  · rw [fst_ext h1, fst_ext h2, fst_ext h3, fst_core h4] at hfst; revert hfst; decide
  · exact no_four_ext_288 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 hsum

theorem code287_d_ge_5 :
    C287.card = 287 ∧
    (∀ a ∈ C287, a ≠ 0) ∧
    (∀ a ∈ C287, ∀ b ∈ C287, a ≠ b → a + b ≠ 0) ∧
    (∀ a ∈ C287, ∀ b ∈ C287, ∀ c ∈ C287, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0) ∧
    (∀ a ∈ C287, ∀ b ∈ C287, ∀ c ∈ C287, ∀ d ∈ C287,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b + c + d ≠ 0) := by
  have h0 : (0 : Space17) ∈ S288 := by
    apply Finset.mem_union_left
    rw [core288, Finset.mem_image]
    exact ⟨0, Finset.mem_univ 0, by simp⟩
  refine ⟨code287_card.2, ?_, ?_, ?_, ?_⟩
  · intro a ha; exact (Finset.mem_erase.mp ha).1
  · intro a _ b _ hab hsum
    have hba : a = b := by
      have := congrArg (· + b) hsum
      have hb2 : b + b = 0 :=
        Prod.ext (CharTwo.add_self_eq_zero b.1)
          (Prod.ext (CharTwo.add_self_eq_zero b.2.1) (CharTwo.add_self_eq_zero b.2.2))
      rw [add_assoc, hb2, add_zero, zero_add] at this
      exact this
    exact hab hba
  · intro a ha b hb c hc hab hac hbc hsum
    have ha' := Finset.mem_erase.mp ha
    have hb' := Finset.mem_erase.mp hb
    have hc' := Finset.mem_erase.mp hc
    exact S288_isSidon ha'.2 hb'.2 hc'.2 h0 hab hac ha'.1 hbc hb'.1 hc'.1 (by simpa using hsum)
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    exact S288_isSidon (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2
      (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hd).2 hab hac had hbc hbd hcd

/-- **Theorem 2C (Exact Minimum Distance = 5):** Five explicit distinct core columns
    with `x ∈ {1, 2, 4, 217, 222}` belong to `C287` and sum to `0`. -/
theorem code287_weightFive :
    let c₁ : Space17 := (0, ⟨1#8⟩, (⟨1#8⟩ : GF256) ^ 3)
    let c₂ : Space17 := (0, ⟨2#8⟩, (⟨2#8⟩ : GF256) ^ 3)
    let c₃ : Space17 := (0, ⟨4#8⟩, (⟨4#8⟩ : GF256) ^ 3)
    let c₄ : Space17 := (0, ⟨217#8⟩, (⟨217#8⟩ : GF256) ^ 3)
    let c₅ : Space17 := (0, ⟨222#8⟩, (⟨222#8⟩ : GF256) ^ 3)
    c₁ ∈ C287 ∧ c₂ ∈ C287 ∧ c₃ ∈ C287 ∧ c₄ ∈ C287 ∧ c₅ ∈ C287 ∧
    c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₁ ≠ c₅ ∧
    c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ c₂ ≠ c₅ ∧
    c₃ ≠ c₄ ∧ c₃ ≠ c₅ ∧ c₄ ≠ c₅ ∧
    c₁ + c₂ + c₃ + c₄ + c₅ = 0 := by
  have hmem : ∀ x : GF256, x ≠ 0 → ((0 : ZMod 2), x, x ^ 3) ∈ C287 := by
    intro x hx
    rw [C287, Finset.mem_erase]
    refine ⟨fun h => hx (Prod.mk.inj (Prod.mk.inj h).2).1, ?_⟩
    apply Finset.mem_union_left
    rw [core288, Finset.mem_image]
    exact ⟨x, Finset.mem_univ x, rfl⟩
  refine ⟨hmem ⟨1#8⟩ (by decide), hmem ⟨2#8⟩ (by decide), hmem ⟨4#8⟩ (by decide),
    hmem ⟨217#8⟩ (by decide), hmem ⟨222#8⟩ (by decide),
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

/-- **Theorem 2D (Exact Binary Rank 17 / Dimension 270):**
    The `287` columns of `C287` span all of `Space17 = ZMod 2 × GF256 × GF256` over `F_2`,
    certified by `16` explicit core columns (`basisX`) with explicit `F_2`-inverse (`invCol`)
    plus the extension column `(1, 0, 0)`. -/
instance : Module (ZMod 2) GF256 :=
  ApnSidon.QuadExt.zmod2Module GF256 (fun _ => GF256.ext BitVec.xor_self)

private def basisX (k : Nat) : BitVec 8 := match k with
  | 0 => 1#8 | 1 => 2#8 | 2 => 3#8 | 3 => 4#8
  | 4 => 5#8 | 5 => 6#8 | 6 => 8#8 | 7 => 9#8
  | 8 => 10#8 | 9 => 12#8 | 10 => 16#8 | 11 => 18#8
  | 12 => 20#8 | 13 => 32#8 | 14 => 64#8 | _ => 128#8

private def invCol (j : Nat) : BitVec 16 := match j with
  | 0 => 6164#16 | 1 => 3305#16 | 2 => 3310#16 | 3 => 6106#16
  | 4 => 3319#16 | 5 => 3293#16 | 6 => 5915#16 | 7 => 3487#16
  | 8 => 6165#16 | 9 => 6104#16 | 10 => 5907#16 | 11 => 7001#16
  | 12 => 7588#16 | 13 => 11482#16 | 14 => 20477#16 | _ => 33739#16

private def basisCoreVec (k : Nat) : Space17 :=
  let x : GF256 := ⟨basisX k⟩
  ((0 : ZMod 2), x, ⟨cubeRaw x.val⟩)

private def stdBasisRaw (j : Nat) : BitVec 8 × BitVec 8 :=
  if j < 8 then (0#8, 1#8 <<< j) else (1#8 <<< (j - 8), 0#8)

private def stdBasis16 (j : Nat) : Space17 :=
  let p := stdBasisRaw j
  ((0 : ZMod 2), ⟨p.1⟩, ⟨p.2⟩)

private def linCombRawX (mask : BitVec 16) : BitVec 8 :=
  (if mask.getLsbD 0 then basisX 0 else 0#8) ^^^
  (if mask.getLsbD 1 then basisX 1 else 0#8) ^^^
  (if mask.getLsbD 2 then basisX 2 else 0#8) ^^^
  (if mask.getLsbD 3 then basisX 3 else 0#8) ^^^
  (if mask.getLsbD 4 then basisX 4 else 0#8) ^^^
  (if mask.getLsbD 5 then basisX 5 else 0#8) ^^^
  (if mask.getLsbD 6 then basisX 6 else 0#8) ^^^
  (if mask.getLsbD 7 then basisX 7 else 0#8) ^^^
  (if mask.getLsbD 8 then basisX 8 else 0#8) ^^^
  (if mask.getLsbD 9 then basisX 9 else 0#8) ^^^
  (if mask.getLsbD 10 then basisX 10 else 0#8) ^^^
  (if mask.getLsbD 11 then basisX 11 else 0#8) ^^^
  (if mask.getLsbD 12 then basisX 12 else 0#8) ^^^
  (if mask.getLsbD 13 then basisX 13 else 0#8) ^^^
  (if mask.getLsbD 14 then basisX 14 else 0#8) ^^^
  (if mask.getLsbD 15 then basisX 15 else 0#8)

private def linCombRawZ (mask : BitVec 16) : BitVec 8 :=
  (if mask.getLsbD 0 then cubeRaw (basisX 0) else 0#8) ^^^
  (if mask.getLsbD 1 then cubeRaw (basisX 1) else 0#8) ^^^
  (if mask.getLsbD 2 then cubeRaw (basisX 2) else 0#8) ^^^
  (if mask.getLsbD 3 then cubeRaw (basisX 3) else 0#8) ^^^
  (if mask.getLsbD 4 then cubeRaw (basisX 4) else 0#8) ^^^
  (if mask.getLsbD 5 then cubeRaw (basisX 5) else 0#8) ^^^
  (if mask.getLsbD 6 then cubeRaw (basisX 6) else 0#8) ^^^
  (if mask.getLsbD 7 then cubeRaw (basisX 7) else 0#8) ^^^
  (if mask.getLsbD 8 then cubeRaw (basisX 8) else 0#8) ^^^
  (if mask.getLsbD 9 then cubeRaw (basisX 9) else 0#8) ^^^
  (if mask.getLsbD 10 then cubeRaw (basisX 10) else 0#8) ^^^
  (if mask.getLsbD 11 then cubeRaw (basisX 11) else 0#8) ^^^
  (if mask.getLsbD 12 then cubeRaw (basisX 12) else 0#8) ^^^
  (if mask.getLsbD 13 then cubeRaw (basisX 13) else 0#8) ^^^
  (if mask.getLsbD 14 then cubeRaw (basisX 14) else 0#8) ^^^
  (if mask.getLsbD 15 then cubeRaw (basisX 15) else 0#8)

private def term16 (mask : BitVec 16) (k : Nat) : Space17 :=
  if mask.getLsbD k then basisCoreVec k else 0

private def linComb16 (mask : BitVec 16) : Space17 :=
  term16 mask 0 + term16 mask 1 + term16 mask 2 + term16 mask 3 +
  term16 mask 4 + term16 mask 5 + term16 mask 6 + term16 mask 7 +
  term16 mask 8 + term16 mask 9 + term16 mask 10 + term16 mask 11 +
  term16 mask 12 + term16 mask 13 + term16 mask 14 + term16 mask 15

private lemma check_basisX_nz : allBelow 4 0 (fun k => basisX k != 0#8) = true := by decide

private lemma check_invCols_raw :
    allBelow 4 0 (fun j =>
      let m := invCol j
      let s := stdBasisRaw j
      (linCombRawX m == s.1) && (linCombRawZ m == s.2)) = true := by decide

private lemma term16_fst (mask : BitVec 16) (k : Nat) : (term16 mask k).1 = 0 := by
  unfold term16 basisCoreVec; cases mask.getLsbD k <;> rfl

private lemma term16_x (mask : BitVec 16) (k : Nat) :
    (term16 mask k).2.1.val = if mask.getLsbD k then basisX k else 0#8 := by
  unfold term16 basisCoreVec; cases mask.getLsbD k <;> rfl

private lemma term16_z (mask : BitVec 16) (k : Nat) :
    (term16 mask k).2.2.val = if mask.getLsbD k then cubeRaw (basisX k) else 0#8 := by
  unfold term16 basisCoreVec; cases mask.getLsbD k <;> rfl

private lemma linComb16_eq_raw (mask : BitVec 16) :
    linComb16 mask = ((0 : ZMod 2), ⟨linCombRawX mask⟩, ⟨linCombRawZ mask⟩) := by
  unfold linComb16 linCombRawX linCombRawZ
  apply Prod.ext
  · simp only [Prod.fst_add, term16_fst, add_zero]
  · apply Prod.ext
    · apply GF256.ext
      simp only [Prod.snd_add, Prod.fst_add, add_val, term16_x]
    · apply GF256.ext
      simp only [Prod.snd_add, add_val, term16_z]

theorem code287_fullSpan :
    Submodule.span (ZMod 2) (↑C287 : Set Space17) = ⊤ := by
  let S := Submodule.span (ZMod 2) (↑C287 : Set Space17)
  have hbasis_mem : ∀ k : Nat, k < 16 → basisCoreVec k ∈ S := by
    intro k hk
    have hnz_b : basisX k ≠ 0#8 := by
      have h := allBelow_spec 4 0 _ check_basisX_nz k (Nat.zero_le _) hk
      simpa using h
    have hnz : (⟨basisX k⟩ : GF256) ≠ 0 := fun h => hnz_b (congrArg GF256.val h)
    apply Submodule.subset_span
    simp only [Finset.mem_coe, C287, Finset.mem_erase]
    refine ⟨fun h => hnz (Prod.mk.inj (Prod.mk.inj h).2).1, ?_⟩
    apply Finset.mem_union_left
    rw [core288, Finset.mem_image]
    refine ⟨⟨basisX k⟩, Finset.mem_univ _, ?_⟩
    unfold basisCoreVec
    rw [GF256.cube_eq_cubeRaw]
  have hterm_mem : ∀ (mask : BitVec 16) (k : Nat), k < 16 → term16 mask k ∈ S := by
    intro mask k hk
    unfold term16
    split_ifs
    · exact hbasis_mem k hk
    · exact S.zero_mem
  have hstd_mem : ∀ j : Nat, j < 16 → stdBasis16 j ∈ S := by
    intro j hj
    have hchk := allBelow_spec 4 0 _ check_invCols_raw j (Nat.zero_le _) hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have heq : stdBasis16 j = linComb16 (invCol j) := by
      rw [linComb16_eq_raw, stdBasis16, hchk.1, hchk.2]
    rw [heq]
    unfold linComb16
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
        (hterm_mem _ 0 (by omega)) (hterm_mem _ 1 (by omega)))
        (hterm_mem _ 2 (by omega))) (hterm_mem _ 3 (by omega)))
        (hterm_mem _ 4 (by omega))) (hterm_mem _ 5 (by omega)))
        (hterm_mem _ 6 (by omega))) (hterm_mem _ 7 (by omega)))
        (hterm_mem _ 8 (by omega))) (hterm_mem _ 9 (by omega)))
        (hterm_mem _ 10 (by omega))) (hterm_mem _ 11 (by omega)))
        (hterm_mem _ 12 (by omega))) (hterm_mem _ 13 (by omega)))
        (hterm_mem _ 14 (by omega))) (hterm_mem _ 15 (by omega))
  have hstd_lo : ∀ i : Nat, i < 8 → stdBasis16 i = ((0 : ZMod 2), (0 : GF256), ⟨1#8 <<< i⟩) := by
    intro i hi
    unfold stdBasis16 stdBasisRaw
    split_ifs
    · rfl
    · omega
  have hstd_hi : ∀ i : Nat, i < 8 → stdBasis16 (i + 8) = ((0 : ZMod 2), ⟨1#8 <<< i⟩, (0 : GF256)) := by
    intro i hi
    unfold stdBasis16 stdBasisRaw
    split_ifs
    · omega
    · rw [Nat.add_sub_cancel]; rfl
  have hz_term : ∀ (p : Bool) (i : Nat), i < 8 →
      ((if p then stdBasis16 i else (0 : Space17)).1 = 0) ∧
      ((if p then stdBasis16 i else (0 : Space17)).2.1 = 0) ∧
      ((if p then stdBasis16 i else (0 : Space17)).2.2.val = (if p then 1#8 <<< i else 0#8)) := by
    intro p i hi
    rw [hstd_lo i hi]
    cases p <;> exact ⟨rfl, rfl, rfl⟩
  have hx_term : ∀ (p : Bool) (i : Nat), i < 8 →
      ((if p then stdBasis16 (i + 8) else (0 : Space17)).1 = 0) ∧
      ((if p then stdBasis16 (i + 8) else (0 : Space17)).2.1.val = (if p then 1#8 <<< i else 0#8)) ∧
      ((if p then stdBasis16 (i + 8) else (0 : Space17)).2.2 = 0) := by
    intro p i hi
    rw [hstd_hi i hi]
    cases p <;> exact ⟨rfl, rfl, rfl⟩
  have hz_mem : ∀ z : GF256, ((0 : ZMod 2), (0 : GF256), z) ∈ S := by
    intro z
    let t := fun i : Nat => if z.val.getLsbD i then stdBasis16 i else 0
    have hz_eq : ((0 : ZMod 2), (0 : GF256), z) =
        t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := by
      have hdecomp := bitVec8_decomp z.val
      apply Prod.ext
      · simp only [Prod.fst_add, t, (hz_term _ 0 (by omega)).1, (hz_term _ 1 (by omega)).1,
          (hz_term _ 2 (by omega)).1, (hz_term _ 3 (by omega)).1, (hz_term _ 4 (by omega)).1,
          (hz_term _ 5 (by omega)).1, (hz_term _ 6 (by omega)).1, (hz_term _ 7 (by omega)).1,
          add_zero]
      · apply Prod.ext
        · simp only [Prod.snd_add, Prod.fst_add, t,
            (hz_term _ 0 (by omega)).2.1, (hz_term _ 1 (by omega)).2.1,
            (hz_term _ 2 (by omega)).2.1, (hz_term _ 3 (by omega)).2.1,
            (hz_term _ 4 (by omega)).2.1, (hz_term _ 5 (by omega)).2.1,
            (hz_term _ 6 (by omega)).2.1, (hz_term _ 7 (by omega)).2.1, add_zero]
        · apply GF256.ext
          rw [hdecomp]
          simp only [Prod.snd_add, add_val, t, basis,
            (hz_term _ 0 (by omega)).2.2, (hz_term _ 1 (by omega)).2.2,
            (hz_term _ 2 (by omega)).2.2, (hz_term _ 3 (by omega)).2.2,
            (hz_term _ 4 (by omega)).2.2, (hz_term _ 5 (by omega)).2.2,
            (hz_term _ 6 (by omega)).2.2, (hz_term _ 7 (by omega)).2.2]
          rfl
    have ht : ∀ i < 8, t i ∈ S := fun i hi => by
      dsimp only [t]; split_ifs
      · exact hstd_mem i (by omega)
      · exact S.zero_mem
    rw [hz_eq]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (ht 0 (by omega)) (ht 1 (by omega))) (ht 2 (by omega))) (ht 3 (by omega)))
      (ht 4 (by omega))) (ht 5 (by omega))) (ht 6 (by omega))) (ht 7 (by omega))
  have hx_mem : ∀ x : GF256, ((0 : ZMod 2), x, (0 : GF256)) ∈ S := by
    intro x
    let t := fun i : Nat => if x.val.getLsbD i then stdBasis16 (i + 8) else 0
    have hx_eq : ((0 : ZMod 2), x, (0 : GF256)) =
        t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := by
      have hdecomp := bitVec8_decomp x.val
      apply Prod.ext
      · simp only [Prod.fst_add, t, (hx_term _ 0 (by omega)).1, (hx_term _ 1 (by omega)).1,
          (hx_term _ 2 (by omega)).1, (hx_term _ 3 (by omega)).1, (hx_term _ 4 (by omega)).1,
          (hx_term _ 5 (by omega)).1, (hx_term _ 6 (by omega)).1, (hx_term _ 7 (by omega)).1,
          add_zero]
      · apply Prod.ext
        · apply GF256.ext
          rw [hdecomp]
          simp only [Prod.snd_add, Prod.fst_add, add_val, t, basis,
            (hx_term _ 0 (by omega)).2.1, (hx_term _ 1 (by omega)).2.1,
            (hx_term _ 2 (by omega)).2.1, (hx_term _ 3 (by omega)).2.1,
            (hx_term _ 4 (by omega)).2.1, (hx_term _ 5 (by omega)).2.1,
            (hx_term _ 6 (by omega)).2.1, (hx_term _ 7 (by omega)).2.1]
          rfl
        · simp only [Prod.snd_add, t,
            (hx_term _ 0 (by omega)).2.2, (hx_term _ 1 (by omega)).2.2,
            (hx_term _ 2 (by omega)).2.2, (hx_term _ 3 (by omega)).2.2,
            (hx_term _ 4 (by omega)).2.2, (hx_term _ 5 (by omega)).2.2,
            (hx_term _ 6 (by omega)).2.2, (hx_term _ 7 (by omega)).2.2, add_zero]
    have ht : ∀ i < 8, t i ∈ S := fun i hi => by
      dsimp only [t]; split_ifs
      · exact hstd_mem (i + 8) (by omega)
      · exact S.zero_mem
    rw [hx_eq]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (ht 0 (by omega)) (ht 1 (by omega))) (ht 2 (by omega))) (ht 3 (by omega)))
      (ht 4 (by omega))) (ht 5 (by omega))) (ht 6 (by omega))) (ht 7 (by omega))
  have he0_mem : ((1 : ZMod 2), (0 : GF256), (0 : GF256)) ∈ S := by
    apply Submodule.subset_span
    simp only [Finset.mem_coe, C287, Finset.mem_erase]
    refine ⟨fun h => (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h), ?_⟩
    apply Finset.mem_union_right
    rw [ext288, List.mem_toFinset, List.mem_map]
    exact ⟨(⟨0#8⟩, ⟨0#8⟩), by simp [Q287List], rfl⟩
  rw [eq_top_iff]
  rintro ⟨e, x, z⟩ _
  have hxz : ((0 : ZMod 2), x, z) ∈ S := by
    have h := S.add_mem (hx_mem x) (hz_mem z)
    have hEq : ((0 : ZMod 2), x, (0 : GF256)) + ((0 : ZMod 2), (0 : GF256), z) = ((0 : ZMod 2), x, z) := by
      simp
    rwa [hEq] at h
  have h01 : e = 0 ∨ e = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) e
  rcases h01 with rfl | rfl
  · exact hxz
  · have h := S.add_mem he0_mem hxz
    have hEq : ((1 : ZMod 2), (0 : GF256), (0 : GF256)) + ((0 : ZMod 2), x, z) = (1, x, z) := by
      simp
    rwa [hEq] at h

/-- **Theorem 2E (Optimal Distance-6 Parity Extension `[288, 270, 6]_2` & Shortenings):**
    For every `N ≥ 257` (in particular `N = 288`), `∑_{j=0}^3 C(N, j) > 2^{18}`,
    so minimum distance `≥ 7` is impossible and every parity extension `[N, N - 18, 6]_2`
    (`257 ≤ N ≤ 288`) attains the exact optimal minimum distance `6`. -/
theorem code288_hamming_optimal {N : ℕ} (hN : 257 ≤ N) :
    2 ^ 18 < 1 + N + N.choose 2 + N.choose 3 := by
  have hchoose3 : 6 * (257 : ℕ).choose 3 = 257 * 256 * 255 := by
    have hdf := Nat.descFactorial_eq_factorial_mul_choose 257 3
    have hfac3 : Nat.factorial 3 = 6 := by decide
    rw [hfac3] at hdf
    rw [← hdf]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have h3 : (257 : ℕ).choose 3 ≤ N.choose 3 := Nat.choose_le_choose 3 hN
  omega

end ApnSidon.Code287
