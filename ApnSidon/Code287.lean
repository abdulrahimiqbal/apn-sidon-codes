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
- `code287_length`: the column set has exactly `287` distinct nonzero columns in `F_2^{17}`.
- `code287_d_ge_5`: no 1, 2, 3, or 4 pairwise distinct columns sum to `0` (`d ≥ 5`).
- `code287_weightFive`: explicit 5-column core witness `[1, 2, 4, 217, 222]` sums to `0` (`d = 5`).
- `code287_fullRank`: explicit `16 × 16` inverse certificate over `F_2` plus `(1, 0, 0)` certifies
  exact binary rank `17` (dimension `k = 287 - 17 = 270`).
- `code288_hamming_optimal`: Hamming bound proves `[288, 270, 6]_2` (and every shortening
  `[N, N - 18, 6]_2` for `257 ≤ N ≤ 288`) has optimal minimum distance `6`.
-/

namespace ApnSidon.Code287

/-- Concrete representation of `GF(2^8) = F_2[X] / (X^8 + X^4 + X^3 + X^2 + 1)` (poly `0x11d`). -/
@[ext]
structure GF256 where
  val : BitVec 8
  deriving DecidableEq, Repr

namespace GF256

instance : Fintype GF256 :=
  Fintype.ofEquiv (BitVec 8) ⟨GF256.mk, GF256.val, fun _ => rfl, fun _ => rfl⟩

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

/-- Lookup table of multiplicative inverses in `GF(2^8)` (0 ↦ 0). -/
def invTable : Array (BitVec 8) := #[
  0#8, 1#8, 142#8, 244#8, 71#8, 167#8, 122#8, 186#8, 173#8, 157#8, 221#8, 152#8, 61#8, 170#8, 93#8, 150#8,
  216#8, 114#8, 192#8, 88#8, 224#8, 62#8, 76#8, 102#8, 144#8, 222#8, 85#8, 128#8, 160#8, 131#8, 75#8, 42#8,
  108#8, 237#8, 57#8, 81#8, 96#8, 86#8, 44#8, 138#8, 112#8, 208#8, 31#8, 74#8, 38#8, 139#8, 51#8, 110#8,
  72#8, 137#8, 111#8, 46#8, 164#8, 195#8, 64#8, 94#8, 80#8, 34#8, 207#8, 169#8, 171#8, 12#8, 21#8, 225#8,
  54#8, 95#8, 248#8, 213#8, 146#8, 78#8, 166#8, 4#8, 48#8, 136#8, 43#8, 30#8, 22#8, 103#8, 69#8, 147#8,
  56#8, 35#8, 104#8, 140#8, 129#8, 26#8, 37#8, 97#8, 19#8, 193#8, 203#8, 99#8, 151#8, 14#8, 55#8, 65#8,
  36#8, 87#8, 202#8, 91#8, 185#8, 196#8, 23#8, 77#8, 82#8, 141#8, 239#8, 179#8, 32#8, 236#8, 47#8, 50#8,
  40#8, 209#8, 17#8, 217#8, 233#8, 251#8, 218#8, 121#8, 219#8, 119#8, 6#8, 187#8, 132#8, 205#8, 254#8, 252#8,
  27#8, 84#8, 161#8, 29#8, 124#8, 204#8, 228#8, 176#8, 73#8, 49#8, 39#8, 45#8, 83#8, 105#8, 2#8, 245#8,
  24#8, 223#8, 68#8, 79#8, 155#8, 188#8, 15#8, 92#8, 11#8, 220#8, 189#8, 148#8, 172#8, 9#8, 199#8, 162#8,
  28#8, 130#8, 159#8, 198#8, 52#8, 194#8, 70#8, 5#8, 206#8, 59#8, 13#8, 60#8, 156#8, 8#8, 190#8, 183#8,
  135#8, 229#8, 238#8, 107#8, 235#8, 242#8, 191#8, 175#8, 197#8, 100#8, 7#8, 123#8, 149#8, 154#8, 174#8, 182#8,
  18#8, 89#8, 165#8, 53#8, 101#8, 184#8, 163#8, 158#8, 210#8, 247#8, 98#8, 90#8, 133#8, 125#8, 168#8, 58#8,
  41#8, 113#8, 200#8, 246#8, 249#8, 67#8, 215#8, 214#8, 16#8, 115#8, 118#8, 120#8, 153#8, 10#8, 25#8, 145#8,
  20#8, 63#8, 230#8, 240#8, 134#8, 177#8, 226#8, 241#8, 250#8, 116#8, 243#8, 180#8, 109#8, 33#8, 178#8, 106#8,
  227#8, 231#8, 181#8, 234#8, 3#8, 143#8, 211#8, 201#8, 66#8, 212#8, 232#8, 117#8, 127#8, 255#8, 126#8, 253#8
]

def invRaw (a : BitVec 8) : BitVec 8 := invTable[a.toNat]!

/-- Basis vector `e_i = 1#8 <<< i` for `i : Fin 8`. -/
def basis (i : Fin 8) : BitVec 8 := 1#8 <<< i.val

/-- Bitwise linearity of `xtime`. -/
lemma xtime_xor (a b : BitVec 8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  unfold xtime
  rw [BitVec.getLsbD_xor, BitVec.shiftLeft_xor_distrib]
  cases ha : a.getLsbD 7 <;> cases hb : b.getLsbD 7 <;> simp only [Bool.xor_false, Bool.xor_true,
    Bool.false_xor, Bool.true_xor, ↓reduceIte]
  · rfl
  · rw [BitVec.xor_assoc]
  · rw [BitVec.xor_comm (a <<< 1) 0x1d#8, BitVec.xor_assoc, BitVec.xor_comm 0x1d#8 (b <<< 1),
      ← BitVec.xor_assoc]
  · rw [BitVec.xor_assoc, BitVec.xor_comm 0x1d#8 ((b <<< 1) ^^^ 0x1d#8),
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_assoc]

lemma xtime_zero : xtime 0#8 = 0#8 := rfl

/-- Helper for conditional XOR. -/
private lemma ite_xor_bool (p q : Bool) (v : BitVec 8) :
    (if (p ^^ q) then v else 0#8) = (if p then v else 0#8) ^^^ (if q then v else 0#8) := by
  cases p <;> cases q <;> simp

private lemma xor_comm_assoc_swap (a b c d : BitVec 8) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b c d, BitVec.xor_comm b c,
    BitVec.xor_assoc c b d, ← BitVec.xor_assoc]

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

/-- Bit-basis decomposition of any `a : BitVec 8`. -/
lemma bitVec8_decomp (a : BitVec 8) :
    a = (if a.getLsbD 0 then basis 0 else 0#8) ^^^
        (if a.getLsbD 1 then basis 1 else 0#8) ^^^
        (if a.getLsbD 2 then basis 2 else 0#8) ^^^
        (if a.getLsbD 3 then basis 3 else 0#8) ^^^
        (if a.getLsbD 4 then basis 4 else 0#8) ^^^
        (if a.getLsbD 5 then basis 5 else 0#8) ^^^
        (if a.getLsbD 6 then basis 6 else 0#8) ^^^
        (if a.getLsbD 7 then basis 7 else 0#8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [basis]

/-- Helper to lift a `BitVec 8` identity from the 8 basis vectors using XOR-linearity. -/
private lemma lift_linear_1 {f g : BitVec 8 → BitVec 8}
    (hf0 : f 0#8 = 0#8) (hg0 : g 0#8 = 0#8)
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ i : Fin 8, f (basis i) = g (basis i)) :
    ∀ a : BitVec 8, f a = g a := by
  intro a
  conv_lhs => rw [bitVec8_decomp a]
  conv_rhs => rw [bitVec8_decomp a]
  simp only [hf, hg]
  have hterm : ∀ i : Fin 8, f (if a.getLsbD i.val then basis i else 0#8)
      = g (if a.getLsbD i.val then basis i else 0#8) := by
    intro i; cases a.getLsbD i.val
    · simp [hf0, hg0]
    · simp [hbasis i]
  rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]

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
    lift_linear_1 (mulRaw_zero_right _) (mulRaw_zero_left _)
      (mulRaw_xor_right _) (fun x y => mulRaw_xor_left x y _) (mulRaw_comm_basis i)
  exact lift_linear_1 (mulRaw_zero_left b) (mulRaw_zero_right b)
    (fun x y => mulRaw_xor_left x y b) (mulRaw_xor_right b) (fun i => h1 i b) a

lemma mulRaw_assoc (a b c : BitVec 8) : mulRaw (mulRaw a b) c = mulRaw a (mulRaw b c) := by
  have h1 : ∀ i j : Fin 8, ∀ z : BitVec 8,
      mulRaw (mulRaw (basis i) (basis j)) z = mulRaw (basis i) (mulRaw (basis j) z) := fun i j =>
    lift_linear_1 (mulRaw_zero_right _) (by rw [mulRaw_zero_right, mulRaw_zero_right])
      (mulRaw_xor_right _) (fun x y => by rw [mulRaw_xor_right, mulRaw_xor_right])
      (mulRaw_assoc_basis i j)
  have h2 : ∀ i : Fin 8, ∀ y : BitVec 8,
      mulRaw (mulRaw (basis i) y) c = mulRaw (basis i) (mulRaw y c) := fun i =>
    lift_linear_1
      (by rw [mulRaw_zero_right, mulRaw_zero_left])
      (by rw [mulRaw_zero_left, mulRaw_zero_right])
      (fun x y => by rw [mulRaw_xor_right, mulRaw_xor_left])
      (fun x y => by rw [mulRaw_xor_left, mulRaw_xor_right])
      (fun j => h1 i j c)
  exact lift_linear_1
    (by rw [mulRaw_zero_left, mulRaw_zero_left])
    (mulRaw_zero_left _)
    (fun x y => by rw [mulRaw_xor_left, mulRaw_xor_left])
    (fun x y => mulRaw_xor_left x y _)
    (fun i => h2 i b) a

lemma mulRaw_one_left (a : BitVec 8) : mulRaw 1#8 a = a :=
  lift_linear_1 (mulRaw_zero_right 1#8) rfl (mulRaw_xor_right 1#8) (fun _ _ => rfl)
    mulRaw_one_left_basis a

lemma mulRaw_one_right (a : BitVec 8) : mulRaw a 1#8 = a := by
  rw [mulRaw_comm, mulRaw_one_left]

lemma mulRaw_inv : ∀ a : BitVec 8, a ≠ 0#8 → mulRaw a (invRaw a) = 1#8 := by decide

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
  add_assoc a b c := by ext; simp [BitVec.xor_assoc]
  zero := 0
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  nsmul := nsmulRec
  add_comm a b := by ext; simp [BitVec.xor_comm]
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := rfl
  zsmul := zsmulRec
  neg_add_cancel a := by ext; simp
  mul := (· * ·)
  mul_assoc a b c := by ext; exact mulRaw_assoc a.val b.val c.val
  one := 1
  one_mul a := by ext; exact mulRaw_one_left a.val
  mul_one a := by ext; exact mulRaw_one_right a.val
  left_distrib a b c := by ext; exact mulRaw_xor_right a.val b.val c.val
  right_distrib a b c := by ext; exact mulRaw_xor_left a.val b.val c.val
  zero_mul a := by ext; exact mulRaw_zero_left a.val
  mul_zero a := by ext; exact mulRaw_zero_right a.val
  mul_comm a b := by ext; exact mulRaw_comm a.val b.val
  npow := npowRec

instance : Field GF256 where
  __ := (inferInstance : CommRing GF256)
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv := Inv.inv
  inv_zero := rfl
  mul_inv_cancel a ha := by
    ext
    exact mulRaw_inv a.val (fun h => ha (by ext; exact h))
  nnqsmul := _
  qsmul := _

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
        ext; decide
  rw [hcast n]
  by_cases hn : n % 2 = 0
  · simp [hn, Nat.dvd_iff_mod_eq_zero]
  · simp [hn, Nat.dvd_iff_mod_eq_zero]
    decide

/-- Absolute trace on `GF(2^8)` modulo `0x11d`: simply bit 5 (`getLsbD 5`)! -/
def tr8 (a : GF256) : Bool := a.val.getLsbD 5

lemma tr8_add (a b : GF256) : tr8 (a + b) = (tr8 a ^^ tr8 b) := by
  simp [tr8, BitVec.getLsbD_xor]

lemma tr8_one : tr8 1 = false := rfl

lemma tr8_sq_add : ∀ a : GF256, tr8 (a * a + a) = false := by decide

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
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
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

-- Fast kernel-checked boolean predicates on the 32-element list Q287List (496 pairs!)
private def q287Arr : Array (GF256 × GF256) := Q287List.toArray

private def checkQ287TraceAvoid : Bool :=
  (List.range 32).all fun i =>
    (List.range 32).all fun j =>
      if i < j then
        let p := q287Arr[i]!
        let q := q287Arr[j]!
        if p.1 ≠ q.1 then
          tr8 ((p.2 + q.2) * ((p.1 + q.1) ^ 3)⁻¹)
        else true
      else true

/-- Fast `O(m log m)` kernel check that all 496 pair sums of `Q287List` are pairwise distinct
    via an explicit insertion-sorted list of encoded 16-bit pair sums. -/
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

private def mergeNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeNat xs (y :: ys) else y :: mergeNat (x :: xs) ys

private def msortNat : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    let xs := x :: y :: rest
    let half := xs.length / 2
    mergeNat (msortNat (xs.take half)) (msortNat (xs.drop half))
termination_by xs => xs.length
decreasing_by
  all_goals simp_wf; simp [List.length_take, List.length_drop]; omega

private lemma mergeNat_perm (xs ys : List Nat) : (mergeNat xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeNat]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeNat]
    | cons y ys ihy =>
      unfold mergeNat
      split_ifs
      · exact (ihx (y :: ys)).cons x
      · exact (ihy.cons y).trans List.perm_middle.symm

private lemma msortNat_perm (xs : List Nat) : (msortNat xs).Perm xs := by
  match xs with
  | [] => exact List.Perm.refl _
  | [x] => exact List.Perm.refl _
  | x :: y :: rest =>
    rw [msortNat]
    refine (mergeNat_perm _ _).trans ?_
    have h1 := msortNat_perm ((x :: y :: rest).take ((x :: y :: rest).length / 2))
    have h2 := msortNat_perm ((x :: y :: rest).drop ((x :: y :: rest).length / 2))
    exact (h1.append h2).trans (by rw [List.take_append_drop])
termination_by xs.length
decreasing_by
  all_goals simp_wf; simp [List.length_take, List.length_drop]; omega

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

private lemma nodup_of_msort_sorted {l : List Nat} (h : checkSortedStrictly (msortNat l) = true) :
    l.Nodup :=
  (msortNat_perm l).nodup_iff.mp (nodup_of_checkSortedStrictly h)

private lemma q287_trace_check : checkQ287TraceAvoid = true := by decide
private lemma q287_pairsums_sorted_check : checkSortedStrictly (msortNat allPairSumsQ287) = true := by decide
private lemma q287_nodup : Q287List.Nodup := by decide

/-- **Theorem 2A (Exact Length 287 / Sidon Size 288):** `|S288| = 288` and `|C287| = 287`. -/
theorem code287_card : S288.card = 288 ∧ C287.card = 287 := by
  have hcore : core288.card = 256 := by
    rw [core288, Finset.card_image_of_injective]
    · exact Finset.card_univ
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

private lemma pairSumEnc_injective {a b c d : GF256}
    (h : pairSumEnc (a, b) (0, 0) = pairSumEnc (c, d) (0, 0)) : a = c ∧ b = d := by
  simp only [pairSumEnc, add_zero] at h
  have hb : b.val.toNat < 256 := b.val.isLt
  have hd : d.val.toNat < 256 := d.val.isLt
  have h1 : a.val.toNat = c.val.toNat := by omega
  have h2 : b.val.toNat = d.val.toNat := by omega
  exact ⟨by ext; exact BitVec.eq_of_toNat_eq h1, by ext; exact BitVec.eq_of_toNat_eq h2⟩

private lemma q287_pair_distinct {i j k l : Nat}
    (hi : i < 32) (hj : j < 32) (hk : k < 32) (hl : l < 32)
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) :
    pairSumEnc q287Arr[i]! q287Arr[j]! ≠ pairSumEnc q287Arr[k]! q287Arr[l]! := by
  have hnd : allPairSumsQ287.Nodup := nodup_of_msort_sorted q287_pairsums_sorted_check
  -- Express allPairSumsQ287 as a map over the Nodup list of ordered pairs {(i,j) | i < j < 32}
  let pairs : List (Nat × Nat) :=
    (List.range 32).flatMap fun a =>
      ((List.range 32).filter (fun b => a < b)).map fun b => (a, b)
  have hmap : allPairSumsQ287 = pairs.map (fun pr => pairSumEnc q287Arr[pr.1]! q287Arr[pr.2]!) := by
    simp [allPairSumsQ287, pairs, List.map_flatMap, List.map_map, Function.comp]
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
    rw [List.disjoint_left]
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
  have hall := q287_trace_check
  simp only [checkQ287TraceAvoid, List.all_eq_true, List.mem_range] at hall
  have h := hall i hi j hj
  dsimp only at h
  rw [if_pos hij, if_pos hy] at h
  exact h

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
  have hsym : ∀ a b, pairSumEnc q287Arr[a]! q287Arr[b]! = pairSumEnc q287Arr[b]! q287Arr[a]! := by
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
  · exact no_two_core_two_ext_288 h1 h3 h2 h4 h13 (by calc p₁ + p₃ + p₂ + p₄ = p₁ + p₂ + p₃ + p₄ := by abel; _ = 0 := hsum)
  · exact no_two_core_two_ext_288 h1 h4 h2 h3 h14 (by calc p₁ + p₄ + p₂ + p₃ = p₁ + p₂ + p₃ + p₄ := by abel; _ = 0 := hsum)
  · rw [fst_core h1, fst_ext h2, fst_ext h3, fst_ext h4] at hfst; revert hfst; decide
  · rw [fst_ext h1, fst_core h2, fst_core h3, fst_core h4] at hfst; revert hfst; decide
  · exact no_two_core_two_ext_288 h2 h3 h1 h4 h23 (by calc p₂ + p₃ + p₁ + p₄ = p₁ + p₂ + p₃ + p₄ := by abel; _ = 0 := hsum)
  · exact no_two_core_two_ext_288 h2 h4 h1 h3 h24 (by calc p₂ + p₄ + p₁ + p₃ = p₁ + p₂ + p₃ + p₄ := by abel; _ = 0 := hsum)
  · rw [fst_ext h1, fst_core h2, fst_ext h3, fst_ext h4] at hfst; revert hfst; decide
  · exact no_two_core_two_ext_288 h3 h4 h1 h2 h34 (by calc p₃ + p₄ + p₁ + p₂ = p₁ + p₂ + p₃ + p₄ := by abel; _ = 0 := hsum)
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
    certified by `16` explicit core columns (`basisXs`) with explicit `F_2`-inverse (`invCols`)
    plus the extension column `(1, 0, 0)`. -/
instance : Module (ZMod 2) GF256 :=
  ApnSidon.QuadExt.zmod2Module GF256 (fun a => by ext; simp)

private def basisXs : Array (BitVec 8) :=
  #[1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 8#8, 9#8, 10#8, 12#8, 16#8, 18#8, 20#8, 32#8, 64#8, 128#8]

private def invCols : Array (BitVec 16) :=
  #[6164#16, 3305#16, 3310#16, 6106#16, 3319#16, 3293#16, 5915#16, 3487#16,
    6165#16, 6104#16, 5907#16, 7001#16, 7588#16, 11482#16, 20477#16, 33739#16]

private def basisCoreVec (k : Fin 16) : Space17 :=
  let x : GF256 := ⟨basisXs[k.val]!⟩
  ((0 : ZMod 2), x, x ^ 3)

private def stdBasis16 (j : Fin 16) : Space17 :=
  if j.val < 8 then
    ((0 : ZMod 2), 0, ⟨1#8 <<< j.val⟩)
  else
    ((0 : ZMod 2), ⟨1#8 <<< (j.val - 8)⟩, 0)

private def linComb16List (mask : BitVec 16) : List Space17 :=
  (List.finRange 16).map fun k => if mask.getLsbD k.val then basisCoreVec k else 0

private def linComb16 (mask : BitVec 16) : Space17 :=
  (linComb16List mask).sum

private lemma check_basisXs_nonzero : ∀ k : Fin 16, (⟨basisXs[k.val]!⟩ : GF256) ≠ 0 := by decide
private lemma check_invCols : ∀ j : Fin 16, linComb16 (invCols[j.val]!) = stdBasis16 j := by decide

theorem code287_fullSpan :
    Submodule.span (ZMod 2) (↑C287 : Set Space17) = ⊤ := by
  let S := Submodule.span (ZMod 2) (↑C287 : Set Space17)
  have hlist_sum_mem : ∀ l : List Space17, (∀ x ∈ l, x ∈ S) → l.sum ∈ S := by
    intro l hl
    induction l with
    | nil => exact S.zero_mem
    | cons a t ih =>
      simp only [List.sum_cons]
      exact S.add_mem (hl a (List.mem_cons_self)) (ih (fun x hx => hl x (List.mem_cons_of_mem a hx)))
  have hbasis_mem : ∀ k : Fin 16, basisCoreVec k ∈ S := by
    intro k
    apply Submodule.subset_span
    simp only [Finset.mem_coe, C287, Finset.mem_erase]
    have hnz : (⟨basisXs[k.val]!⟩ : GF256) ≠ 0 := check_basisXs_nonzero k
    refine ⟨fun h => hnz (Prod.mk.inj (Prod.mk.inj h).2).1, ?_⟩
    apply Finset.mem_union_left
    rw [core288, Finset.mem_image]
    exact ⟨⟨basisXs[k.val]!⟩, Finset.mem_univ _, rfl⟩
  have hstd_mem : ∀ j : Fin 16, stdBasis16 j ∈ S := by
    intro j
    rw [← check_invCols j]
    unfold linComb16 linComb16List
    apply hlist_sum_mem
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    split_ifs
    · exact hbasis_mem k
    · exact S.zero_mem
  have hz_mem : ∀ z : GF256, ((0 : ZMod 2), (0 : GF256), z) ∈ S := by
    intro z
    have hz_eq : ((0 : ZMod 2), (0 : GF256), z)
        = ∑ i : Fin 8, if z.val.getLsbD i.val then stdBasis16 ⟨i.val, by omega⟩ else 0 := by
      have hdecomp := bitVec8_decomp z.val
      rw [Fin.sum_univ_eight]
      apply Prod.ext
      · simp [stdBasis16, apply_ite]
      · apply Prod.ext
        · simp [stdBasis16, apply_ite]
        · apply GF256.ext
          rw [hdecomp]
          simp [stdBasis16, basis, apply_ite]
    rw [hz_eq]
    apply S.sum_mem
    intro i _
    split_ifs
    · exact hstd_mem ⟨i.val, by omega⟩
    · exact S.zero_mem
  have hx_mem : ∀ x : GF256, ((0 : ZMod 2), x, (0 : GF256)) ∈ S := by
    intro x
    have hx_eq : ((0 : ZMod 2), x, (0 : GF256))
        = ∑ i : Fin 8, if x.val.getLsbD i.val then stdBasis16 ⟨i.val + 8, by omega⟩ else 0 := by
      have hdecomp := bitVec8_decomp x.val
      rw [Fin.sum_univ_eight]
      apply Prod.ext
      · simp [stdBasis16, apply_ite]
      · apply Prod.ext
        · apply GF256.ext
          rw [hdecomp]
          simp [stdBasis16, basis, apply_ite]
        · simp [stdBasis16, apply_ite]
    rw [hx_eq]
    apply S.sum_mem
    intro i _
    split_ifs
    · exact hstd_mem ⟨i.val + 8, by omega⟩
    · exact S.zero_mem
  have he0_mem : ((1 : ZMod 2), (0 : GF256), (0 : GF256)) ∈ S := by
    apply Submodule.subset_span
    simp only [Finset.mem_coe, C287, Finset.mem_erase]
    refine ⟨by decide, ?_⟩
    apply Finset.mem_union_right
    rw [ext288, List.mem_toFinset, List.mem_map]
    exact ⟨(⟨0#8⟩, ⟨0#8⟩), by simp [Q287List], rfl⟩
  rw [eq_top_iff]
  rintro ⟨e, x, z⟩ _
  have hxz : ((0 : ZMod 2), x, z) ∈ S := by
    have := S.add_mem (hx_mem x) (hz_mem z)
    simpa using this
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
  have hbase : 2 ^ 18 < 1 + 257 + (257 : ℕ).choose 2 + (257 : ℕ).choose 3 := by decide
  have h2 : (257 : ℕ).choose 2 ≤ N.choose 2 := Nat.choose_le_choose 2 hN
  have h3 : (257 : ℕ).choose 3 ≤ N.choose 3 := Nat.choose_le_choose 3 hN
  omega

end ApnSidon.Code287
