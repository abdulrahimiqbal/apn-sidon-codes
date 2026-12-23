import Mathlib

/-!
# Explicit Quadratic Field Extension `L = K[ω] / (ω^2 + ω + 1)` in Characteristic 2

For any field `K` of characteristic `2` containing no root of `X^2 + X + 1` (in particular,
every finite field `GF(2^h)` with `h` odd), `QuadExt K` constructs the degree-2 field extension
`L = K[ω]` with `ω^2 = ω + 1`, represented concretely as pairs `(re, im) : K × K` representing
`re + im * ω`.

This avoids heavy intermediate-field / Galois-trace boilerplate while remaining 100% general
for all odd `h ≥ 1`.
-/

namespace ApnSidon

/-- Typeclass asserting that `X^2 + X + 1` has no root in the field `K`. -/
class NoCubeRoot (K : Type*) [Field K] : Prop where
  no_root : ∀ w : K, w ^ 2 + w + 1 ≠ 0

lemma pow_two_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    omega

/-- Every finite field of cardinality `2^h` with `h` odd satisfies `NoCubeRoot K`. -/
lemma noCubeRoot_of_card_two_pow_odd (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {h : ℕ} (hodd : Odd h) (hcard : Fintype.card K = 2 ^ h) : NoCubeRoot K := by
  classical
  constructor
  intro w hw
  have hw0 : w ≠ 0 := by
    intro h0
    subst h0
    simp at hw
  have hw1 : w ≠ 1 := by
    intro h1
    subst h1
    have h11 : (1 : K) + 1 = 0 := by
      have := CharTwo.add_self_eq_zero (1 : K)
      exact this
    have : (1 : K) ^ 2 + 1 + 1 = 1 := by
      calc (1 : K) ^ 2 + 1 + 1 = (1 + 1) + 1 := by ring
      _ = 0 + 1 := by rw [h11]
      _ = 1 := zero_add 1
    rw [this] at hw
    exact one_ne_zero hw
  have hw3 : w ^ 3 = 1 := by
    have hmul : (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
    rw [hw, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  let u : Kˣ := Units.mk0 w hw0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hw3
  have hu1 : u ≠ 1 := by
    intro h1
    apply hw1
    have := congrArg Units.val h1
    simpa [u] using this
  have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu1 (orderOf_eq_one_iff.mp h1)
  have hord_eq : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd with h1 | h3
    · exact False.elim (hord_ne1 h1)
    · exact h3
  have hdvd_card : 3 ∣ Fintype.card Kˣ := by
    rw [← hord_eq]
    exact orderOf_dvd_card
  have hcard_units : Fintype.card Kˣ = 2 ^ h - 1 := by
    classical
    rw [Fintype.card_units, hcard]
  rw [hcard_units] at hdvd_card
  rcases hodd with ⟨k, rfl⟩
  rcases hdvd_card with ⟨q, hq⟩
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := pow_two_odd_mod_three k
  have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  have h3q : 2 ^ (2 * k + 1) = 3 * q + 1 := by
    have := congrArg (· + 1) hq
    rwa [Nat.sub_add_cancel hpos] at this
  rw [h3q] at hmod
  omega

/-- Concrete quadratic extension `K[ω] / (ω^2 - ω - 1)` (which in char 2 is `ω^2 + ω + 1 = 0`). -/
@[ext]
structure QuadExt (K : Type*) where
  re : K
  im : K
  deriving DecidableEq

namespace QuadExt

section CommRing

variable {K : Type*} [CommRing K]

instance : Zero (QuadExt K) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt K) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt K) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (QuadExt K) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (QuadExt K) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (QuadExt K) :=
  ⟨fun a b => ⟨a.re * b.re + a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩⟩

@[simp] lemma zero_re : (0 : QuadExt K).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadExt K).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadExt K).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadExt K).im = 0 := rfl
@[simp] lemma add_re (a b : QuadExt K) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : QuadExt K) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : QuadExt K) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : QuadExt K) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : QuadExt K) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : QuadExt K) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : QuadExt K) : (a * b).re = a.re * b.re + a.im * b.im := rfl
@[simp] lemma mul_im (a b : QuadExt K) :
    (a * b).im = a.re * b.im + a.im * b.re + a.im * b.im := rfl

instance : CommRing (QuadExt K) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  mul := (· * ·)
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  npow := npowRec

/-- Embedding of `K` into `QuadExt K`. -/
def emb (x : K) : QuadExt K := ⟨x, 0⟩

/-- The distinguished root `ω = (0, 1)` satisfying `ω^2 = ω + 1`. -/
def omega : QuadExt K := ⟨0, 1⟩

/-- `ω^2 = (1, 1) = ω + 1`. -/
def omegaSq : QuadExt K := ⟨1, 1⟩

@[simp] lemma emb_re (x : K) : (emb x).re = x := rfl
@[simp] lemma emb_im (x : K) : (emb x).im = 0 := rfl
@[simp] lemma emb_zero : emb (0 : K) = 0 := rfl
@[simp] lemma emb_one : emb (1 : K) = 1 := rfl
@[simp] lemma emb_add (x y : K) : emb (x + y) = emb x + emb y := by ext <;> simp [emb]
@[simp] lemma emb_mul (x y : K) : emb (x * y) = emb x * emb y := by ext <;> simp [emb]
@[simp] lemma emb_pow (x : K) (n : ℕ) : emb (x ^ n) = (emb x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

lemma emb_injective : Function.Injective (emb : K → QuadExt K) := by
  intro x y h
  exact congrArg QuadExt.re h

lemma omega_sq : (omega : QuadExt K) ^ 2 = omegaSq := by
  ext <;> simp [pow_two, omega, omegaSq]

lemma omega_cube_char2 [CharP K 2] : (omega : QuadExt K) ^ 3 = 1 := by
  ext
  · simp [pow_succ, omega]
  · simp [pow_succ, omega, CharTwo.add_self_eq_zero]

lemma omegaSq_cube_char2 [CharP K 2] : (omegaSq : QuadExt K) ^ 3 = 1 := by
  rw [← omega_sq]
  calc ((omega : QuadExt K) ^ 2) ^ 3 = (omega ^ 3) ^ 2 := by ring
  _ = 1 ^ 2 := by rw [omega_cube_char2]
  _ = 1 := one_pow 2

lemma one_add_omega_add_omegaSq [CharP K 2] :
    (1 : QuadExt K) + omega + omegaSq = 0 := by
  ext <;> simp [omega, omegaSq, CharTwo.add_self_eq_zero]

lemma emb_mul_re (x : K) (z : QuadExt K) : (emb x * z).re = x * z.re := by simp [emb]
lemma emb_mul_im (x : K) (z : QuadExt K) : (emb x * z).im = x * z.im := by simp [emb]

@[simp] lemma omegaSq_mul_emb_re (x : K) : (omegaSq * emb x).re = x := by simp [omegaSq, emb]
@[simp] lemma omegaSq_mul_emb_im (x : K) : (omegaSq * emb x).im = x := by simp [omegaSq, emb]

/-- `QuadExt K` has characteristic 2 whenever `K` does. -/
instance [CharP K 2] : CharP (QuadExt K) 2 := by
  rw [charP_iff]
  intro n
  have hcast : ∀ m : ℕ, ((m : QuadExt K)) = emb (m : K) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [ih]
  rw [hcast n]
  constructor
  · intro h
    have hre : (n : K) = 0 := congrArg QuadExt.re h
    exact (CharP.cast_eq_zero_iff K 2 n).mp hre
  · intro hdvd
    have hre : (n : K) = 0 := (CharP.cast_eq_zero_iff K 2 n).mpr hdvd
    rw [hre, emb_zero]

/-- Explicit equivalence `QuadExt K ≃ K × K` for cardinality. -/
def equivProd : QuadExt K ≃ K × K where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype K] : Fintype (QuadExt K) :=
  Fintype.ofEquiv (K × K) equivProd.symm

omit [CommRing K] in
lemma card_eq [Fintype K] : Fintype.card (QuadExt K) = (Fintype.card K) ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, pow_two]

end CommRing

section Field

variable {K : Type*} [Field K] [CharP K 2] [NoCubeRoot K]

/-- Quadratic norm `a.re^2 + a.re * a.im + a.im^2` on `QuadExt K` in characteristic 2. -/
def norm (a : QuadExt K) : K := a.re ^ 2 + a.re * a.im + a.im ^ 2

omit [CharP K 2] in
lemma norm_ne_zero {a : QuadExt K} (ha : a ≠ 0) : norm a ≠ 0 := by
  intro h0
  by_cases him : a.im = 0
  · have hre : a.re ^ 2 = 0 := by simpa [norm, him] using h0
    have hre0 : a.re = 0 := sq_eq_zero_iff.mp hre
    exact ha (by ext <;> assumption)
  · have h0' : a.re ^ 2 + a.re * a.im + a.im ^ 2 = 0 := h0
    have hroot : (a.re / a.im) ^ 2 + (a.re / a.im) + 1 = 0 := by
      have hdiv : (a.re ^ 2 + a.re * a.im + a.im ^ 2) / a.im ^ 2 = 0 := by
        rw [h0', zero_div]
      rw [← hdiv]
      field_simp [him]
    exact NoCubeRoot.no_root (a.re / a.im) hroot

noncomputable instance : Inv (QuadExt K) :=
  ⟨fun a =>
    let d := (norm a)⁻¹
    ⟨(a.re + a.im) * d, a.im * d⟩⟩

noncomputable instance : Field (QuadExt K) where
  __ := (inferInstance : CommRing (QuadExt K))
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.re h)⟩
  inv := Inv.inv
  inv_zero := by
    change (⟨(0 + 0) * (norm (0 : QuadExt K))⁻¹, 0 * (norm (0 : QuadExt K))⁻¹⟩ : QuadExt K) = 0
    ext <;> simp
  mul_inv_cancel a ha := by
    have hn : norm a ≠ 0 := norm_ne_zero ha
    change a * ⟨(a.re + a.im) * (norm a)⁻¹, a.im * (norm a)⁻¹⟩ = 1
    ext
    · simp only [mul_re, one_re]
      have hnum : a.re * ((a.re + a.im) * (norm a)⁻¹) + a.im * (a.im * (norm a)⁻¹)
          = (norm a) * (norm a)⁻¹ := by
        simp only [norm]
        ring
      rw [hnum, mul_inv_cancel₀ hn]
    · simp only [mul_im, one_im]
      have hnum : a.re * (a.im * (norm a)⁻¹) + a.im * ((a.re + a.im) * (norm a)⁻¹) +
          a.im * (a.im * (norm a)⁻¹) = (2 : K) * (a.re * a.im + a.im ^ 2) * (norm a)⁻¹ := by
        ring
      have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
      rw [hnum, h2, zero_mul, zero_mul]
  nnqsmul := _
  qsmul := _

/-- Explicit `ZMod 2`-module structure on any additive group of exponent `2`. -/
@[instance_reducible]
def zmod2Module (A : Type*) [AddCommGroup A] (h2 : ∀ a : A, a + a = 0) : Module (ZMod 2) A where
  smul c a := if c = 0 then 0 else a
  one_smul a := by
    change (if (1 : ZMod 2) = 0 then (0 : A) else a) = a
    simp
  mul_smul c d a := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl
    · change (if (0 : ZMod 2) * 0 = 0 then (0 : A) else a) =
        (if (0 : ZMod 2) = 0 then (0 : A) else if (0 : ZMod 2) = 0 then (0 : A) else a)
      simp
    · change (if (0 : ZMod 2) * 1 = 0 then (0 : A) else a) =
        (if (0 : ZMod 2) = 0 then (0 : A) else if (1 : ZMod 2) = 0 then (0 : A) else a)
      simp
    · change (if (1 : ZMod 2) * 0 = 0 then (0 : A) else a) =
        (if (1 : ZMod 2) = 0 then (0 : A) else if (0 : ZMod 2) = 0 then (0 : A) else a)
      simp
    · change (if (1 : ZMod 2) * 1 = 0 then (0 : A) else a) =
        (if (1 : ZMod 2) = 0 then (0 : A) else if (1 : ZMod 2) = 0 then (0 : A) else a)
      simp
  smul_zero c := by
    change (if c = 0 then (0 : A) else (0 : A)) = 0
    simp
  smul_add c a b := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 c with rfl | rfl
    · change (if (0 : ZMod 2) = 0 then (0 : A) else a + b) =
        (if (0 : ZMod 2) = 0 then (0 : A) else a) + (if (0 : ZMod 2) = 0 then (0 : A) else b)
      simp
    · change (if (1 : ZMod 2) = 0 then (0 : A) else a + b) =
        (if (1 : ZMod 2) = 0 then (0 : A) else a) + (if (1 : ZMod 2) = 0 then (0 : A) else b)
      simp
  add_smul c d a := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl
    · change (if (0 : ZMod 2) + 0 = 0 then (0 : A) else a) =
        (if (0 : ZMod 2) = 0 then (0 : A) else a) + (if (0 : ZMod 2) = 0 then (0 : A) else a)
      simp
    · change (if (0 : ZMod 2) + 1 = 0 then (0 : A) else a) =
        (if (0 : ZMod 2) = 0 then (0 : A) else a) + (if (1 : ZMod 2) = 0 then (0 : A) else a)
      simp
    · change (if (1 : ZMod 2) + 0 = 0 then (0 : A) else a) =
        (if (1 : ZMod 2) = 0 then (0 : A) else a) + (if (0 : ZMod 2) = 0 then (0 : A) else a)
      simp
    · change (if (1 : ZMod 2) + 1 = 0 then (0 : A) else a) =
        (if (1 : ZMod 2) = 0 then (0 : A) else a) + (if (1 : ZMod 2) = 0 then (0 : A) else a)
      simp [h11, h2]
  zero_smul a := by
    change (if (0 : ZMod 2) = 0 then (0 : A) else a) = 0
    simp

/-- `QuadExt K` is a `ZMod 2`-module (vector space over `F_2`). -/
noncomputable instance : Module (ZMod 2) (QuadExt K) :=
  zmod2Module (QuadExt K) (fun a => CharTwo.add_self_eq_zero a)

end Field

end QuadExt

end ApnSidon
