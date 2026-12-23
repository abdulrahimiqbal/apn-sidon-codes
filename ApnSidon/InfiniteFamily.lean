import ApnSidon.QuadExt

/-!
# Explicit Subfield Affine-Fiber Infinite Family of Binary Distance-5 Codes and Sidon Sets

## Main Results (Zero `sorry`)
Let `K` be any finite field of characteristic `2` satisfying `NoCubeRoot K` (which by
`noCubeRoot_of_card_two_pow_odd` holds for every `GF(2^h)` with `h` odd), let `L = QuadExt K`
(`|L| = |K|^2 = 2^{2h}`), and let `φ : K → K` map `K \ {0}` injectively into `K \ {0}`
(for instance `φ = id`). Define inside `Ambient K := ZMod 2 × L × L ≅ F_2^{4h+1}`:

  `S_h = { (0, x, x^3) : x ∈ L } ∪ { (1, 0, 0) } ∪ ⋃_{y ∈ K \ {0}} { (1, y, ω^2 y^3), (1, y, ω^2 y^3 + φ(y)) }`.

We formally prove:
1. `gold_apn_char2`: the Gold map `x ↦ x^3` is APN on every field of characteristic 2.
2. `subfieldSidonSet_card`: `|S_h| = |K|^2 + 2|K| - 1` (`= 2^{2h} + 2^{h+1} - 1` for `K = GF(2^h)`).
3. `subfieldSidonSet_isSidon`: `S_h` is a Sidon set (no 4 pairwise distinct elements sum to `0`).
4. `subfieldSidonSet_code_d_ge_5`: `C_h = S_h \ {0}` has no nonempty zero sum of weight `≤ 4` (`d ≥ 5`).
5. `subfieldSidonSet_weightFive`: when `φ 1 = 1`, the explicit 5-tuple
   `((0,1,1), (0,ω,1), (0,ω^2,1), (1,1,ω^2), (1,1,ω^2+1))` gives a weight-5 codeword (`d = 5` exact).
6. `subfieldSidonSet_fullSpan`: for `|K| ≥ 3` (all odd `h ≥ 3`), `C_h` spans `ZMod 2 × L × L`
   over `F_2`, giving exact binary rank `4h + 1` and exact dimension `2^{2h} + 2^{h+1} - 4h - 3`.
7. `subfieldSidonSet_parity_hamming_optimal`: for all `h ≥ 3`, the overall parity extension
   `[2^{2h} + 2^{h+1} - 1, 2^{2h} + 2^{h+1} - 4h - 3, 6]_2` violates the distance-7 Hamming bound,
   hence is distance-optimal.
8. `subfieldSidonSet_beats_thornburgh`: for every `h ≥ 5` (so all odd `h ≥ 5`, `r = 8k + 5 ≥ 21`),
   `2^{2h} + 2^{h+1} - 1` strictly exceeds Thornburgh's (2025) bound
   `2^{2h} + 2 ⌊(2^{h+3/2} + 1)/4⌋ + 1`.
-/

namespace ApnSidon

open QuadExt

/-- Ambient parity-check space `F_2 × L × L`. -/
abbrev Ambient (K : Type*) := ZMod 2 × QuadExt K × QuadExt K

/-- Gold APN cubic identity in any field of characteristic 2:
    if `x₁ + x₂ + x₃ + x₄ = 0` and `x₁^3 + x₂^3 + x₃^3 + x₄^3 = 0`, then two of `x₁, x₂, x₃` coincide. -/
theorem gold_apn_char2 {F : Type*} [Field F] [CharP F 2] {x₁ x₂ x₃ x₄ : F}
    (h1 : x₁ + x₂ + x₃ + x₄ = 0)
    (h3 : x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 + x₄ ^ 3 = 0) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  have hx4 : x₄ = x₁ + x₂ + x₃ := by
    have hadd := congrArg (· + x₄) h1
    simp only [zero_add] at hadd
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
    exact hadd.symm
  subst hx4
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hprod : (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) = 0 := by
    have hid : x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 + (x₁ + x₂ + x₃) ^ 3
        = (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃)
          + (2 : F) * (x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3
            + x₁ ^ 2 * x₂ + x₁ ^ 2 * x₃ + x₁ * x₂ ^ 2 + x₁ * x₃ ^ 2
            + x₂ ^ 2 * x₃ + x₂ * x₃ ^ 2 + 2 * x₁ * x₂ * x₃) := by ring
    rw [h2, zero_mul, add_zero] at hid
    rw [← hid]
    exact h3
  rcases mul_eq_zero.mp hprod with h12_13 | h23
  · rcases mul_eq_zero.mp h12_13 with h12 | h13
    · exact Or.inl (CharTwo.add_eq_zero.mp h12)
    · exact Or.inr (Or.inl (CharTwo.add_eq_zero.mp h13))
  · exact Or.inr (Or.inr (CharTwo.add_eq_zero.mp h23))

/-- Key cross-fiber algebraic obstruction lemma:
    for `x₁ ≠ x₂ ∈ QuadExt K`, `y₁ ≠ y₂ ∈ K`, and `u₁, u₂ ∈ K`, the sum of two core points
    `(0, x₁, x₁^3) + (0, x₂, x₂^3)` can NEVER equal the sum of two subfield-fiber extension points
    `(1, y₁, ω^2 y₁^3 + u₁) + (1, y₂, ω^2 y₂^3 + u₂)`. -/
lemma cross_fiber_avoidance {K : Type*} [Field K] [CharP K 2] [NoCubeRoot K]
    {x₁ x₂ : QuadExt K} {y₁ y₂ u₁ u₂ : K}
    (hy : y₁ ≠ y₂)
    (hx : x₁ + x₂ = emb y₁ + emb y₂)
    (hz : x₁ ^ 3 + x₂ ^ 3 = (omegaSq * emb (y₁ ^ 3) + emb u₁) + (omegaSq * emb (y₂ ^ 3) + emb u₂)) :
    False := by
  set s : K := y₁ + y₂
  have hs0 : s ≠ 0 := by
    intro h
    exact hy (CharTwo.add_eq_zero.mp h)
  have hx2 : x₂ = x₁ + emb s := by
    have hadd := congrArg (x₁ + ·) hx
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at hadd
    simpa [s, emb_add, add_comm] using hadd
  have him_lhs : (x₁ ^ 3 + x₂ ^ 3).im = s ^ 2 * x₁.im + s * x₁.im ^ 2 := by
    rw [hx2]
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    have hpoly : (x₁ ^ 3 + (x₁ + emb s) ^ 3).im
        = (s ^ 2 * x₁.im + s * x₁.im ^ 2)
          + (2 : K) * (3 * x₁.re ^ 2 * x₁.im + 3 * x₁.re * x₁.im ^ 2 + 2 * x₁.im ^ 3
            + 3 * x₁.re * x₁.im * s + x₁.im * s ^ 2 + x₁.im ^ 2 * s) := by
      simp only [pow_succ, pow_zero, one_mul, add_im, mul_im, add_re, mul_re, emb_re, emb_im]
      ring
    rw [h2, zero_mul, add_zero] at hpoly
    exact hpoly
  have him_rhs : ((omegaSq * emb (y₁ ^ 3) + emb u₁) + (omegaSq * emb (y₂ ^ 3) + emb u₂)).im
      = y₁ ^ 3 + y₂ ^ 3 := by
    simp only [add_im, omegaSq_mul_emb_im, emb_im, add_zero]
  have him_eq : s ^ 2 * x₁.im + s * x₁.im ^ 2 = y₁ ^ 3 + y₂ ^ 3 := by
    rw [← him_lhs, ← him_rhs, hz]
  have hy2 : y₂ = y₁ + s := by
    have : y₁ + s = y₂ := by
      simp only [s]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact this.symm
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hy_cube : y₁ ^ 3 + y₂ ^ 3 = s ^ 3 + s ^ 2 * y₁ + s * y₁ ^ 2 := by
    rw [hy2]
    have hid : y₁ ^ 3 + (y₁ + s) ^ 3 = (s ^ 3 + s ^ 2 * y₁ + s * y₁ ^ 2)
        + (2 : K) * (y₁ ^ 3 + y₁ ^ 2 * s + y₁ * s ^ 2) := by ring
    rw [h2, zero_mul, add_zero] at hid
    exact hid
  rw [hy_cube] at him_eq
  -- Set w = (x₁.im + y₁) / s; then w^2 + w + 1 = 0, contradicting NoCubeRoot K!
  let w : K := (x₁.im + y₁) / s
  have hw : w ^ 2 + w + 1 = 0 := by
    have hnum : s * (x₁.im + y₁) ^ 2 + s ^ 2 * (x₁.im + y₁) + s ^ 3 = 0 := by
      have hid : s * (x₁.im + y₁) ^ 2 + s ^ 2 * (x₁.im + y₁) + s ^ 3
          = (s ^ 2 * x₁.im + s * x₁.im ^ 2) + (s ^ 3 + s ^ 2 * y₁ + s * y₁ ^ 2)
            + (2 : K) * (s * x₁.im * y₁) := by ring
      rw [h2, zero_mul, add_zero, him_eq, CharTwo.add_self_eq_zero] at hid
      exact hid
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
    have hdiv : (s * (x₁.im + y₁) ^ 2 + s ^ 2 * (x₁.im + y₁) + s ^ 3) / s ^ 3 = 0 := by
      rw [hnum, zero_div]
    rw [← hdiv]
    dsimp only [w]
    field_simp [hs0]
  exact NoCubeRoot.no_root w hw

section Construction

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [NoCubeRoot K]

/-- Core punctured + origin Gold APN graph `{(0, x, x^3) : x ∈ QuadExt K}`. -/
noncomputable def coreSet : Finset (Ambient K) :=
  Finset.univ.image (fun x : QuadExt K => ((0 : ZMod 2), x, x ^ 3))

/-- Base extension points `{(1, y, ω^2 y^3) : y ∈ K}`. -/
noncomputable def extBaseSet : Finset (Ambient K) :=
  Finset.univ.image (fun y : K => ((1 : ZMod 2), emb y, omegaSq * emb (y ^ 3)))

/-- Shifted extension points `{(1, y, ω^2 y^3 + φ(y)) : y ∈ K \ {0}}`. -/
noncomputable def extShiftSet (φ : K → K) : Finset (Ambient K) :=
  (Finset.univ.erase (0 : K)).image
    (fun y : K => ((1 : ZMod 2), emb y, omegaSq * emb (y ^ 3) + emb (φ y)))

/-- The full subfield affine-fiber Sidon set `S(K, φ) ⊂ F_2 × L × L`. -/
noncomputable def subfieldSidonSet (φ : K → K) : Finset (Ambient K) :=
  coreSet K ∪ (extBaseSet K ∪ extShiftSet K φ)

lemma coreSet_card : (coreSet K).card = (Fintype.card K) ^ 2 := by
  rw [coreSet, Finset.card_image_of_injective]
  · rw [Finset.card_univ, QuadExt.card_eq]
  · intro x y h
    exact (Prod.mk.inj (Prod.mk.inj h).2).1

lemma extBaseSet_card : (extBaseSet K).card = Fintype.card K := by
  rw [extBaseSet, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro x y h
    exact emb_injective (Prod.mk.inj (Prod.mk.inj h).2).1

lemma extShiftSet_card (φ : K → K) : (extShiftSet K φ).card = Fintype.card K - 1 := by
  rw [extShiftSet, Finset.card_image_of_injective]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  · intro x y h
    exact emb_injective (Prod.mk.inj (Prod.mk.inj h).2).1

lemma disjoint_extBase_extShift {φ : K → K} (hφ0 : ∀ y : K, y ≠ 0 → φ y ≠ 0) :
    Disjoint (extBaseSet K) (extShiftSet K φ) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases Finset.mem_image.mp hp1 with ⟨y₁, _, rfl⟩
  rcases Finset.mem_image.mp hp2 with ⟨y₂, hy₂, hEq⟩
  have hy : y₁ = y₂ := (emb_injective (Prod.mk.inj (Prod.mk.inj hEq).2).1).symm
  subst hy
  have hz : omegaSq * emb (y₁ ^ 3) + emb (φ y₁) = omegaSq * emb (y₁ ^ 3) :=
    (Prod.mk.inj (Prod.mk.inj hEq).2).2
  have h0 : emb (φ y₁) = 0 := by
    have := congrArg (omegaSq * emb (y₁ ^ 3) + ·) hz
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
    exact this
  have hφy0 : φ y₁ = 0 := emb_injective (by simpa using h0)
  exact hφ0 y₁ (Finset.mem_erase.mp hy₂).1 hφy0

lemma disjoint_core_ext (φ : K → K) :
    Disjoint (coreSet K) (extBaseSet K ∪ extShiftSet K φ) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases Finset.mem_image.mp hp1 with ⟨x, _, rfl⟩
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases Finset.mem_union.mp hp2 with h2 | h2
  · rcases Finset.mem_image.mp h2 with ⟨y, _, hEq⟩
    exact h01 (Prod.mk.inj hEq).1.symm
  · rcases Finset.mem_image.mp h2 with ⟨y, _, hEq⟩
    exact h01 (Prod.mk.inj hEq).1.symm

/-- **Theorem 1A (Exact Cardinality):** `|S(K, φ)| = |K|^2 + 2 |K| - 1`
    (which equals `2^{2h} + 2^{h+1} - 1` for `K = GF(2^h)`). -/
theorem subfieldSidonSet_card {φ : K → K} (hφ0 : ∀ y : K, y ≠ 0 → φ y ≠ 0) :
    (subfieldSidonSet K φ).card = (Fintype.card K) ^ 2 + 2 * Fintype.card K - 1 := by
  rw [subfieldSidonSet, Finset.card_union_of_disjoint (disjoint_core_ext K φ),
    Finset.card_union_of_disjoint (disjoint_extBase_extShift K hφ0),
    coreSet_card, extBaseSet_card, extShiftSet_card]
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
  omega

lemma zero_mem_subfieldSidonSet (φ : K → K) : (0 : Ambient K) ∈ subfieldSidonSet K φ := by
  apply Finset.mem_union_left
  rw [coreSet, Finset.mem_image]
  refine ⟨0, Finset.mem_univ 0, ?_⟩
  simp

/-- Structural characterization of elements in the extension block `extBaseSet ∪ extShiftSet`. -/
lemma mem_ext_iff {φ : K → K} {p : Ambient K} :
    p ∈ extBaseSet K ∪ extShiftSet K φ ↔
      ∃ y u : K, p = ((1 : ZMod 2), emb y, omegaSq * emb (y ^ 3) + emb u) ∧
        (u = 0 ∨ (y ≠ 0 ∧ u = φ y)) := by
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
      exact ⟨y, 0, by simp, Or.inl rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
      exact ⟨y, φ y, rfl, Or.inr ⟨(Finset.mem_erase.mp hy).1, rfl⟩⟩
  · rintro ⟨y, u, rfl, rfl | ⟨hy0, rfl⟩⟩
    · apply Finset.mem_union_left
      rw [extBaseSet, Finset.mem_image]
      exact ⟨y, Finset.mem_univ y, by simp⟩
    · apply Finset.mem_union_right
      rw [extShiftSet, Finset.mem_image]
      exact ⟨y, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩, rfl⟩

/-- Helper for 4-element zero sum inside the extension block. -/
lemma no_four_ext_zero {φ : K → K}
    (hφ0 : ∀ y : K, y ≠ 0 → φ y ≠ 0)
    (hφ_inj : ∀ y₁ y₂ : K, y₁ ≠ 0 → y₂ ≠ 0 → φ y₁ = φ y₂ → y₁ = y₂)
    {p₁ p₂ p₃ p₄ : Ambient K}
    (hp1 : p₁ ∈ extBaseSet K ∪ extShiftSet K φ)
    (hp2 : p₂ ∈ extBaseSet K ∪ extShiftSet K φ)
    (hp3 : p₃ ∈ extBaseSet K ∪ extShiftSet K φ)
    (hp4 : p₄ ∈ extBaseSet K ∪ extShiftSet K φ)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄)
    (hsum : p₁ + p₂ + p₃ + p₄ = 0) : False := by
  rcases (mem_ext_iff K).mp hp1 with ⟨y₁, u₁, rfl, hu1⟩
  rcases (mem_ext_iff K).mp hp2 with ⟨y₂, u₂, rfl, hu2⟩
  rcases (mem_ext_iff K).mp hp3 with ⟨y₃, u₃, rfl, hu3⟩
  rcases (mem_ext_iff K).mp hp4 with ⟨y₄, u₄, rfl, hu4⟩
  have hy_sum : y₁ + y₂ + y₃ + y₄ = 0 := by
    have h := (Prod.mk.inj (Prod.mk.inj hsum).2).1
    exact emb_injective (by simpa [emb_add] using h)
  have hz_eq : (omegaSq * emb (y₁ ^ 3) + emb u₁) + (omegaSq * emb (y₂ ^ 3) + emb u₂)
      + (omegaSq * emb (y₃ ^ 3) + emb u₃) + (omegaSq * emb (y₄ ^ 3) + emb u₄) = 0 :=
    (Prod.mk.inj (Prod.mk.inj hsum).2).2
  have hy3_sum : y₁ ^ 3 + y₂ ^ 3 + y₃ ^ 3 + y₄ ^ 3 = 0 := by
    have him := congrArg QuadExt.im hz_eq
    simp only [add_im, omegaSq_mul_emb_im, emb_im, add_zero, zero_im] at him
    exact him
  have hu_sum : u₁ + u₂ + u₃ + u₄ = 0 := by
    have hre := congrArg QuadExt.re hz_eq
    simp only [add_re, omegaSq_mul_emb_re, emb_re, zero_re] at hre
    have hreg : (y₁ ^ 3 + u₁) + (y₂ ^ 3 + u₂) + (y₃ ^ 3 + u₃) + (y₄ ^ 3 + u₄)
        = (y₁ ^ 3 + y₂ ^ 3 + y₃ ^ 3 + y₄ ^ 3) + (u₁ + u₂ + u₃ + u₄) := by ring
    rw [hreg, hy3_sum, zero_add] at hre
    exact hre
  -- Helper: if two points share the same fiber y, then y ≠ 0 and their u-sum is φ(y)!
  have same_fiber : ∀ {y a b : K},
      ((1 : ZMod 2), emb y, omegaSq * emb (y ^ 3) + emb a) ≠
      ((1 : ZMod 2), emb y, omegaSq * emb (y ^ 3) + emb b) →
      (a = 0 ∨ (y ≠ 0 ∧ a = φ y)) →
      (b = 0 ∨ (y ≠ 0 ∧ b = φ y)) →
      y ≠ 0 ∧ a + b = φ y := by
    intro y a b hne ha hb
    rcases ha with rfl | ⟨hy0, rfl⟩
    · rcases hb with rfl | ⟨hy0, rfl⟩
      · exact False.elim (hne rfl)
      · exact ⟨hy0, zero_add (φ y)⟩
    · rcases hb with rfl | ⟨_, rfl⟩
      · exact ⟨hy0, add_zero (φ y)⟩
      · exact False.elim (hne rfl)
  -- Helper: if y_a = y_b and y_c = y_d, then y_a ≠ y_c (otherwise 3 points in one fiber!)
  have finish_paired : ∀ {ya ua ub yc uc ud : K},
      ((1 : ZMod 2), emb ya, omegaSq * emb (ya ^ 3) + emb ua) ≠
      ((1 : ZMod 2), emb ya, omegaSq * emb (ya ^ 3) + emb ub) →
      ((1 : ZMod 2), emb yc, omegaSq * emb (yc ^ 3) + emb uc) ≠
      ((1 : ZMod 2), emb yc, omegaSq * emb (yc ^ 3) + emb ud) →
      ((1 : ZMod 2), emb ya, omegaSq * emb (ya ^ 3) + emb ua) ≠
      ((1 : ZMod 2), emb yc, omegaSq * emb (yc ^ 3) + emb uc) →
      ((1 : ZMod 2), emb ya, omegaSq * emb (ya ^ 3) + emb ua) ≠
      ((1 : ZMod 2), emb yc, omegaSq * emb (yc ^ 3) + emb ud) →
      (ua = 0 ∨ (ya ≠ 0 ∧ ua = φ ya)) →
      (ub = 0 ∨ (ya ≠ 0 ∧ ub = φ ya)) →
      (uc = 0 ∨ (yc ≠ 0 ∧ uc = φ yc)) →
      (ud = 0 ∨ (yc ≠ 0 ∧ ud = φ yc)) →
      ua + ub + (uc + ud) = 0 → False := by
    intro ya ua ub yc uc ud hab hcd hac had hua hub huc hud htot
    obtain ⟨hya0, hsab⟩ := same_fiber hab hua hub
    obtain ⟨hyc0, hscd⟩ := same_fiber hcd huc hud
    have hφeq : φ ya = φ yc := by
      rw [hsab, hscd] at htot
      exact CharTwo.add_eq_zero.mp htot
    have hyac : ya = yc := hφ_inj ya yc hya0 hyc0 hφeq
    subst hyac
    rcases hua with rfl | ⟨_, rfl⟩ <;> rcases huc with rfl | ⟨_, rfl⟩ <;>
      rcases hud with rfl | ⟨_, rfl⟩
    · exact hac rfl
    · exact hac rfl
    · exact had rfl
    · exact hcd rfl
    · exact hcd rfl
    · exact had rfl
    · exact hac rfl
    · exact hac rfl
  rcases gold_apn_char2 hy_sum hy3_sum with h12y | h13y | h23y
  · subst h12y
    have h34y : y₃ = y₄ := by
      rw [CharTwo.add_self_eq_zero, zero_add] at hy_sum
      exact CharTwo.add_eq_zero.mp hy_sum
    subst h34y
    exact finish_paired h12 h34 h13 h14 hu1 hu2 hu3 hu4 (by rw [← add_assoc]; exact hu_sum)
  · subst h13y
    have h24y : y₂ = y₄ := by
      have : (y₁ + y₁) + (y₂ + y₄) = 0 := by
        calc (y₁ + y₁) + (y₂ + y₄) = y₁ + y₂ + y₁ + y₄ := by ring
        _ = 0 := hy_sum
      rw [CharTwo.add_self_eq_zero, zero_add] at this
      exact CharTwo.add_eq_zero.mp this
    subst h24y
    have hu' : u₁ + u₃ + (u₂ + u₄) = 0 := by
      calc u₁ + u₃ + (u₂ + u₄) = u₁ + u₂ + u₃ + u₄ := by ring
      _ = 0 := hu_sum
    exact finish_paired h13 h24 h12 h14 hu1 hu3 hu2 hu4 hu'
  · subst h23y
    have h14y : y₁ = y₄ := by
      have : (y₂ + y₂) + (y₁ + y₄) = 0 := by
        calc (y₂ + y₂) + (y₁ + y₄) = y₁ + y₂ + y₂ + y₄ := by ring
        _ = 0 := hy_sum
      rw [CharTwo.add_self_eq_zero, zero_add] at this
      exact CharTwo.add_eq_zero.mp this
    subst h14y
    have hu' : u₂ + u₃ + (u₁ + u₄) = 0 := by
      calc u₂ + u₃ + (u₁ + u₄) = u₁ + u₂ + u₃ + u₄ := by ring
      _ = 0 := hu_sum
    exact finish_paired h23 h14 h12.symm h24 hu2 hu3 hu1 hu4 hu'

/-- Helper for 2 core + 2 extension points summing to 0. -/
lemma no_two_core_two_ext_zero {φ : K → K}
    {c₁ c₂ e₁ e₂ : Ambient K}
    (hc1 : c₁ ∈ coreSet K) (hc2 : c₂ ∈ coreSet K)
    (he1 : e₁ ∈ extBaseSet K ∪ extShiftSet K φ)
    (he2 : e₂ ∈ extBaseSet K ∪ extShiftSet K φ)
    (hcne : c₁ ≠ c₂)
    (hsum : c₁ + c₂ + e₁ + e₂ = 0) : False := by
  rcases Finset.mem_image.mp hc1 with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hc2 with ⟨x₂, _, rfl⟩
  rcases (mem_ext_iff K).mp he1 with ⟨y₁, u₁, rfl, _⟩
  rcases (mem_ext_iff K).mp he2 with ⟨y₂, u₂, rfl, _⟩
  have hxne : x₁ ≠ x₂ := fun h => hcne (by subst h; rfl)
  have hx_eq : x₁ + x₂ = emb y₁ + emb y₂ := by
    have h := (Prod.mk.inj (Prod.mk.inj hsum).2).1
    have h' : (x₁ + x₂) + (emb y₁ + emb y₂) = 0 := by
      simpa [add_assoc] using h
    exact CharTwo.add_eq_zero.mp h'
  have hyne : y₁ ≠ y₂ := by
    intro hy
    subst hy
    rw [CharTwo.add_self_eq_zero] at hx_eq
    exact hxne (CharTwo.add_eq_zero.mp hx_eq)
  have hz_eq : x₁ ^ 3 + x₂ ^ 3 = (omegaSq * emb (y₁ ^ 3) + emb u₁) + (omegaSq * emb (y₂ ^ 3) + emb u₂) := by
    have h := (Prod.mk.inj (Prod.mk.inj hsum).2).2
    have h' : (x₁ ^ 3 + x₂ ^ 3) + ((omegaSq * emb (y₁ ^ 3) + emb u₁) + (omegaSq * emb (y₂ ^ 3) + emb u₂)) = 0 := by
      simpa [add_assoc] using h
    exact CharTwo.add_eq_zero.mp h'
  exact cross_fiber_avoidance hyne hx_eq hz_eq

/-- **Theorem 1B (Sidon Property):** `subfieldSidonSet K φ` is a Sidon set in `F_2 × L × L`:
    no four pairwise distinct elements sum to `0`. -/
theorem subfieldSidonSet_isSidon {φ : K → K}
    (hφ0 : ∀ y : K, y ≠ 0 → φ y ≠ 0)
    (hφ_inj : ∀ y₁ y₂ : K, y₁ ≠ 0 → y₂ ≠ 0 → φ y₁ = φ y₂ → y₁ = y₂)
    {p₁ p₂ p₃ p₄ : Ambient K}
    (hp1 : p₁ ∈ subfieldSidonSet K φ)
    (hp2 : p₂ ∈ subfieldSidonSet K φ)
    (hp3 : p₃ ∈ subfieldSidonSet K φ)
    (hp4 : p₄ ∈ subfieldSidonSet K φ)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    p₁ + p₂ + p₃ + p₄ ≠ 0 := by
  intro hsum
  have fst_core : ∀ {p : Ambient K}, p ∈ coreSet K → p.1 = 0 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
  have fst_ext : ∀ {p : Ambient K}, p ∈ extBaseSet K ∪ extShiftSet K φ → p.1 = 1 := by
    intro p hp; rcases (mem_ext_iff K).mp hp with ⟨_, _, rfl, _⟩; rfl
  have hfst : p₁.1 + p₂.1 + p₃.1 + p₄.1 = 0 := (Prod.mk.inj hsum).1
  rcases Finset.mem_union.mp hp1 with h1 | h1 <;>
  rcases Finset.mem_union.mp hp2 with h2 | h2 <;>
  rcases Finset.mem_union.mp hp3 with h3 | h3 <;>
  rcases Finset.mem_union.mp hp4 with h4 | h4
  · -- 4 core
    rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨x₃, _, rfl⟩
    rcases Finset.mem_image.mp h4 with ⟨x₄, _, rfl⟩
    have hx := (Prod.mk.inj (Prod.mk.inj hsum).2).1
    have hz := (Prod.mk.inj (Prod.mk.inj hsum).2).2
    rcases gold_apn_char2 hx hz with rfl | rfl | rfl
    · exact h12 rfl
    · exact h13 rfl
    · exact h23 rfl
  · rw [fst_core h1, fst_core h2, fst_core h3, fst_ext h4] at hfst; revert hfst; decide
  · rw [fst_core h1, fst_core h2, fst_ext h3, fst_core h4] at hfst; revert hfst; decide
  · -- c1 c2 e3 e4
    exact no_two_core_two_ext_zero K h1 h2 h3 h4 h12 hsum
  · rw [fst_core h1, fst_ext h2, fst_core h3, fst_core h4] at hfst; revert hfst; decide
  · -- c1 e2 c3 e4
    have hsum' : p₁ + p₃ + p₂ + p₄ = 0 := by
      calc p₁ + p₃ + p₂ + p₄ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_zero K h1 h3 h2 h4 h13 hsum'
  · -- c1 e2 e3 c4
    have hsum' : p₁ + p₄ + p₂ + p₃ = 0 := by
      calc p₁ + p₄ + p₂ + p₃ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_zero K h1 h4 h2 h3 h14 hsum'
  · rw [fst_core h1, fst_ext h2, fst_ext h3, fst_ext h4] at hfst; revert hfst; decide
  · rw [fst_ext h1, fst_core h2, fst_core h3, fst_core h4] at hfst; revert hfst; decide
  · -- e1 c2 c3 e4
    have hsum' : p₂ + p₃ + p₁ + p₄ = 0 := by
      calc p₂ + p₃ + p₁ + p₄ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_zero K h2 h3 h1 h4 h23 hsum'
  · -- e1 c2 e3 c4
    have hsum' : p₂ + p₄ + p₁ + p₃ = 0 := by
      calc p₂ + p₄ + p₁ + p₃ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_zero K h2 h4 h1 h3 h24 hsum'
  · rw [fst_ext h1, fst_core h2, fst_ext h3, fst_ext h4] at hfst; revert hfst; decide
  · -- e1 e2 c3 c4
    have hsum' : p₃ + p₄ + p₁ + p₂ = 0 := by
      calc p₃ + p₄ + p₁ + p₂ = p₁ + p₂ + p₃ + p₄ := by abel
      _ = 0 := hsum
    exact no_two_core_two_ext_zero K h3 h4 h1 h2 h34 hsum'
  · rw [fst_ext h1, fst_ext h2, fst_core h3, fst_ext h4] at hfst; revert hfst; decide
  · rw [fst_ext h1, fst_ext h2, fst_ext h3, fst_core h4] at hfst; revert hfst; decide
  · -- 4 ext
    exact no_four_ext_zero K hφ0 hφ_inj h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 hsum

/-- **Theorem 1C (Minimum Distance ≥ 5):** Removing `0` yields a parity-check column set of
    size `|K|^2 + 2|K| - 2` with no linear dependence of weight 1, 2, 3, or 4. -/
theorem subfieldSidonSet_code_d_ge_5 {φ : K → K}
    (hφ0 : ∀ y : K, y ≠ 0 → φ y ≠ 0)
    (hφ_inj : ∀ y₁ y₂ : K, y₁ ≠ 0 → y₂ ≠ 0 → φ y₁ = φ y₂ → y₁ = y₂) :
    let C := (subfieldSidonSet K φ).erase 0
    C.card = (Fintype.card K) ^ 2 + 2 * Fintype.card K - 2 ∧
    (∀ a ∈ C, a ≠ 0) ∧
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → a + b ≠ 0) ∧
    (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0) ∧
    (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b + c + d ≠ 0) := by
  intro C
  have hmem0 : (0 : Ambient K) ∈ subfieldSidonSet K φ := zero_mem_subfieldSidonSet K φ
  have hcard : C.card = (Fintype.card K) ^ 2 + 2 * Fintype.card K - 2 := by
    rw [Finset.card_erase_of_mem hmem0, subfieldSidonSet_card K hφ0]
    have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
    have hsq : 1 ≤ (Fintype.card K) ^ 2 := by nlinarith
    omega
  refine ⟨hcard, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact (Finset.mem_erase.mp ha).1
  · intro a ha b hb hab hsum
    have hchar2 : ∀ x : Ambient K, x + x = 0 := fun x =>
      Prod.ext (CharTwo.add_self_eq_zero x.1)
        (Prod.ext (CharTwo.add_self_eq_zero x.2.1) (CharTwo.add_self_eq_zero x.2.2))
    have hba : a = b := by
      have := congrArg (· + b) hsum
      rw [add_assoc, hchar2 b, add_zero, zero_add] at this
      exact this
    exact hab hba
  · intro a ha b hb c hc hab hac hbc hsum
    have ha' := Finset.mem_erase.mp ha
    have hb' := Finset.mem_erase.mp hb
    have hc' := Finset.mem_erase.mp hc
    exact subfieldSidonSet_isSidon K hφ0 hφ_inj ha'.2 hb'.2 hc'.2 hmem0
      hab hac ha'.1 hbc hb'.1 hc'.1 (by simpa using hsum)
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    exact subfieldSidonSet_isSidon K hφ0 hφ_inj
      (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2
      (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hd).2
      hab hac had hbc hbd hcd

/-- **Theorem 1D (Exact Minimum Distance = 5):** When `φ 1 = 1`, the five distinct nonzero columns
    `(0, 1, 1)`, `(0, ω, 1)`, `(0, ω^2, 1)`, `(1, 1, ω^2)`, `(1, 1, ω^2 + 1)` lie in `C` and sum to `0`. -/
theorem subfieldSidonSet_weightFive {φ : K → K} (hφ1 : φ 1 = 1) :
    let C := (subfieldSidonSet K φ).erase 0
    let c₁ : Ambient K := (0, 1, 1)
    let c₂ : Ambient K := (0, omega, 1)
    let c₃ : Ambient K := (0, omegaSq, 1)
    let c₄ : Ambient K := (1, 1, omegaSq)
    let c₅ : Ambient K := (1, 1, omegaSq + 1)
    c₁ ∈ C ∧ c₂ ∈ C ∧ c₃ ∈ C ∧ c₄ ∈ C ∧ c₅ ∈ C ∧
    c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₁ ≠ c₅ ∧
    c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ c₂ ≠ c₅ ∧
    c₃ ≠ c₄ ∧ c₃ ≠ c₅ ∧ c₄ ≠ c₅ ∧
    c₁ + c₂ + c₃ + c₄ + c₅ = 0 := by
  intro C c₁ c₂ c₃ c₄ c₅
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hc1 : c₁ ∈ C := by
    rw [Finset.mem_erase]
    refine ⟨fun h => h10 (congrArg (fun p : Ambient K => p.2.1.re) h), ?_⟩
    apply Finset.mem_union_left
    rw [coreSet, Finset.mem_image]
    exact ⟨1, Finset.mem_univ 1, by simp [c₁]⟩
  have hc2 : c₂ ∈ C := by
    rw [Finset.mem_erase]
    refine ⟨fun h => h10 (congrArg (fun p : Ambient K => p.2.1.im) h), ?_⟩
    apply Finset.mem_union_left
    rw [coreSet, Finset.mem_image]
    exact ⟨omega, Finset.mem_univ omega, by simp [c₂, omega_cube_char2]⟩
  have hc3 : c₃ ∈ C := by
    rw [Finset.mem_erase]
    refine ⟨fun h => h10 (congrArg (fun p : Ambient K => p.2.1.re) h), ?_⟩
    apply Finset.mem_union_left
    rw [coreSet, Finset.mem_image]
    exact ⟨omegaSq, Finset.mem_univ omegaSq, by simp [c₃, omegaSq_cube_char2]⟩
  have hc4 : c₄ ∈ C := by
    rw [Finset.mem_erase]
    refine ⟨fun h => h01 (congrArg Prod.fst h).symm, ?_⟩
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    rw [extBaseSet, Finset.mem_image]
    exact ⟨1, Finset.mem_univ 1, by simp [c₄]⟩
  have hc5 : c₅ ∈ C := by
    rw [Finset.mem_erase]
    refine ⟨fun h => h01 (congrArg Prod.fst h).symm, ?_⟩
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    rw [extShiftSet, Finset.mem_image]
    exact ⟨1, Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩, by simp [c₅, hφ1]⟩
  refine ⟨hc1, hc2, hc3, hc4, hc5,
    fun h => h10 (congrArg (fun p : Ambient K => p.2.1.re) h),
    fun h => h10 (congrArg (fun p : Ambient K => p.2.1.im) h).symm,
    fun h => h01 (congrArg Prod.fst h),
    fun h => h01 (congrArg Prod.fst h),
    fun h => h10 (congrArg (fun p : Ambient K => p.2.1.re) h).symm,
    fun h => h01 (congrArg Prod.fst h),
    fun h => h01 (congrArg Prod.fst h),
    fun h => h01 (congrArg Prod.fst h),
    fun h => h01 (congrArg Prod.fst h),
    fun h => by
      have hre : (1 : K) = (1 : K) + 1 := congrArg (fun p : Ambient K => p.2.2.re) h
      rw [CharTwo.add_self_eq_zero] at hre
      exact h10 hre,
    ?_⟩
  ext
  · change (0 : ZMod 2) + 0 + 0 + 1 + 1 = 0; decide
  · change ((1 : QuadExt K) + omega + omegaSq + 1 + 1).re = 0
    simp [omega, omegaSq, CharTwo.add_self_eq_zero]
  · change ((1 : QuadExt K) + omega + omegaSq + 1 + 1).im = 0
    simp [omega, omegaSq, CharTwo.add_self_eq_zero]
  · change ((1 : QuadExt K) + 1 + 1 + omegaSq + (omegaSq + 1)).re = 0
    simp only [add_re, one_re, omegaSq]
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    calc (1 : K) + 1 + 1 + 1 + (1 + 1) = (2 : K) * 3 := by ring
    _ = 0 := by rw [h2, zero_mul]
  · change ((1 : QuadExt K) + 1 + 1 + omegaSq + (omegaSq + 1)).im = 0
    simp [omegaSq, CharTwo.add_self_eq_zero]

/-- Algebraic core lemma for full rank: in any finite field `L` of char 2 with `|L| > 4`,
    the additive subgroup generated by `{a^2 b + a b^2 : a, b ∈ L}` equals all of `L`. -/
lemma cubic_polar_span_eq_top {L : Type*} [Field L] [Fintype L] [DecidableEq L] [CharP L 2]
    (hcard : 4 < Fintype.card L) :
    AddSubgroup.closure { z : L | ∃ a b : L, z = a ^ 2 * b + a * b ^ 2 } = ⊤ := by
  classical
  set H : AddSubgroup L := AddSubgroup.closure { z : L | ∃ a b : L, z = a ^ 2 * b + a * b ^ 2 }
  -- Define the Artin-Schreier additive homomorphism f(x) = x^2 + x
  let f : L →+ L :=
    { toFun := fun x => x ^ 2 + x
      map_zero' := by simp
      map_add' := fun x y => by
        have h2 : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
        calc (x + y) ^ 2 + (x + y) = (x ^ 2 + x) + (y ^ 2 + y) + (2 : L) * (x * y) := by ring
        _ = (x ^ 2 + x) + (y ^ 2 + y) := by rw [h2, zero_mul, add_zero] }
  have hker : ∀ x : L, f x = 0 ↔ x = 0 ∨ x = 1 := by
    intro x
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hfac : x ^ 2 + x = x * (x + 1) := by ring
    rw [hfac, mul_eq_zero, CharTwo.add_eq_zero]
  let S0 : Finset L := Finset.univ.image f
  have hS0_mem : ∀ y : L, y ∈ S0 ↔ y ∈ f.range := by
    intro y
    simp only [S0, Finset.mem_image, Finset.mem_univ, true_and, AddMonoidHom.mem_range]
  have hfib2 : ∀ y ∈ S0, (Finset.univ.filter (fun z : L => f z = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    have hset : Finset.univ.filter (fun z : L => f z = f x) = {x, x + 1} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      have heq : f z = f x ↔ f (z + x) = 0 := by
        rw [map_add, CharTwo.add_eq_zero]
      rw [heq, hker]
      constructor
      · rintro (h0 | h1)
        · exact Or.inl (CharTwo.add_eq_zero.mp h0)
        · right
          have := congrArg (· + x) h1
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm] at this
          exact this
      · rintro (rfl | rfl)
        · exact Or.inl (CharTwo.add_self_eq_zero _)
        · right
          rw [add_comm _ 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hset, Finset.card_pair]
    intro h
    have := congrArg (x + ·) h
    rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
    exact zero_ne_one this
  have hrange_card : 2 * S0.card = Fintype.card L := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset L)) (t := S0) (f := f)
      (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    rw [Finset.card_univ, Finset.sum_congr rfl (fun y hy => hfib2 y hy),
      Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  have hle : f.range ≤ H := by
    rintro z ⟨x, rfl⟩
    apply AddSubgroup.subset_closure
    exact ⟨1, x, by simp [f]; ring⟩
  by_contra hne
  let Hfin : Finset L := Finset.univ.filter (· ∈ H)
  have hH_card_lt : Hfin.card < Fintype.card L := by
    have hsub : (H : Set L) ≠ Set.univ := by
      intro hu; apply hne; ext x
      have hx := Set.ext_iff.mp hu x
      simpa using hx
    have hlt : Hfin.card < (Finset.univ : Finset L).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, ?_⟩
      intro heq
      apply hsub
      ext x
      have := Finset.ext_iff.mp heq x
      simpa [Hfin] using this
    simpa [Finset.card_univ] using hlt
  have hH_eq : H = f.range := by
    ext x
    constructor
    · intro hxH
      by_contra hxR
      let S1 : Finset L := S0.image (x + ·)
      have hS0_sub : S0 ⊆ Hfin := by
        intro y hy
        simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hle ((hS0_mem y).mp hy)
      have hS1_sub : S1 ⊆ Hfin := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact H.add_mem hxH (hle ((hS0_mem z).mp hz))
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro y hy0 hy1
        rcases Finset.mem_image.mp hy1 with ⟨z, hz0, rfl⟩
        rcases (hS0_mem _).mp hy0 with ⟨a, ha⟩
        rcases (hS0_mem z).mp hz0 with ⟨b, hb⟩
        apply hxR
        refine ⟨a + b, ?_⟩
        rw [map_add, ha, hb, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hS1_card : S1.card = S0.card :=
        Finset.card_image_of_injective S0 (fun _ _ h => add_left_cancel h)
      have hunion_sub : S0 ∪ S1 ⊆ Hfin := Finset.union_subset hS0_sub hS1_sub
      have hle_H := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, hS1_card] at hle_H
      omega
    · exact fun hx => hle hx
  -- Stabilizer R = { r ∈ L | ∀ z ∈ H, r * z ∈ H } is a proper subfield of L containing all cubes!
  let R : Set L := { r : L | ∀ z ∈ H, r * z ∈ H }
  have hR_add : ∀ {r₁ r₂}, r₁ ∈ R → r₂ ∈ R → r₁ + r₂ ∈ R := by
    intro r₁ r₂ h1 h2 z hz
    rw [add_mul]
    exact H.add_mem (h1 z hz) (h2 z hz)
  have hR_mul : ∀ {r₁ r₂}, r₁ ∈ R → r₂ ∈ R → r₁ * r₂ ∈ R := by
    intro r₁ r₂ h1 h2 z hz
    rw [mul_assoc]
    exact h1 _ (h2 z hz)
  have hR_inv : ∀ {r}, r ∈ R → r ≠ 0 → r⁻¹ ∈ R := by
    intro r hr hr0
    -- Multiplication by r is an injective map H → H, hence surjective on finite H!
    have hinj : Function.Injective (fun z : H => (⟨r * z.1, hr z.1 z.2⟩ : H)) := by
      intro a b hab
      ext
      have := congrArg Subtype.val hab
      exact mul_left_cancel₀ hr0 this
    have hsurj := Finite.surjective_of_injective hinj
    intro z hz
    rcases hsurj ⟨z, hz⟩ with ⟨⟨w, hw⟩, hEq⟩
    have hrz : r * w = z := congrArg Subtype.val hEq
    have : r⁻¹ * z = w := by rw [← hrz, inv_mul_cancel_left₀ hr0]
    rw [this]
    exact hw
  -- R ≠ Set.univ: pick u ∈ H \ {0} and v ∉ H; then v * u⁻¹ ∉ R!
  have hHfin_eq_S0 : Hfin = S0 := by
    ext x
    simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and, hS0_mem, hH_eq]
  have hH_gt1 : 1 < Hfin.card := by
    rw [hHfin_eq_S0]; omega
  have hex_u : ∃ u ∈ H, u ≠ 0 := by
    by_contra hno
    push Not at hno
    have hsub : Hfin ⊆ ({0} : Finset L) := by
      intro x hx
      simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hno x hx]
    have hle1 := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle1
    omega
  rcases hex_u with ⟨u, huH, hu0⟩
  have hex_v : ∃ v : L, v ∉ H := by
    by_contra hall
    push Not at hall
    apply hne; ext x; simp [hall x]
  rcases hex_v with ⟨v, hvH⟩
  have hex_w : ∃ w : L, w ∉ R := by
    refine ⟨v * u⁻¹, fun hmem => hvH ?_⟩
    have := hmem u huH
    rwa [mul_assoc, inv_mul_cancel₀ hu0, mul_one] at this
  rcases hex_w with ⟨w, hwR⟩
  -- Map (r₁, r₂) ↦ r₁ + r₂ * w is injective from R × R → L, so |R|^2 ≤ |L|!
  let Rfin : Finset L := Finset.univ.filter (· ∈ R)
  have hR_sq : Rfin.card * Rfin.card ≤ Fintype.card L := by
    have hinj : Function.Injective (fun p : Rfin × Rfin => p.1.1 + p.2.1 * w) := by
      rintro ⟨⟨a₁, ha1⟩, ⟨b₁, hb1⟩⟩ ⟨⟨a₂, ha2⟩, ⟨b₂, hb2⟩⟩ heq
      simp only [Rfin, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 hb1 ha2 hb2
      by_cases hbe : b₁ = b₂
      · subst hbe
        have hae : a₁ = a₂ := add_right_cancel heq
        subst hae; rfl
      · exfalso
        have hdiff : (b₁ + b₂) * w = a₁ + a₂ := by
          have h1 : (a₁ + a₂) + (b₁ + b₂) * w = 0 := by
            have := CharTwo.add_eq_zero.mpr heq
            calc (a₁ + a₂) + (b₁ + b₂) * w = (a₁ + b₁ * w) + (a₂ + b₂ * w) := by ring
            _ = 0 := this
          exact (CharTwo.add_eq_zero.mp h1).symm
        have hbne : b₁ + b₂ ≠ 0 := fun h => hbe (CharTwo.add_eq_zero.mp h)
        have hw_eq : w = (b₁ + b₂)⁻¹ * (a₁ + a₂) := by
          rw [← hdiff, inv_mul_cancel_left₀ hbne]
        rw [hw_eq] at hwR
        exact hwR (hR_mul (hR_inv (hR_add hb1 hb2) hbne) (hR_add ha1 ha2))
    have hle := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_prod] using hle
  -- Every cube c^3 belongs to R!
  have hcube_R : ∀ c : L, c ^ 3 ∈ R := by
    intro c z hz
    rw [hH_eq] at hz ⊢
    rcases hz with ⟨x, rfl⟩
    rw [← hH_eq]
    apply AddSubgroup.subset_closure
    refine ⟨c, c * x, ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  -- Cube map c ↦ c^3 from L \ {0} to R \ {0} is at most 3-to-1 (pure field proof, no Polynomial!),
  -- so |L| - 1 ≤ 3 * (|R| - 1)!
  have hcube_fiber : ∀ r : L, ((Finset.univ.erase (0 : L)).filter (fun c : L => c ^ 3 = r)).card ≤ 3 := by
    intro r
    set fib := (Finset.univ.erase (0 : L)).filter (fun c : L => c ^ 3 = r)
    by_cases hne : fib.Nonempty
    · rcases hne with ⟨c₁, hc1⟩
      have hc1_mem := Finset.mem_filter.mp hc1
      by_cases hne2 : (fib.erase c₁).Nonempty
      · rcases hne2 with ⟨c₂, hc2⟩
        have hc2_er := Finset.mem_erase.mp hc2
        have hc2_mem := Finset.mem_filter.mp hc2_er.2
        have hsub : fib ⊆ {c₁, c₂, c₁ + c₂} := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : c = c₁
          · exact Or.inl h1
          · right
            have hc_mem := Finset.mem_filter.mp hc
            have h2L : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
            have hquad : ∀ x : L, x ^ 3 = c₁ ^ 3 → x ≠ c₁ → x ^ 2 + x * c₁ + c₁ ^ 2 = 0 := by
              intro x hx3 hxne
              have hfac : (x + c₁) * (x ^ 2 + x * c₁ + c₁ ^ 2) = x ^ 3 + c₁ ^ 3 := by
                have hid : (x + c₁) * (x ^ 2 + x * c₁ + c₁ ^ 2)
                    = (x ^ 3 + c₁ ^ 3) + (2 : L) * (x ^ 2 * c₁ + x * c₁ ^ 2) := by ring
                rw [h2L, zero_mul, add_zero] at hid
                exact hid
              have hsum0 : x ^ 3 + c₁ ^ 3 = 0 := by rw [hx3, CharTwo.add_self_eq_zero]
              rw [hsum0] at hfac
              rcases mul_eq_zero.mp hfac with hlin | hq
              · exact False.elim (hxne (CharTwo.add_eq_zero.mp hlin))
              · exact hq
            have hq_c : c ^ 2 + c * c₁ + c₁ ^ 2 = 0 := hquad c (hc_mem.2.trans hc1_mem.2.symm) h1
            have hq_c2 : c₂ ^ 2 + c₂ * c₁ + c₁ ^ 2 = 0 := hquad c₂ (hc2_mem.2.trans hc1_mem.2.symm) hc2_er.1
            have hdiff : (c + c₂) * (c + c₂ + c₁) = 0 := by
              have hid : (c + c₂) * (c + c₂ + c₁)
                  = (c ^ 2 + c * c₁ + c₁ ^ 2) + (c₂ ^ 2 + c₂ * c₁ + c₁ ^ 2)
                    + (2 : L) * (c * c₂ - c₁ ^ 2) := by ring
              rw [h2L, zero_mul, add_zero, hq_c, hq_c2, add_zero] at hid
              exact hid
            rcases mul_eq_zero.mp hdiff with hcc2 | hcc12
            · exact Or.inl (CharTwo.add_eq_zero.mp hcc2)
            · right
              exact CharTwo.add_eq_zero.mp (show c + (c₁ + c₂) = 0 by
                calc c + (c₁ + c₂) = c + c₂ + c₁ := by ring
                _ = 0 := hcc12)
        calc fib.card ≤ ({c₁, c₂, c₁ + c₂} : Finset L).card := Finset.card_le_card hsub
          _ ≤ 3 := by
            have h1 := Finset.card_insert_le c₁ {c₂, c₁ + c₂}
            have h2 := Finset.card_insert_le c₂ {c₁ + c₂}
            simp at h1 h2
            omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne2
        have hsub : fib ⊆ {c₁} := by
          intro c hc
          by_contra hnc
          have hne_c : c ≠ c₁ := by simpa using hnc
          have : c ∈ fib.erase c₁ := Finset.mem_erase.mpr ⟨hne_c, hc⟩
          rw [hne2] at this
          simp at this
        have := Finset.card_le_card hsub
        simp at this
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hcount : (Finset.univ.erase (0 : L)).card ≤ 3 * (Rfin.erase 0).card := by
    have hfib_sum := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.erase (0 : L)) (t := Rfin.erase 0) (f := fun c : L => c ^ 3)
      (fun c hc => by
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
          Rfin, Finset.mem_filter] at hc ⊢
        exact ⟨pow_ne_zero 3 hc, hcube_R c⟩)
    rw [hfib_sum]
    calc ∑ r ∈ Rfin.erase 0, ((Finset.univ.erase (0 : L)).filter (fun c => c ^ 3 = r)).card
        ≤ ∑ _r ∈ Rfin.erase 0, 3 := Finset.sum_le_sum (fun r _ => hcube_fiber r)
      _ = (Rfin.erase 0).card * 3 := by simp
      _ = 3 * (Rfin.erase 0).card := mul_comm _ _
  have h0R : (0 : L) ∈ Rfin := by
    simp only [Rfin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro z _
    rw [zero_mul]
    exact H.zero_mem
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Finset.card_erase_of_mem h0R] at hcount
  -- Combine |L| - 1 ≤ 3*(|R| - 1) and |R|^2 ≤ |L| with |L| > 4 => contradiction!
  have hR_ge1 : 1 ≤ Rfin.card := Finset.card_pos.mpr ⟨0, h0R⟩
  have h3R : Fintype.card L + 2 ≤ 3 * Rfin.card := by omega
  nlinarith

/-- **Theorem 1E (Full Binary Rank `4h + 1`):** For any `K` with `|K| ≥ 3` (all odd `h ≥ 3`),
    the nonzero columns `C = S(K, φ) \ {0}` span the entire `F_2`-vector space `ZMod 2 × L × L`. -/
theorem subfieldSidonSet_fullSpan {φ : K → K} (hK : 3 ≤ Fintype.card K) :
    Submodule.span (ZMod 2) (↑((subfieldSidonSet K φ).erase 0) : Set (Ambient K)) = ⊤ := by
  let S := Submodule.span (ZMod 2) (↑((subfieldSidonSet K φ).erase 0) : Set (Ambient K))
  have hcore_mem : ∀ x : QuadExt K, ((0 : ZMod 2), x, x ^ 3) ∈ S := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by decide)]
      exact S.zero_mem
    · apply Submodule.subset_span
      simp only [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun h => hx (Prod.mk.inj (Prod.mk.inj h).2).1, ?_⟩
      apply Finset.mem_union_left
      rw [coreSet, Finset.mem_image]
      exact ⟨x, Finset.mem_univ x, rfl⟩
  -- Every (0, 0, a^2 b + a b^2) is in S!
  have hpolar_mem : ∀ a b : QuadExt K, ((0 : ZMod 2), (0 : QuadExt K), a ^ 2 * b + a * b ^ 2) ∈ S := by
    intro a b
    have hsum := S.add_mem (S.add_mem (hcore_mem a) (hcore_mem b)) (hcore_mem (a + b))
    have hEq : ((0 : ZMod 2), a, a ^ 3) + ((0 : ZMod 2), b, b ^ 3) + ((0 : ZMod 2), a + b, (a + b) ^ 3)
        = ((0 : ZMod 2), (0 : QuadExt K), a ^ 2 * b + a * b ^ 2) := by
      ext
      · change (0 : ZMod 2) + 0 + 0 = 0; decide
      · change (a + b + (a + b)).re = 0
        rw [CharTwo.add_self_eq_zero]; rfl
      · change (a + b + (a + b)).im = 0
        rw [CharTwo.add_self_eq_zero]; rfl
      · have h2 : (2 : QuadExt K) = 0 := by simpa using CharP.cast_eq_zero (QuadExt K) 2
        have hc : a ^ 3 + b ^ 3 + (a + b) ^ 3 = a ^ 2 * b + a * b ^ 2 := by
          have hid : a ^ 3 + b ^ 3 + (a + b) ^ 3
              = (a ^ 2 * b + a * b ^ 2) + (2 : QuadExt K) * (a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2) := by ring
          rw [h2, zero_mul, add_zero] at hid
          exact hid
        exact congrArg QuadExt.re hc
      · have h2 : (2 : QuadExt K) = 0 := by simpa using CharP.cast_eq_zero (QuadExt K) 2
        have hc : a ^ 3 + b ^ 3 + (a + b) ^ 3 = a ^ 2 * b + a * b ^ 2 := by
          have hid : a ^ 3 + b ^ 3 + (a + b) ^ 3
              = (a ^ 2 * b + a * b ^ 2) + (2 : QuadExt K) * (a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2) := by ring
          rw [h2, zero_mul, add_zero] at hid
          exact hid
        exact congrArg QuadExt.im hc
    rwa [hEq] at hsum
  -- By cubic_polar_span_eq_top, every (0, 0, z) is in S!
  have hz_mem : ∀ z : QuadExt K, ((0 : ZMod 2), (0 : QuadExt K), z) ∈ S := by
    have hLcard : 4 < Fintype.card (QuadExt K) := by
      rw [QuadExt.card_eq]; nlinarith
    have htop := cubic_polar_span_eq_top hLcard
    let T : AddSubgroup (QuadExt K) :=
      { carrier := { z : QuadExt K | ((0 : ZMod 2), (0 : QuadExt K), z) ∈ S }
        zero_mem' := S.zero_mem
        add_mem' := fun ha hb => by simpa using S.add_mem ha hb
        neg_mem' := fun ha => by simpa using S.neg_mem ha }
    have hle : AddSubgroup.closure { z : QuadExt K | ∃ a b : QuadExt K, z = a ^ 2 * b + a * b ^ 2 } ≤ T := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨a, b, rfl⟩
      exact hpolar_mem a b
    rw [htop] at hle
    intro z
    exact hle trivial
  -- Hence every (0, x, 0) is in S!
  have hx_mem : ∀ x : QuadExt K, ((0 : ZMod 2), x, (0 : QuadExt K)) ∈ S := by
    intro x
    have hsum := S.add_mem (hcore_mem x) (hz_mem (x ^ 3))
    have hEq : ((0 : ZMod 2), x, x ^ 3) + ((0 : ZMod 2), (0 : QuadExt K), x ^ 3) = ((0 : ZMod 2), x, 0) := by
      ext
      · simp
      · simp
      · simp
      · exact congrArg QuadExt.re (CharTwo.add_self_eq_zero (x ^ 3))
      · exact congrArg QuadExt.im (CharTwo.add_self_eq_zero (x ^ 3))
    rwa [hEq] at hsum
  -- And (1, 0, 0) ∈ extBaseSet ⊆ C ⊆ S!
  have he0_mem : ((1 : ZMod 2), (0 : QuadExt K), (0 : QuadExt K)) ∈ S := by
    apply Submodule.subset_span
    simp only [Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun h => (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h), ?_⟩
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    rw [extBaseSet, Finset.mem_image]
    exact ⟨0, Finset.mem_univ 0, by simp⟩
  -- Combine to cover every (e, x, z) ∈ ZMod 2 × L × L!
  rw [eq_top_iff]
  rintro ⟨e, x, z⟩ _
  have hxz : ((0 : ZMod 2), x, z) ∈ S := by
    have := S.add_mem (hx_mem x) (hz_mem z)
    simpa using this
  have h01 : e = 0 ∨ e = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) e
  rcases h01 with rfl | rfl
  · exact hxz
  · have h := S.add_mem he0_mem hxz
    have hEq : ((1 : ZMod 2), (0 : QuadExt K), (0 : QuadExt K)) + ((0 : ZMod 2), x, z) = (1, x, z) := by
      simp
    rwa [hEq] at h

end Construction

/-- **Theorem 1F (Optimal Distance-6 Parity Extension via Hamming Bound):**
    For every `h ≥ 3`, the overall parity extension of length `N = 2^(2*h) + 2^(h+1) - 1`
    and redundancy `4*h + 2` satisfies `∑_{j=0}^3 C(N, j) > 2^(4*h + 2)`, so minimum distance `≥ 7`
    is impossible and the parity extension has optimal minimum distance `6`. -/
theorem subfieldSidonSet_parity_hamming_optimal {h : ℕ} (hh : 3 ≤ h) :
    let N := 2 ^ (2 * h) + 2 ^ (h + 1) - 1
    2 ^ (4 * h + 2) < 1 + N + N.choose 2 + N.choose 3 := by
  intro N
  have h2h : 8 ≤ 2 ^ h := by
    calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
  have hN_ge : 2 ^ (2 * h) + 2 ≤ N := by
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    omega
  -- Simple clean lower bound: 6 * C(N, 3) = N*(N-1)*(N-2) ≥ 2^(2h) * 2^(2h) * (2^(2h) - 1) > 6 * 2^(4h+2) = 24 * 2^(4h)
  -- because 2^(2h) ≥ 64 > 25!
  have hN2 : 2 ^ (2 * h) ≤ N - 2 := by omega
  have hN1 : 2 ^ (2 * h) ≤ N - 1 := by omega
  have hN0 : 2 ^ (2 * h) ≤ N := by omega
  have hchoose3 : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
    have hdf := Nat.descFactorial_eq_factorial_mul_choose N 3
    have hfac3 : Nat.factorial 3 = 6 := by decide
    rw [hfac3] at hdf
    rw [← hdf]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  have hpow6 : 2 ^ (2 * h) * 2 ^ (2 * h) * 2 ^ (2 * h) ≤ N * (N - 1) * (N - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hN0 hN1) hN2
  have h64 : 64 ≤ 2 ^ (2 * h) := by
    have : 2 ^ (2 * h) = (2 ^ h) ^ 2 := by rw [← pow_mul, mul_comm]
    nlinarith
  have h4h : 2 ^ (4 * h + 2) = 4 * (2 ^ (2 * h) * 2 ^ (2 * h)) := by
    have : 2 ^ (4 * h + 2) = 4 * 2 ^ (4 * h) := by ring
    have h4 : 2 ^ (4 * h) = 2 ^ (2 * h) * 2 ^ (2 * h) := by rw [← pow_add]; congr 1; omega
    omega
  -- 6 * 2^(4h+2) = 24 * 2^(4h) < 64 * 2^(4h) ≤ 2^(6h) ≤ 6 * C(N, 3) => 2^(4h+2) < C(N, 3)!
  have hstrict : 6 * 2 ^ (4 * h + 2) < 6 * N.choose 3 := by
    rw [hchoose3, h4h]
    have hpos : 0 < 2 ^ (2 * h) * 2 ^ (2 * h) := by positivity
    nlinarith
  omega

/-- **Theorem 1G (Strict Improvement over Thornburgh 2025 for All `h ≥ 5`):**
    Thornburgh's bound in `F_2^{4h+1}` is `2^{2h} + 2 k + 1` where `k = ⌊(2^{h+3/2} + 1)/4⌋`,
    so `4 k ≤ ⌊2^{h+3/2}⌋ + 1 ≤ Nat.sqrt (2^(2*h+3)) + 1`.
    We prove that for EVERY `h ≥ 5` (hence all odd `h ≥ 5`, `r = 8k + 5 ≥ 21`),
    our explicit Sidon set size `2^{2h} + 2^{h+1} - 1` strictly exceeds `2^{2h} + 2 k + 1`! -/
theorem subfieldSidonSet_beats_thornburgh {h k : ℕ} (hh : 5 ≤ h)
    (hk : 4 * k ≤ Nat.sqrt (2 ^ (2 * h + 3)) + 1) :
    2 ^ (2 * h) + 2 * k + 1 < 2 ^ (2 * h) + 2 ^ (h + 1) - 1 := by
  -- Suffices to show 2*k + 2 < 2^(h+1), i.e. 4*k + 4 < 2^(h+2), i.e. sqrt(2^(2h+3)) + 5 < 2^(h+2),
  -- i.e. 2^(2h+3) < (2^(h+2) - 5)^2!
  have h2h : 32 ≤ 2 ^ h := by
    calc 32 = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
  have hsq_lt : 2 ^ (2 * h + 3) < (2 ^ (h + 2) - 5) ^ 2 := by
    have hA : 2 ^ (2 * h + 3) = 8 * (2 ^ h) ^ 2 := by
      have : 2 ^ (2 * h) = (2 ^ h) ^ 2 := by rw [← pow_mul, mul_comm]
      calc 2 ^ (2 * h + 3) = 8 * 2 ^ (2 * h) := by ring
      _ = 8 * (2 ^ h) ^ 2 := by rw [this]
    have hB : 2 ^ (h + 2) = 4 * 2 ^ h := by ring
    rw [hA, hB]
    have hge : 5 ≤ 4 * 2 ^ h := by omega
    zify [hge]
    nlinarith
  have hsqrt_lt : Nat.sqrt (2 ^ (2 * h + 3)) < 2 ^ (h + 2) - 5 := by
    by_contra hge
    push Not at hge
    have h1 : (2 ^ (h + 2) - 5) ^ 2 ≤ (Nat.sqrt (2 ^ (2 * h + 3))) ^ 2 :=
      Nat.pow_le_pow_left hge 2
    have h2 : (Nat.sqrt (2 ^ (2 * h + 3))) ^ 2 ≤ 2 ^ (2 * h + 3) := by
      rw [sq]
      exact Nat.sqrt_le _
    omega
  have hpow1 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hpow2 : 2 ^ (h + 2) = 4 * 2 ^ h := by ring
  omega

end ApnSidon
