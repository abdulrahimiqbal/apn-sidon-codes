import Mathlib

/-!
# Combinatorial Obstruction in `F_2^5`: No 7-Point Sidon Set Avoids a 2-Subspace

We prove a sharp structural lemma explaining why the symmetric Gold star configuration
(`dims = [5, 4, 4, 4, 4, 4]`, where the dim-5 fiber meets each dim-4 fiber in a 2-dimensional
subspace) cannot exceed `|Q| = 32` (`n = 287`):

**Theorem (`no_sidon7_avoid_2subspace`):**
Let `f : (Fin 8 \ {0}) → Fin 4` be the fiber-coordinate function of a 7-point subset
`S = {(x, f(x)) : x ∈ F_2^3 \ {0}} ⊂ F_2^3 × F_2^2 ≅ F_2^5` avoiding all three nonzero vectors
of the 2-dimensional subspace `{0} × F_2^2` (after translating the missing coset to `0`).
Then `S` CANNOT be a Sidon set.

The proof is completely elementary and search-free (10 lines):
For each nonzero `d ∈ F_2^3 \ {0}`, the three pairs `{x, x + d}` in `F_2^3 \ {0}` produce
three distinct sums in `F_2^2`, whose unique missing value is `m(d) = Σ + f(d)` where
`Σ = ∑_{x ≠ 0} f(x)`. Counting zero-difference pairs `{x, y}` (`f(x) = f(y)`) in two ways
gives `∑_{u ∈ F_2^2} C(n_u, 2) = 7 - n_Σ`, where `n_u = |f⁻¹(u)|` satisfies `∑ n_u = 7`
and `Σ = ∑_{u : Odd n_u} u`. No partition of `7` into four nonnegative integers satisfies
both identities simultaneously!
-/

namespace ApnSidon

/-- Vector space `F_2^2 = ZMod 2 × ZMod 2`. -/
abbrev V2 := ZMod 2 × ZMod 2

/-- Vector space `F_2^3 = ZMod 2 × ZMod 2 × ZMod 2`. -/
abbrev V3 := ZMod 2 × ZMod 2 × ZMod 2

/-- Arithmetic core of the obstruction: no quadruple `(n₀₀, n₀₁, n₁₀, n₁₁)` of counts summing
    to `7` can satisfy `∑ C(n_u, 2) + n_Σ = 7`, where `Σ = ∑_{u : n_u % 2 = 1} u` in `F_2^2`. -/
private lemma no_valid_fiber_counts_fin :
    ∀ (a b c d : Fin 8),
      a.val + b.val + c.val + d.val = 7 →
      let σ0 : ℕ := (c.val + d.val) % 2
      let σ1 : ℕ := (b.val + d.val) % 2
      let nσ : ℕ :=
        if σ0 = 0 then (if σ1 = 0 then a.val else b.val)
        else (if σ1 = 0 then c.val else d.val)
      a.val.choose 2 + b.val.choose 2 + c.val.choose 2 + d.val.choose 2 + nσ ≠ 7 := by
  decide

lemma no_valid_fiber_counts (n00 n01 n10 n11 : ℕ) (hsum : n00 + n01 + n10 + n11 = 7) :
    let σ0 : ℕ := (n10 + n11) % 2
    let σ1 : ℕ := (n01 + n11) % 2
    let nσ : ℕ :=
      if σ0 = 0 then (if σ1 = 0 then n00 else n01)
      else (if σ1 = 0 then n10 else n11)
    n00.choose 2 + n01.choose 2 + n10.choose 2 + n11.choose 2 + nσ ≠ 7 :=
  no_valid_fiber_counts_fin ⟨n00, by omega⟩ ⟨n01, by omega⟩ ⟨n10, by omega⟩ ⟨n11, by omega⟩ hsum

/-- **Theorem 3 (Dim-5 Subspace Obstruction):**
    No function `f : V3 → V2` gives a 7-point Sidon set `{(x, f x) : x ∈ V3 \ {0}} ⊂ V3 × V2`
    (equivalently, no 7-point Sidon set in `F_2^5` avoids all 3 nonzero vectors of any 2-subspace). -/
theorem no_sidon7_avoid_2subspace (f : V3 → V2)
    (hsidon : ∀ x₁ x₂ x₃ x₄ : V3,
      x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 → x₄ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      x₁ + x₂ = x₃ + x₄ → f x₁ + f x₂ ≠ f x₃ + f x₄) :
    False := by
  let nz : Finset V3 := Finset.univ.erase 0
  have hnz_card : nz.card = 7 := by decide
  let totalSum : V2 := ∑ x ∈ nz, f x
  let count (u : V2) : ℕ := (nz.filter (fun x => f x = u)).card
  -- Step 1: Total count = 7
  have htot : count (0, 0) + count (0, 1) + count (1, 0) + count (1, 1) = 7 := by
    have hsum_all : ∑ u : V2, count u = nz.card := by
      simp only [count]
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro u _ v _ huv
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        exact huv (hx1.2.symm.trans hx2.2)
    have hexpand : ∑ u : V2, count u = count (0, 0) + count (0, 1) + count (1, 0) + count (1, 1) := by
      have : (Finset.univ : Finset V2) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
      rw [this]
      simp [add_assoc]
    omega
  -- Step 2: Compute totalSum from the parities of counts!
  have htotal_eq : totalSum =
      ((((count (1, 0) + count (1, 1)) % 2 : ℕ) : ZMod 2),
       (((count (0, 1) + count (1, 1)) % 2 : ℕ) : ZMod 2)) := by
    -- In ZMod 2, ∑ x ∈ nz, (f x).1 = (nz.filter (fun x => (f x).1 = 1)).card (cast to ZMod 2)
    have hsum_zmod2 : ∀ (g : V3 → ZMod 2),
        (∑ x ∈ nz, g x) = ((nz.filter (fun x => g x = 1)).card : ZMod 2) := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not nz (fun x => g x = 1)]
      have h0 : ∑ x ∈ nz.filter (fun x => ¬ g x = 1), g x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hne : g x ≠ 1 := (Finset.mem_filter.mp hx).2
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01 (g x) with hgx0 | hgx1
        · exact hgx0
        · exact False.elim (hne hgx1)
      have h1 : ∑ x ∈ nz.filter (fun x => g x = 1), g x = ((nz.filter (fun x => g x = 1)).card : ZMod 2) := by
        calc ∑ x ∈ nz.filter (fun x => g x = 1), g x
            = ∑ _x ∈ nz.filter (fun x => g x = 1), (1 : ZMod 2) :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = ((nz.filter (fun x => g x = 1)).card : ZMod 2) := by simp
      rw [h0, add_zero, h1]
    have h1_part : (nz.filter (fun x => (f x).1 = 1)).card = count (1, 0) + count (1, 1) := by
      have hdisj : Disjoint (nz.filter (fun x => f x = (1, 0))) (nz.filter (fun x => f x = (1, 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        rw [h1] at h2; exact (by decide : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1)) h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hf1⟩
        rcases hf : f x with ⟨a, b⟩
        simp only [hf] at hf1; subst hf1
        fin_cases b
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨hx, rfl⟩
      · rintro (⟨hx, hf⟩ | ⟨hx, hf⟩) <;> exact ⟨hx, by simp [hf]⟩
    have h2_part : (nz.filter (fun x => (f x).2 = 1)).card = count (0, 1) + count (1, 1) := by
      have hdisj : Disjoint (nz.filter (fun x => f x = (0, 1))) (nz.filter (fun x => f x = (1, 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        rw [h1] at h2; exact (by decide : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1)) h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hf2⟩
        rcases hf : f x with ⟨a, b⟩
        simp only [hf] at hf2; subst hf2
        fin_cases a
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨hx, rfl⟩
      · rintro (⟨hx, hf⟩ | ⟨hx, hf⟩) <;> exact ⟨hx, by simp [hf]⟩
    ext
    · change (∑ x ∈ nz, (f x).1) = _
      rw [hsum_zmod2 (fun x => (f x).1), h1_part]
      exact (ZMod.natCast_mod _ 2).symm
    · change (∑ x ∈ nz, (f x).2) = _
      rw [hsum_zmod2 (fun x => (f x).2), h2_part]
      exact (ZMod.natCast_mod _ 2).symm
  -- Step 3: Double-count ordered pairs (x, y) ∈ nz × nz with x ≠ y and f x = f y!
  -- (A) Grouping by u = f x gives 2 * ∑_u C(count u, 2)
  let eqPairs : Finset (V3 × V3) := (nz ×ˢ nz).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)
  have hcount_A : eqPairs.card = 2 * ((count (0, 0)).choose 2 + (count (0, 1)).choose 2
      + (count (1, 0)).choose 2 + (count (1, 1)).choose 2) := by
    have hpart : eqPairs = Finset.univ.biUnion (fun u : V2 =>
        (nz.filter (fun x => f x = u)).offDiag) := by
      ext ⟨x, y⟩
      simp only [eqPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hx, hy⟩, hne, hfeq⟩
        exact ⟨f x, ⟨hx, rfl⟩, ⟨hy, hfeq.symm⟩, hne⟩
      · rintro ⟨u, ⟨hx, hfx⟩, ⟨hy, hfy⟩, hne⟩
        exact ⟨⟨hx, hy⟩, hne, hfx.trans hfy.symm⟩
    rw [hpart, Finset.card_biUnion]
    · have hterm : ∀ u : V2, (nz.filter (fun x => f x = u)).offDiag.card = 2 * (count u).choose 2 := by
        intro u
        rw [Finset.offDiag_card, Nat.choose_two_right]
        change count u * count u - count u = 2 * (count u * (count u - 1) / 2)
        have heven : 2 ∣ count u * (count u - 1) := Nat.even_mul_pred_self (count u) |>.two_dvd
        rw [Nat.mul_div_cancel' heven]
        cases hc : count u with
        | zero => simp
        | succ m =>
          have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
            have h1 : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
            omega
          simpa using this
      simp only [hterm]
      have huniv : (Finset.univ : Finset V2) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    · intro u _ v _ huv
      simp only [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ hx1 hx2
      simp only [Finset.mem_offDiag, Finset.mem_filter] at hx1 hx2
      exact huv (hx1.1.2.symm.trans hx2.1.2)
  -- (B) Grouping by nonzero difference d = x + y ∈ nz:
  -- For each d ∈ nz, the 6 elements of nz \ {d} split into 3 pairs {x, x + d};
  -- by hsidon their 3 values f(x) + f(x + d) ∈ V2 are pairwise distinct!
  -- Their sum in V2 is (∑_{x ∈ nz \ {d}} f x) = Σ + f d, which equals the UNIQUE missing element of V2!
  -- Hence 0 appears among the 3 pair values iff Σ + f d ≠ 0 iff f d ≠ Σ!
  -- So each d ∈ nz contributes 2 ordered pairs iff f d ≠ Σ, and 0 pairs iff f d = Σ!
  have hfiber_d : ∀ d ∈ nz,
      (eqPairs.filter (fun p => p.1 + p.2 = d)).card = if f d = totalSum then 0 else 2 := by
    intro d hd
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    let rem : Finset V3 := nz.erase d
    have hrem_card : rem.card = 6 := by rw [Finset.card_erase_of_mem hd, hnz_card]
    -- Map x ↦ f x + f (x + d) on rem is 2-to-1 on pairs {x, x + d}, and takes 3 distinct values!
    have hmem_add : ∀ {x : V3}, x ∈ rem → x + d ∈ rem := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx'.2).1
      rw [Finset.mem_erase]
      refine ⟨fun h => hx0 (by simpa using congrArg (· + d) h), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      intro h0
      exact hx'.1 (CharTwo.add_eq_zero.mp h0)
    have hval_eq : ∀ x ∈ rem, f x + f (x + d) = f (x + d) + f x := fun _ _ => add_comm _ _
    have hpair_uniq : ∀ x y : V3, x ∈ rem → y ∈ rem →
        f x + f (x + d) = f y + f (y + d) → y = x ∨ y = x + d := by
      intro x y hx hy heq
      by_contra hne
      push_neg at hne
      have hx' := Finset.mem_erase.mp hx
      have hy' := Finset.mem_erase.mp hy
      have hxd' := Finset.mem_erase.mp (hmem_add hx)
      have hyd' := Finset.mem_erase.mp (hmem_add hy)
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx'.2).1
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy'.2).1
      have hxd0 : x + d ≠ 0 := (Finset.mem_erase.mp hxd'.2).1
      have hyd0 : y + d ≠ 0 := (Finset.mem_erase.mp hyd'.2).1
      have hxxd : x ≠ x + d := fun h => hd0 (by
        have := congrArg (x + ·) h
        rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
        exact this.symm)
      have hyyd : y ≠ y + d := fun h => hd0 (by
        have := congrArg (y + ·) h
        rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
        exact this.symm)
      have hxyd : x ≠ y + d := fun h => hne.2 (by
        have := congrArg (· + d) h
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
        exact this.symm)
      have hxdyd : x + d ≠ y + d := fun h => hne.1 (add_right_cancel h).symm
      have hsum_d : x + (x + d) = y + (y + d) := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      exact hsidon x (x + d) y (y + d) hx0 hxd0 hy0 hyd0 hxxd hne.1.symm hxyd hne.2.symm hxdyd hyyd hsum_d heq
    -- Image of g(x) = f x + f(x + d) on rem has cardinality 3!
    let g : V3 → V2 := fun x => f x + f (x + d)
    have hfiber_g : ∀ v ∈ rem.image g, (rem.filter (fun x => g x = v)).card = 2 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hset : rem.filter (fun y => g y = g x) = {x, x + d} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hy, hgy⟩
          exact hpair_uniq x y hx hy hgy.symm
        · rintro (rfl | rfl)
          · exact ⟨hx, rfl⟩
          · refine ⟨hmem_add hx, ?_⟩
            have hxd : (x + d) + d = x := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            dsimp only [g]
            rw [hxd, add_comm]
      rw [hset, Finset.card_pair]
      intro h
      exact hd0 (by
        have := congrArg (x + ·) h
        rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
        exact this.symm)
    have himg_card : (rem.image g).card = 3 := by
      have htot_rem : ∑ v ∈ rem.image g, (rem.filter (fun x => g x = v)).card = rem.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hx, _⟩; exact hx
          · intro hx; exact ⟨g x, ⟨x, hx, rfl⟩, hx, rfl⟩
        · intro u _ v _ huv; simp only [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
          exact huv ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      rw [Finset.sum_congr rfl (fun v hv => hfiber_g v hv), Finset.sum_const, smul_eq_mul, hrem_card] at htot_rem
      omega
    -- Sum of elements of rem.image g equals Σ + f d!
    -- Wait: ∑_{x ∈ rem} f x = Σ + f d. On the other hand, summing g(x) over ONE element per pair gives ∑_{v ∈ rem.image g} v,
    -- which equals ∑_{x ∈ rem} f x = Σ + f d!!
    -- Since the sum of all 4 elements of V2 is 0, the UNIQUE element missing from rem.image g is ∑_{v ∈ rem.image g} v = Σ + f d!
    have hsum_img : ∑ v ∈ rem.image g, v = totalSum + f d := by
      -- Prove via: for each v ∈ rem.image g, picking x with g x = v gives f x + f (x + d) = v,
      -- i.e. ∑_{y ∈ fiber v} f y = v!
      have hfib_sum : ∀ v ∈ rem.image g, ∑ y ∈ rem.filter (fun y => g y = v), f y = v := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        have hset : rem.filter (fun y => g y = g x) = {x, x + d} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy, hgy⟩; exact hpair_uniq x y hx hy hgy.symm
          · rintro (rfl | rfl)
            · exact ⟨hx, rfl⟩
            · refine ⟨hmem_add hx, ?_⟩
              have hxd : (x + d) + d = x := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              dsimp only [g]
              rw [hxd, add_comm]
        rw [hset, Finset.sum_pair]
        intro h
        exact hd0 (by
          have := congrArg (x + ·) h
          rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
          exact this.symm)
      calc ∑ v ∈ rem.image g, v
          = ∑ v ∈ rem.image g, ∑ y ∈ rem.filter (fun y => g y = v), f y :=
            (Finset.sum_congr rfl (fun v hv => hfib_sum v hv)).symm
        _ = ∑ y ∈ rem, f y := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨g x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
            · intro u _ v _ huv; simp only [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
              exact huv ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
        _ = totalSum + f d := by
            have hadd := Finset.add_sum_erase nz f hd
            -- f d + ∑_{y ∈ rem} f y = Σ => ∑_{y ∈ rem} f y = Σ + f d
            have h' := congrArg (f d + ·) hadd
            have h2fd : f d + f d = 0 := by ext <;> exact CharTwo.add_self_eq_zero _
            rw [← add_assoc, h2fd, zero_add, add_comm] at h'
            exact h'
    -- Sum of all 4 elements of V2 is 0; rem.image g has 3 elements, so the unique missing element is Σ + f d!
    have hmiss : (0 : V2) ∉ rem.image g ↔ f d = totalSum := by
      have hall0 : ∑ v : V2, v = 0 := by decide
      have hcompl_card : (Finset.univ \ rem.image g).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, show (Finset.univ : Finset V2).card = 4 by decide, himg_card]
      rcases Finset.card_eq_one.mp hcompl_card with ⟨m, hm⟩
      have hm_eq : m = totalSum + f d := by
        have hsplit := Finset.sum_sdiff (s₁ := rem.image g) (s₂ := Finset.univ) (f := id) (Finset.subset_univ _)
        simp only [id] at hsplit
        rw [hm, Finset.sum_singleton, hsum_img, hall0] at hsplit
        have := congrArg (· + (totalSum + f d)) hsplit
        have h2s : (totalSum + f d) + (totalSum + f d) = 0 := by ext <;> exact CharTwo.add_self_eq_zero _
        rw [add_assoc, h2s, add_zero, zero_add] at this
        exact this
      have h0_iff : (0 : V2) ∉ rem.image g ↔ (0 : V2) = m := by
        have := Finset.ext_iff.mp hm 0
        simpa using this
      rw [h0_iff, hm_eq]
      constructor
      · intro h0
        have := congrArg (· + f d) h0
        have h2fd : f d + f d = 0 := by ext <;> exact CharTwo.add_self_eq_zero _
        rw [add_assoc, h2fd, add_zero, zero_add] at this
        exact this
      · intro hEq
        rw [hEq]
        ext <;> exact (CharTwo.add_self_eq_zero _).symm
    -- Now relate eqPairs.filter (p.1 + p.2 = d) directly to rem.filter (g x = 0)!
    have hbij : (eqPairs.filter (fun p => p.1 + p.2 = d)).card = (rem.filter (fun x => g x = 0)).card := by
      apply Finset.card_bij (fun p _ => p.1)
      · rintro ⟨x, y⟩ hp
        simp only [eqPairs, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨⟨hx, hy⟩, hne, hfeq⟩, hxy⟩
        have hy_eq : y = x + d := by
          have := congrArg (x + ·) hxy
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
          exact this
        have hxd : x ≠ d := by
          intro heq; subst heq
          rw [CharTwo.add_self_eq_zero] at hy_eq
          exact (Finset.mem_erase.mp hy).1 hy_eq
        simp only [rem, Finset.mem_filter, Finset.mem_erase, g]
        refine ⟨⟨hxd, hx⟩, ?_⟩
        rw [← hy_eq, hfeq]
        ext <;> exact CharTwo.add_self_eq_zero _
      · rintro ⟨x₁, y₁⟩ hp1 ⟨x₂, y₂⟩ hp2 hEq
        simp only at hEq; subst hEq
        simp only [Finset.mem_filter] at hp1 hp2
        have hy1 : y₁ = x₁ + d := by
          have := congrArg (x₁ + ·) hp1.2
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this; exact this
        have hy2 : y₂ = x₁ + d := by
          have := congrArg (x₁ + ·) hp2.2
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this; exact this
        exact Prod.ext rfl (hy1.trans hy2.symm)
      · intro x hx
        simp only [rem, Finset.mem_filter, Finset.mem_erase, g] at hx
        refine ⟨(x, x + d), ?_, rfl⟩
        simp only [eqPairs, Finset.mem_filter, Finset.mem_product]
        have hxd_mem : x + d ∈ nz := (Finset.mem_erase.mp (hmem_add (Finset.mem_erase.mpr hx.1))).2
        have hne : x ≠ x + d := fun h => hd0 (by
          have := congrArg (x + ·) h
          rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
          exact this.symm)
        have hfeq : f x = f (x + d) := by
          have := congrArg (· + f (x + d)) hx.2
          have h2 : f (x + d) + f (x + d) = 0 := by ext <;> exact CharTwo.add_self_eq_zero _
          rw [add_assoc, h2, add_zero, zero_add] at this
          exact this
        refine ⟨⟨⟨hx.1.2, hxd_mem⟩, hne, hfeq⟩, ?_⟩
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hbij]
    by_cases hfd : f d = totalSum
    · simp only [hfd, ↓reduceIte]
      have h0not : (0 : V2) ∉ rem.image g := hmiss.mpr hfd
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hgx
      exact h0not (Finset.mem_image.mpr ⟨x, hx, hgx⟩)
    · simp only [hfd, ↓reduceIte]
      have h0in : (0 : V2) ∈ rem.image g := by
        by_contra hn; exact hfd (hmiss.mp hn)
      exact hfiber_g 0 h0in
  -- Sum hfiber_d over all d ∈ nz!
  have hcount_B : eqPairs.card = 2 * (7 - count totalSum) := by
    have hpart : eqPairs.card = ∑ d ∈ nz, (eqPairs.filter (fun p => p.1 + p.2 = d)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨x, y⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hxy
          have hne : x ≠ y := (Finset.mem_filter.mp hxy).2.1
          have hnz_d : x + y ∈ nz := Finset.mem_erase.mpr ⟨fun h0 => hne (CharTwo.add_eq_zero.mp h0), Finset.mem_univ _⟩
          exact ⟨x + y, hnz_d, hxy, rfl⟩
        · rintro ⟨_, _, hxy, _⟩; exact hxy
      · intro u _ v _ huv; simp only [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
        exact huv ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hpart, Finset.sum_congr rfl (fun d hd => hfiber_d d hd)]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hcompl : (nz.filter (fun d => ¬ f d = totalSum)).card + (nz.filter (fun d => f d = totalSum)).card = nz.card := by
      have hdisj : Disjoint (nz.filter (fun d => ¬ f d = totalSum)) (nz.filter (fun d => f d = totalSum)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    change (nz.filter (fun d => ¬ f d = totalSum)).card = 7 - (nz.filter (fun d => f d = totalSum)).card
    omega
  -- Combine hcount_A and hcount_B with no_valid_fiber_counts!
  have hle_total : count totalSum ≤ 7 := by
    rw [← hnz_card]; exact Finset.card_filter_le _ _
  have heq_7 : (count (0, 0)).choose 2 + (count (0, 1)).choose 2
      + (count (1, 0)).choose 2 + (count (1, 1)).choose 2 + count totalSum = 7 := by
    omega
  have hno := no_valid_fiber_counts (count (0, 0)) (count (0, 1)) (count (1, 0)) (count (1, 1)) htot
  -- Match count totalSum with the conditional expression in no_valid_fiber_counts via htotal_eq!
  have hmatch : count totalSum =
      if (count (1, 0) + count (1, 1)) % 2 = 0 then
        (if (count (0, 1) + count (1, 1)) % 2 = 0 then count (0, 0) else count (0, 1))
      else
        (if (count (0, 1) + count (1, 1)) % 2 = 0 then count (1, 0) else count (1, 1)) := by
    rw [htotal_eq]
    have hmod1 : (count (1, 0) + count (1, 1)) % 2 = 0 ∨ (count (1, 0) + count (1, 1)) % 2 = 1 := by omega
    have hmod2 : (count (0, 1) + count (1, 1)) % 2 = 0 ∨ (count (0, 1) + count (1, 1)) % 2 = 1 := by omega
    rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2 <;> simp [hm1, hm2]
  rw [hmatch] at heq_7
  exact hno heq_7

end ApnSidon
