/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.NPCount

/-!
# Random contraction onto a vertex set, by averaging

`exists_contraction`: let `A` and `X` be disjoint vertex sets, `|X| = n ≥ 2`, such that every two
distinct vertices of `X` have at least `s` common neighbours in `A`. Contracting every vertex of
`A` that has a neighbour in `X` onto one of its neighbours in `X` gives a graph in which `X` has at
most `n (n - 1) e^{-2s/n}` ordered non-adjacent pairs, for a suitable choice of the neighbours.

In the proof of Theorem 3.2 of Norin–Postle the neighbours are chosen independently and uniformly
at random; here we average over all choice functions (`Fintype.piFinset`): for a fixed pair
`x ≠ y` of `X`, the proportion of choice functions sending no common neighbour of `x` and `y` to
`x` or `y` is at most `(1 - 2/n)^s ≤ e^{-2s/n}`.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

variable {V : Type*} [Fintype V]

theorem exists_contraction (G : SimpleGraph V) (A X : Finset V) (hAX : Disjoint A X)
    (hn2 : 2 ≤ X.card) (s : ℝ)
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      s ≤ ((A.filter (fun a => G.Adj a x ∧ G.Adj a y)).card : ℝ)) :
    ∃ π : V → V, FibresConnected G π ∧ (∀ v, v ∉ A → π v = v) ∧
      (nonPairs (quot G π) X : ℝ) ≤ X.card * (X.card - 1) * Real.exp (-2 * s / X.card) := by
  set n := X.card with hn
  set T : V → Finset V := fun a => X.filter (G.Adj a) with hT
  set Sch : V → Finset V := fun a => if a ∈ A ∧ (T a).Nonempty then T a else {a} with hSch
  set Ω := Fintype.piFinset Sch with hΩ
  have hSch_ne : ∀ a, (Sch a).Nonempty := by
    intro a; simp only [hSch]; split_ifs with h
    · exact h.2
    · exact singleton_nonempty a
  have hΩne : Ω.Nonempty :=
    ⟨fun a => (hSch_ne a).choose, Fintype.mem_piFinset.2 fun a => (hSch_ne a).choose_spec⟩
  have hmemΩ : ∀ c ∈ Ω, ∀ a, c a ∈ Sch a := fun c hc a => Fintype.mem_piFinset.1 hc a
  have hfix : ∀ c ∈ Ω, ∀ v, ¬ (v ∈ A ∧ (T v).Nonempty) → c v = v := by
    intro c hc v hv
    have := hmemΩ c hc v
    simp only [hSch, if_neg hv, mem_singleton] at this
    exact this
  have hin : ∀ c ∈ Ω, ∀ v, (v ∈ A ∧ (T v).Nonempty) → c v ∈ X ∧ G.Adj v (c v) := by
    intro c hc v hv
    have := hmemΩ c hc v
    have e : Sch v = X.filter (G.Adj v) := by simp only [hSch]; exact if_pos hv
    rw [e] at this
    exact mem_filter.1 this
  have hXfix : ∀ c ∈ Ω, ∀ x ∈ X, c x = x := fun c hc x hx =>
    hfix c hc x fun h => disjoint_left.1 hAX h.1 hx
  have hAfix : ∀ c ∈ Ω, ∀ v, v ∉ A → c v = v := fun c hc v hv => hfix c hc v fun h => hv h.1
  have hstar : ∀ c ∈ Ω, FibresConnected G c := by
    intro c hc
    apply fibresConnected_of_star
    intro v
    by_cases hv : v ∈ A ∧ (T v).Nonempty
    · obtain ⟨h1, h2⟩ := hin c hc v hv
      exact Or.inr ⟨hXfix c hc _ h1, h2⟩
    · exact Or.inl (hfix c hc v hv)
  set E := Real.exp (-2 * s / n) with hE_def
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ((Ω.filter (fun c => ¬ (quot G c).Adj x y)).card : ℝ) ≤ E * Ω.card := by
    intro x hx y hy hxy
    set D := A.filter (fun a => G.Adj a x ∧ G.Adj a y) with hD
    set Sch' : V → Finset V := fun a => if a ∈ D then Sch a \ {x, y} else Sch a with hSch'
    have hsub : Ω.filter (fun c => ¬ (quot G c).Adj x y) ⊆ Fintype.piFinset Sch' := by
      intro c hc
      rw [mem_filter] at hc
      obtain ⟨hcΩ, hna⟩ := hc
      rw [Fintype.mem_piFinset]
      intro a
      simp only [hSch']
      split_ifs with haD
      · rw [mem_sdiff]
        refine ⟨hmemΩ c hcΩ a, ?_⟩
        intro hca
        have haD' := mem_filter.1 haD
        rcases mem_insert.1 hca with h | h
        · exact hna ⟨hxy, a, y, h, hXfix c hcΩ y hy, haD'.2.2⟩
        · rw [mem_singleton] at h
          exact hna ⟨hxy, x, a, hXfix c hcΩ x hx, h, haD'.2.1.symm⟩
      · exact hmemΩ c hcΩ a
    have hw : ∀ a ∈ (univ : Finset V), ((Sch' a).card : ℝ) ≤
        (if a ∈ D then (1 - 2 / (n : ℝ)) else 1) * (Sch a).card := by
      intro a _
      simp only [hSch']
      split_ifs with haD
      · have haD' := mem_filter.1 haD
        have hTa : x ∈ T a := mem_filter.2 ⟨hx, haD'.2.1⟩
        have hSa : Sch a = T a := by simp only [hSch]; rw [if_pos ⟨haD'.1, ⟨x, hTa⟩⟩]
        rw [hSa]
        have hxyT : ({x, y} : Finset V) ⊆ T a := by
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact hTa
          · rw [mem_singleton] at hz; subst hz; exact mem_filter.2 ⟨hy, haD'.2.2⟩
        have h1 := card_sdiff_add_card_eq_card hxyT
        rw [card_pair hxy] at h1
        have hTn : (T a).card ≤ n := card_le_card (filter_subset _ _)
        have h1R : ((T a \ {x, y}).card : ℝ) = (T a).card - 2 := by
          have h2 : (T a \ {x, y}).card + 2 = (T a).card := h1
          have : ((T a \ {x, y}).card : ℝ) + 2 = (T a).card := by exact_mod_cast h2
          linarith
        rw [h1R]
        have hnpos : (0 : ℝ) < n := by linarith
        have hTnR : ((T a).card : ℝ) ≤ n := by exact_mod_cast hTn
        have : 2 / (n : ℝ) * (T a).card ≤ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]; linarith
        linarith
      · simp
    have hprod : ((Fintype.piFinset Sch').card : ℝ) ≤ (1 - 2 / (n : ℝ)) ^ D.card * Ω.card := by
      rw [hΩ, Fintype.card_piFinset, Fintype.card_piFinset]
      push_cast
      calc ∏ a, ((Sch' a).card : ℝ)
          ≤ ∏ a, ((if a ∈ D then (1 - 2 / (n : ℝ)) else 1) * (Sch a).card) :=
            prod_le_prod₀ (fun a _ => by positivity) hw
        _ = (∏ a, (if a ∈ D then (1 - 2 / (n : ℝ)) else 1)) * ∏ a, ((Sch a).card : ℝ) :=
            prod_mul_distrib
        _ = (1 - 2 / (n : ℝ)) ^ D.card * ∏ a, ((Sch a).card : ℝ) := by
            rw [prod_ite_mem, univ_inter, prod_const]
    have hEb : (1 - 2 / (n : ℝ)) ^ D.card ≤ E := by
      have h0 : 0 ≤ 1 - 2 / (n : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hnR
      have h1 : 1 - 2 / (n : ℝ) ≤ Real.exp (-(2 / n)) := by
        have := Real.add_one_le_exp (-(2 / (n : ℝ))); linarith
      calc (1 - 2 / (n : ℝ)) ^ D.card ≤ Real.exp (-(2 / n)) ^ D.card := pow_le_pow_left₀ h0 h1 _
        _ = Real.exp (D.card * (-(2 / n))) := (Real.exp_nat_mul _ _).symm
        _ ≤ E := by
          apply Real.exp_le_exp.2
          have hsD := hs x hx y hy hxy
          rw [show (-2 * s / n) = s * (-(2 / n)) by ring]
          exact mul_le_mul_of_nonpos_right hsD (neg_nonpos.2 (by positivity))
    calc ((Ω.filter (fun c => ¬ (quot G c).Adj x y)).card : ℝ)
        ≤ (Fintype.piFinset Sch').card := by exact_mod_cast card_le_card hsub
      _ ≤ (1 - 2 / (n : ℝ)) ^ D.card * Ω.card := hprod
      _ ≤ E * Ω.card := by gcongr
  have hinner : ∀ x ∈ X, ∀ y ∈ X,
      ∑ c ∈ Ω, (if (y ≠ x ∧ ¬ (quot G c).Adj x y) then (1 : ℝ) else 0) ≤
        if y = x then 0 else E * Ω.card := by
    intro x hx y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [if_neg hyx]
      simp only [hyx, ne_eq, not_false_eq_true, true_and]
      rw [sum_boole]
      exact hpair x hx y hy (Ne.symm hyx)
  have h1 : ∀ c, (nonPairs (quot G c) X : ℝ) = ∑ x ∈ X, ∑ y ∈ X,
      (if (y ≠ x ∧ ¬ (quot G c).Adj x y) then (1 : ℝ) else 0) := by
    intro c
    simp only [nonPairs, nonNbr, card_filter]
    push_cast
    rfl
  have hsum : ∑ c ∈ Ω, (nonPairs (quot G c) X : ℝ) ≤ ∑ c ∈ Ω, ((n : ℝ) * (n - 1) * E) := by
    rw [sum_congr rfl fun c _ => h1 c, sum_comm]
    calc ∑ x ∈ X, ∑ c ∈ Ω, ∑ y ∈ X, (if (y ≠ x ∧ ¬ (quot G c).Adj x y) then (1 : ℝ) else 0)
        = ∑ x ∈ X, ∑ y ∈ X, ∑ c ∈ Ω,
            (if (y ≠ x ∧ ¬ (quot G c).Adj x y) then (1 : ℝ) else 0) :=
          sum_congr rfl fun x _ => sum_comm
      _ ≤ ∑ x ∈ X, ∑ y ∈ X, (if y = x then 0 else E * Ω.card) :=
          sum_le_sum fun x hx => sum_le_sum fun y hy => hinner x hx y hy
      _ = ∑ x ∈ X, ((n : ℝ) - 1) * (E * Ω.card) := by
          refine sum_congr rfl fun x hx => ?_
          have : ∑ y ∈ X.erase x, (if y = x then (0 : ℝ) else E * Ω.card) =
              ∑ y ∈ X.erase x, E * Ω.card :=
            sum_congr rfl fun y hy => if_neg (ne_of_mem_erase hy)
          rw [← sum_erase_add _ _ hx, if_pos rfl, add_zero, this, sum_const, nsmul_eq_mul,
            card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩), Nat.cast_one]
      _ = ∑ c ∈ Ω, ((n : ℝ) * (n - 1) * E) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  obtain ⟨c, hcΩ, hc⟩ := exists_le_of_sum_le hΩne hsum
  exact ⟨c, hstar c hcΩ, hAfix c hcΩ, hc⟩

end DelcourtPostle
