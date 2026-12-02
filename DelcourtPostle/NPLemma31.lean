/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.NPCount

/-!
# Lemma 3.1 of Norin–Postle (dense graphs have large clique minors)

`lemma31`: let `W` be a set of `n ≥ 9t` vertices of `K` with at most `q n (n - 1)` ordered
non-adjacent pairs of distinct vertices, and `l = ⌊n / (9t)⌋`. If `6t (70q)^{l²} ≤ 1`, then `K` has
a `K_t` minor.

The random choices of the paper are replaced by counting `l`-subsets: a vertex set `Z` of at least
`n/2` vertices with at most `2qn` non-neighbours each; then `t` disjoint `l`-subsets `X_1, …, X_t`
of `Z` are chosen greedily, each *good* (at most `β = 3n(36q/7)^l` vertices of `Z \ X_i` have no
neighbour in `X_i`) and joined by an edge to every earlier one (`X_i ⊄ N̄(X_j)`); a counting
argument shows that more than half of the `l`-subsets of the remaining part of `Z` qualify at every
step. (The paper draws the `X_i` and further sets `Y_j` at random; the greedy choice makes the
`Y_j` unnecessary.) Finally each `X_i` is connected through distinct common neighbours of its
vertices and a root (`exists_injOn_choice`), which gives the branch sets.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

variable {V : Type*} [Fintype V]

/-- The vertices of `Z` outside `X` without a neighbour in `X`. -/
noncomputable def nbar (K : SimpleGraph V) (Z X : Finset V) : Finset V :=
  Z.filter (fun v => v ∉ X ∧ ∀ x ∈ X, ¬ K.Adj v x)

/-- At least half of the vertices of `W` have at most `2qn` non-neighbours in `W`. -/
theorem card_low_nonNbr (K : SimpleGraph V) (W : Finset V) (q : ℝ) (hq : 0 ≤ q)
    (h : (nonPairs K W : ℝ) ≤ q * W.card * (W.card - 1)) :
    (W.card : ℝ) ≤ 2 * (W.filter (fun v => ((nonNbr K W v).card : ℝ) ≤ 2 * q * W.card)).card := by
  set n := W.card with hn
  set Z := W.filter (fun v => ((nonNbr K W v).card : ℝ) ≤ 2 * q * n) with hZ
  set O := W.filter (fun v => ¬ ((nonNbr K W v).card : ℝ) ≤ 2 * q * n) with hO
  have hsplit : Z.card + O.card = n := card_filter_add_card_filter_not _
  have hsplitR : (Z.card : ℝ) + O.card = n := by exact_mod_cast hsplit
  rcases O.eq_empty_or_nonempty with hOe | hOne
  · rw [hOe, card_empty, Nat.cast_zero] at hsplitR
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · have h1 : (O.card : ℝ) * (2 * q * n) < ∑ v ∈ O, ((nonNbr K W v).card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty hOne fun v hv => lt_of_not_ge (mem_filter.1 hv).2
    have h2 : ∑ v ∈ O, ((nonNbr K W v).card : ℝ) ≤ nonPairs K W := by
      rw [nonPairs]; push_cast
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    have hP : 0 ≤ q * n := by positivity
    have hlt : 2 * (O.card : ℝ) < n - 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hP
      linarith
    linarith

theorem sum_card_nbar_le (K : SimpleGraph V) (W Z P : Finset V) (hPW : P ⊆ W) (l : ℕ) (M : ℝ)
    (hM : ∀ v ∈ Z, ((nonNbr K W v).card : ℝ) ≤ M) (hp : 0 < P.card) :
    ∑ X ∈ P.powersetCard l, ((nbar K Z X).card : ℝ) ≤
      Z.card * (P.card.choose l * (M / P.card) ^ l) := by
  have h1 : ∀ X, ((nbar K Z X).card : ℝ) =
      ∑ v ∈ Z, if (v ∉ X ∧ ∀ x ∈ X, ¬ K.Adj v x) then (1 : ℝ) else 0 := by
    intro X; rw [nbar, sum_boole]
  rw [sum_congr rfl fun X _ => h1 X, sum_comm]
  calc _ ≤ ∑ v ∈ Z, (P.card.choose l * (M / P.card) ^ l : ℝ) := sum_le_sum ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  intro v hv
  rw [sum_boole]
  have hsub : (P.powersetCard l).filter (fun X => v ∉ X ∧ ∀ x ∈ X, ¬ K.Adj v x) ⊆
      (P.filter (fun u => u ≠ v ∧ ¬ K.Adj v u)).powersetCard l := by
    intro X hX
    rw [mem_filter, mem_powersetCard] at hX
    rw [mem_powersetCard]
    exact ⟨fun u hu => mem_filter.2 ⟨hX.1.1 hu, fun e => hX.2.1 (e ▸ hu), hX.2.2 u hu⟩, hX.1.2⟩
  have hc : (((P.powersetCard l).filter (fun X => v ∉ X ∧ ∀ x ∈ X, ¬ K.Adj v x)).card : ℝ) ≤
      ((P.filter (fun u => u ≠ v ∧ ¬ K.Adj v u)).card.choose l : ℝ) := by
    rw [← card_powersetCard]; exact_mod_cast card_le_card hsub
  have hMv : ((P.filter (fun u => u ≠ v ∧ ¬ K.Adj v u)).card : ℝ) ≤ M := by
    refine le_trans ?_ (hM v hv)
    exact_mod_cast card_le_card (fun u hu => by
      rw [mem_filter] at hu; exact mem_nonNbr.2 ⟨hPW hu.1, hu.2.1, hu.2.2⟩)
  exact hc.trans (choose_le_real (card_le_card (filter_subset _ _)) hp hMv)

/-- Markov's inequality for the bad sets. -/
theorem card_bad_le (K : SimpleGraph V) (W Z P : Finset V) (hPW : P ⊆ W) (l : ℕ) (M β : ℝ)
    (hM0 : 0 ≤ M) (hM : ∀ v ∈ Z, ((nonNbr K W v).card : ℝ) ≤ M) (hp : 0 < P.card)
    (hβ : 3 * Z.card * (M / P.card) ^ l ≤ β) :
    (((P.powersetCard l).filter (fun X => β < ((nbar K Z X).card : ℝ))).card : ℝ) ≤
      P.card.choose l / 3 := by
  set bad := (P.powersetCard l).filter (fun X => β < ((nbar K Z X).card : ℝ)) with hbad
  have hS := sum_card_nbar_le K W Z P hPW l M hM hp
  set c := (P.card.choose l : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  by_contra hcon
  push_neg at hcon
  have hne : bad.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < bad.card := lt_of_le_of_lt (by positivity) hcon
    exact_mod_cast this
  have h1 : (bad.card : ℝ) * β < ∑ X ∈ bad, ((nbar K Z X).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hne fun X hX => (mem_filter.1 hX).2
  have h2 : ∑ X ∈ bad, ((nbar K Z X).card : ℝ) ≤
      ∑ X ∈ P.powersetCard l, ((nbar K Z X).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have h3 := mul_le_mul_of_nonneg_left hβ hc0
  have h4 : c / 3 * β ≤ bad.card * β := mul_le_mul_of_nonneg_right hcon.le hβ0
  linarith

/-- The greedy choice of the sets `X_j` in Lemma 3.1. -/
theorem lemma31_greedy (K : SimpleGraph V) (W Z : Finset V) (t l : ℕ) (q β : ℝ) (hq : 0 ≤ q)
    (ht : 1 ≤ t) (hZW : Z ⊆ W) (hn9 : (9 : ℝ) ≤ W.card) (hZ : (W.card : ℝ) ≤ 2 * Z.card)
    (hZdeg : ∀ v ∈ Z, ((nonNbr K W v).card : ℝ) ≤ 2 * q * W.card)
    (htlR : 9 * ((t : ℝ) * l) ≤ W.card) (hlR : (1 : ℝ) ≤ l)
    (hβ : β = 3 * W.card * (36 * q / 7) ^ l)
    (hpow : ∀ p : ℝ, 7 * W.card / 18 ≤ p → (t : ℝ) * (β / p) ^ l ≤ 1 / 6) :
    ∀ i ≤ t, ∃ f : ℕ → Finset V,
      (∀ j < i, f j ⊆ Z ∧ (f j).card = l ∧ ((nbar K Z (f j)).card : ℝ) ≤ β) ∧
      (∀ j < i, ∀ k < i, j ≠ k → Disjoint (f j) (f k) ∧ ∃ u ∈ f j, ∃ v ∈ f k, K.Adj u v) := by
  set n := W.card with hn_def
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hZn : (Z.card : ℝ) ≤ n := by exact_mod_cast card_le_card hZW
  intro i
  induction i with
  | zero => intro _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨f, hf1, hf2⟩ := ih (by omega)
    set U := (range i).biUnion f with hU
    have hUc : U.card ≤ i * l := by
      calc U.card ≤ ∑ j ∈ range i, (f j).card := card_biUnion_le
        _ = ∑ j ∈ range i, l := sum_congr rfl fun j hj => (hf1 j (mem_range.1 hj)).2.1
        _ = i * l := by simp
    have hfU : ∀ j < i, f j ⊆ U := fun j hj => subset_biUnion_of_mem f (mem_range.2 hj)
    set P := Z \ U with hP
    have hPW : P ⊆ W := sdiff_subset.trans hZW
    have h2 : Z.card ≤ P.card + U.card := by rw [hP]; exact card_le_card_sdiff_add_card
    have hPc : (Z.card : ℝ) ≤ P.card + (i * l : ℕ) := by
      have : Z.card ≤ P.card + i * l := by omega
      exact_mod_cast this
    have hPR : 7 * (n : ℝ) / 18 ≤ P.card := by
      have hil : ((i * l : ℕ) : ℝ) ≤ t * l := by
        push_cast; gcongr; exact_mod_cast (by omega : i ≤ t)
      linarith
    have hp0 : 0 < P.card := by
      have : (0 : ℝ) < P.card := by linarith
      exact_mod_cast this
    have hlp : l ≤ P.card := by
      have : (l : ℝ) ≤ P.card := by
        have : (l : ℝ) ≤ t * l := le_mul_of_one_le_left (by positivity) htR
        linarith
      exact_mod_cast this
    have hratio : 2 * q * n / P.card ≤ 36 * q / 7 := by
      rw [div_le_iff₀ (by exact_mod_cast hp0)]
      have := mul_le_mul_of_nonneg_left hPR hq
      linarith
    have hβ' : 3 * (Z.card : ℝ) * (2 * q * n / P.card) ^ l ≤ β := by
      rw [hβ]
      have hx : 0 ≤ 2 * q * n / P.card := by positivity
      have h3 : (2 * q * n / P.card) ^ l ≤ (36 * q / 7) ^ l := pow_le_pow_left₀ hx hratio l
      have h4 : 0 ≤ (2 * q * n / P.card) ^ l := by positivity
      have h5 : 0 ≤ (36 * q / 7) ^ l := by positivity
      calc 3 * (Z.card : ℝ) * (2 * q * n / P.card) ^ l ≤ 3 * n * (2 * q * n / P.card) ^ l :=
            mul_le_mul_of_nonneg_right (by linarith) h4
        _ ≤ 3 * n * (36 * q / 7) ^ l := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hbad := card_bad_le K W Z P hPW l (2 * q * n) β (by positivity) hZdeg hp0 hβ'
    have hin : ∀ j < i, (((P.powersetCard l).filter (fun X => X ⊆ nbar K Z (f j))).card : ℝ) ≤
        P.card.choose l * (β / P.card) ^ l := by
      intro j hj
      have hsub : (P.powersetCard l).filter (fun X => X ⊆ nbar K Z (f j)) ⊆
          (P ∩ nbar K Z (f j)).powersetCard l := by
        intro X hX
        rw [mem_filter, mem_powersetCard] at hX
        exact mem_powersetCard.2 ⟨fun u hu => mem_inter.2 ⟨hX.1.1 hu, hX.2 hu⟩, hX.1.2⟩
      calc (((P.powersetCard l).filter (fun X => X ⊆ nbar K Z (f j))).card : ℝ)
          ≤ ((P ∩ nbar K Z (f j)).card.choose l : ℝ) := by
            rw [← card_powersetCard]; exact_mod_cast card_le_card hsub
        _ ≤ _ := choose_le_real (card_le_card inter_subset_left) hp0
              ((Nat.cast_le.2 (card_le_card inter_subset_right)).trans (hf1 j hj).2.2)
    set S := P.powersetCard l with hS
    set bad := S.filter (fun X => β < ((nbar K Z X).card : ℝ)) with hbad_def
    set B2 := (range i).biUnion (fun j => S.filter (fun X => X ⊆ nbar K Z (f j))) with hB2
    set cand := S.filter (fun X => ((nbar K Z X).card : ℝ) ≤ β ∧
      ∀ j < i, ¬ X ⊆ nbar K Z (f j)) with hcand_def
    have hcover : S ⊆ bad ∪ B2 ∪ cand := by
      intro X hX
      by_cases h1 : β < ((nbar K Z X).card : ℝ)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hX, h1⟩))
      by_cases h2 : ∃ j < i, X ⊆ nbar K Z (f j)
      · obtain ⟨j, hj, hXj⟩ := h2
        exact mem_union_left _ (mem_union_right _
          (mem_biUnion.2 ⟨j, mem_range.2 hj, mem_filter.2 ⟨hX, hXj⟩⟩))
      · push_neg at h1 h2
        exact mem_union_right _ (mem_filter.2 ⟨hX, h1, h2⟩)
    have hsum : (S.card : ℝ) ≤ bad.card +
        (∑ j ∈ range i, (((S.filter (fun X => X ⊆ nbar K Z (f j))).card : ℕ) : ℝ)) +
        cand.card := by
      have e0 := card_le_card hcover
      have e1 := card_union_le (bad ∪ B2) cand
      have e2 := card_union_le bad B2
      have e3 : B2.card ≤ ∑ j ∈ range i, (S.filter (fun X => X ⊆ nbar K Z (f j))).card :=
        card_biUnion_le
      have : S.card ≤ bad.card +
          (∑ j ∈ range i, (S.filter (fun X => X ⊆ nbar K Z (f j))).card) + cand.card := by
        omega
      exact_mod_cast this
    have h3 : (∑ j ∈ range i, (((S.filter (fun X => X ⊆ nbar K Z (f j))).card : ℕ) : ℝ)) ≤
        i * (P.card.choose l * (β / P.card) ^ l) := by
      calc _ ≤ ∑ j ∈ range i, (P.card.choose l * (β / P.card) ^ l : ℝ) :=
            sum_le_sum fun j hj => hin j (mem_range.1 hj)
        _ = _ := by simp
    have hSc : (S.card : ℝ) = P.card.choose l := by rw [hS, card_powersetCard]
    have hc1 : (1 : ℝ) ≤ P.card.choose l := by exact_mod_cast Nat.choose_pos hlp
    have hti : (i : ℝ) * (β / P.card) ^ l ≤ 1 / 6 := by
      have hx : 0 ≤ (β / P.card) ^ l := by rw [hβ]; positivity
      have hit : (i : ℝ) ≤ t := by exact_mod_cast (by omega : i ≤ t)
      exact le_trans (mul_le_mul_of_nonneg_right hit hx) (hpow _ hPR)
    have h4 : (i : ℝ) * (P.card.choose l * (β / P.card) ^ l) ≤ P.card.choose l / 6 := by
      have hc0 : (0 : ℝ) ≤ P.card.choose l := by positivity
      calc _ = P.card.choose l * (i * (β / P.card) ^ l) := by ring
        _ ≤ P.card.choose l * (1 / 6) := mul_le_mul_of_nonneg_left hti hc0
        _ = _ := by ring
    have hcand : (0 : ℝ) < cand.card := by linarith
    obtain ⟨X, hX⟩ := card_pos.1 (by exact_mod_cast hcand)
    rw [hcand_def, mem_filter, hS, mem_powersetCard] at hX
    obtain ⟨⟨hXP, hXl⟩, hXg, hXn⟩ := hX
    have hXZ : X ⊆ Z := hXP.trans sdiff_subset
    have hXU : Disjoint X U := disjoint_of_subset_left hXP sdiff_disjoint
    have hadj : ∀ j < i, ∃ u ∈ X, ∃ v ∈ f j, K.Adj u v := by
      intro j hj
      obtain ⟨u, huX, hun⟩ := not_subset.1 (hXn j hj)
      have huZ := hXZ huX
      have hu' : ¬ (u ∉ f j ∧ ∀ x ∈ f j, ¬ K.Adj u x) := fun h => hun (mem_filter.2 ⟨huZ, h⟩)
      have hunf : u ∉ f j := fun h => Finset.disjoint_left.1 hXU huX (hfU j hj h)
      push_neg at hu'
      obtain ⟨v, hv, huv⟩ := hu' hunf
      exact ⟨u, huX, v, hv, huv⟩
    refine ⟨fun j => if j = i then X else f j, ?_, ?_⟩
    · intro j hj
      dsimp only
      by_cases hji : j = i
      · rw [if_pos hji]; exact ⟨hXZ, hXl, hXg⟩
      · rw [if_neg hji]; exact hf1 j (by omega)
    · intro j hj k hk hjk
      dsimp only
      by_cases hji : j = i <;> by_cases hki : k = i
      · exact absurd (hji.trans hki.symm) hjk
      · rw [if_pos hji, if_neg hki]
        have hk' : k < i := by omega
        exact ⟨disjoint_of_subset_right (hfU k hk') hXU, hadj k hk'⟩
      · rw [if_neg hji, if_pos hki]
        have hj' : j < i := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := hadj j hj'
        exact ⟨(disjoint_of_subset_right (hfU j hj') hXU).symm, v, hv, u, hu, huv.symm⟩
      · rw [if_neg hji, if_neg hki]
        exact hf2 j (by omega) k (by omega) hjk

/-- Many common neighbours: the connectors of Lemma 3.1. -/
theorem lemma31_connectors (K : SimpleGraph V) (W U : Finset V) (q : ℝ) (m : ℕ) (x r : V)
    (hn9 : (9 : ℝ) ≤ W.card) (hq70 : 70 * q < 1) (hUm : U.card ≤ m) (hm : 9 * (m : ℝ) ≤ W.card)
    (hx : ((nonNbr K W x).card : ℝ) ≤ 2 * q * W.card)
    (hr : ((nonNbr K W r).card : ℝ) ≤ 2 * q * W.card) :
    m ≤ ((W \ U).filter (fun c => K.Adj c x ∧ K.Adj c r)).card := by
  set S' := (W \ U).filter (fun c => K.Adj c x ∧ K.Adj c r) with hS'
  have hcov : W ⊆ S' ∪ U ∪ insert x (nonNbr K W x) ∪ insert r (nonNbr K W r) := by
    intro c hc
    by_cases hcU : c ∈ U
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hcU))
    by_cases hc1 : c = x ∨ c ∈ nonNbr K W x
    · apply mem_union_left; apply mem_union_right
      rcases hc1 with h | h
      · rw [h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    by_cases hc2 : c = r ∨ c ∈ nonNbr K W r
    · apply mem_union_right
      rcases hc2 with h | h
      · rw [h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    push_neg at hc1 hc2
    have a1 : K.Adj x c := by
      by_contra h; exact hc1.2 (mem_nonNbr.2 ⟨hc, hc1.1, h⟩)
    have a2 : K.Adj r c := by
      by_contra h; exact hc2.2 (mem_nonNbr.2 ⟨hc, hc2.1, h⟩)
    apply mem_union_left; apply mem_union_left; apply mem_union_left
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨hc, hcU⟩, a1.symm, a2.symm⟩
  have e0 := card_le_card hcov
  have e1 := card_union_le (S' ∪ U ∪ insert x (nonNbr K W x)) (insert r (nonNbr K W r))
  have e2 := card_union_le (S' ∪ U) (insert x (nonNbr K W x))
  have e3 := card_union_le S' U
  have e4 := card_insert_le x (nonNbr K W x)
  have e5 := card_insert_le r (nonNbr K W r)
  have hnat : W.card ≤ S'.card + m + ((nonNbr K W x).card + 1) +
      ((nonNbr K W r).card + 1) := by omega
  have hR : (W.card : ℝ) ≤ S'.card + m + ((nonNbr K W x).card + 1) +
      ((nonNbr K W r).card + 1) := by exact_mod_cast hnat
  have hqn : q * W.card ≤ W.card / 70 := by
    have := mul_le_mul_of_nonneg_right hq70.le (Nat.cast_nonneg W.card : (0 : ℝ) ≤ W.card)
    linarith
  have : (m : ℝ) ≤ S'.card := by linarith
  exact_mod_cast this

/-- The branch sets of Lemma 3.1. -/
theorem lemma31_model (K : SimpleGraph V) (W Z : Finset V) (t l : ℕ) (q : ℝ) (ht : 1 ≤ t)
    (hl1 : 1 ≤ l) (hn9 : (9 : ℝ) ≤ W.card) (htlR : 9 * ((t : ℝ) * l) ≤ W.card)
    (hq70 : 70 * q < 1) (hZdeg : ∀ v ∈ Z, ((nonNbr K W v).card : ℝ) ≤ 2 * q * W.card)
    (f : ℕ → Finset V) (hf1 : ∀ j < t, f j ⊆ Z ∧ (f j).card = l)
    (hf2 : ∀ j < t, ∀ k < t, j ≠ k → Disjoint (f j) (f k) ∧ ∃ u ∈ f j, ∃ v ∈ f k, K.Adj u v) :
    IsMinor (⊤ : SimpleGraph (Fin t)) K := by
  have hfne : ∀ j < t, (f j).Nonempty := fun j hj => by
    rw [← card_pos, (hf1 j hj).2]; omega
  have hVne : Nonempty V := by obtain ⟨v, _⟩ := hfne 0 (by omega); exact ⟨v⟩
  have hrex : ∀ j, ∃ x : V, j < t → x ∈ f j := by
    intro j
    by_cases h : j < t
    · obtain ⟨x, hx⟩ := hfne j h; exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary V, fun h' => absurd h' h⟩
  choose r hr using hrex
  set U := (range t).biUnion f with hU
  have hfU : ∀ j < t, f j ⊆ U := fun j hj => subset_biUnion_of_mem f (mem_range.2 hj)
  have hUc : U.card ≤ t * l := by
    calc U.card ≤ ∑ j ∈ range t, (f j).card := card_biUnion_le
      _ = ∑ j ∈ range t, l := sum_congr rfl fun j hj => (hf1 j (mem_range.1 hj)).2
      _ = t * l := by simp
  set I := (range t).sigma f with hI
  have hIc : I.card = t * l := by
    rw [hI, card_sigma]
    calc ∑ j ∈ range t, (f j).card = ∑ j ∈ range t, l :=
          sum_congr rfl fun j hj => (hf1 j (mem_range.1 hj)).2
      _ = t * l := by simp
  let S' : (Σ _ : ℕ, V) → Finset V := fun p =>
    (W \ U).filter (fun c => K.Adj c p.2 ∧ K.Adj c (r p.1))
  have hSbig : ∀ p ∈ I, I.card ≤ (S' p).card := by
    intro p hp
    obtain ⟨hj, hx⟩ := mem_sigma.1 hp
    have hj' := mem_range.1 hj
    rw [hIc]
    exact lemma31_connectors K W U q (t * l) p.2 (r p.1) hn9 hq70 hUc
      (by push_cast; exact htlR) (hZdeg _ ((hf1 _ hj').1 hx)) (hZdeg _ ((hf1 _ hj').1 (hr _ hj')))
  obtain ⟨g, hgS, hginj⟩ := exists_injOn_choice I S' hSbig
  have hgprop : ∀ j < t, ∀ x ∈ f j,
      g ⟨j, x⟩ ∉ U ∧ K.Adj (g ⟨j, x⟩) x ∧ K.Adj (g ⟨j, x⟩) (r j) := by
    intro j hj x hx
    have := hgS ⟨j, x⟩ (mem_sigma.2 ⟨mem_range.2 hj, hx⟩)
    simp only [S', mem_filter, mem_sdiff] at this
    exact ⟨this.1.2, this.2.1, this.2.2⟩
  let B : ℕ → Finset V := fun j => f j ∪ (f j).image (fun x => g ⟨j, x⟩)
  refine ⟨⟨fun i => B i.1, fun i => ?_, fun i => ?_, fun i i' hii' => ?_, fun i i' hii' => ?_⟩⟩
  · obtain ⟨x, hx⟩ := hfne i.1 i.2
    exact ⟨x, mem_union_left _ hx⟩
  · have hj := i.2
    have hrB : r i.1 ∈ B i.1 := mem_union_left _ (hr _ hj)
    apply induce_connected_of_root K (B i.1) (r i.1) hrB
    intro v hv
    rcases mem_union.1 hv with hvf | hvg
    · obtain ⟨-, hgx, hgr⟩ := hgprop _ hj v hvf
      have hgB : g ⟨i.1, v⟩ ∈ B i.1 := mem_union_right _ (mem_image_of_mem _ hvf)
      exact (ReflTransGen.single ⟨hrB, hgB, hgr.symm⟩).tail ⟨hgB, hv, hgx⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hvg
      obtain ⟨-, -, hgr⟩ := hgprop _ hj x hx
      exact ReflTransGen.single ⟨hrB, hv, hgr.symm⟩
  · have hne : i.1 ≠ i'.1 := fun e => hii' (Fin.ext e)
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases mem_union.1 hv with h1 | h1 <;> rcases mem_union.1 hv' with h2 | h2
    · exact Finset.disjoint_left.1 (hf2 _ i.2 _ i'.2 hne).1 h1 h2
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
      exact (hgprop _ i'.2 y hy).1 (hfU _ i.2 h1)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      exact (hgprop _ i.2 x hx).1 (hfU _ i'.2 h2)
    · obtain ⟨x, hx, hxe⟩ := mem_image.1 h1
      obtain ⟨y, hy, hye⟩ := mem_image.1 h2
      have := hginj (mem_sigma.2 ⟨mem_range.2 i.2, hx⟩) (mem_sigma.2 ⟨mem_range.2 i'.2, hy⟩)
        (hxe.trans hye.symm)
      exact hne (congrArg Sigma.fst this)
  · have hne : i.1 ≠ i'.1 := fun e => hii'.ne (Fin.ext e)
    obtain ⟨-, u, hu, v, hv, huv⟩ := hf2 _ i.2 _ i'.2 hne
    exact ⟨u, mem_union_left _ hu, v, mem_union_left _ hv, huv⟩

/-- **Norin–Postle, Lemma 3.1.** -/
theorem lemma31 (K : SimpleGraph V) (W : Finset V) (t : ℕ) (ht : 1 ≤ t) (hn : 9 * t ≤ W.card)
    (q : ℝ) (hq : 0 ≤ q) (hnon : (nonPairs K W : ℝ) ≤ q * W.card * (W.card - 1))
    (h1 : 6 * t * (70 * q) ^ ((W.card / (9 * t)) ^ 2) ≤ 1) :
    IsMinor (⊤ : SimpleGraph (Fin t)) K := by
  set n := W.card with hn_def
  set l := n / (9 * t) with hl_def
  have hl1 : 1 ≤ l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have htl : 9 * (t * l) ≤ n := by
    have := Nat.div_mul_le_self n (9 * t)
    rw [← hl_def] at this
    calc 9 * (t * l) = l * (9 * t) := by ring
      _ ≤ n := this
  have hnR : (9 : ℝ) ≤ n := by exact_mod_cast (by omega : 9 ≤ n)
  have htlR : 9 * ((t : ℝ) * l) ≤ n := by exact_mod_cast htl
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hq70 : 70 * q < 1 := by
    by_contra hc
    push_neg at hc
    have h2 : 1 ≤ (70 * q) ^ (l ^ 2) := one_le_pow₀ hc
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 * t)
    linarith
  set Z := W.filter (fun v => ((nonNbr K W v).card : ℝ) ≤ 2 * q * n) with hZ_def
  have hZ : (n : ℝ) ≤ 2 * Z.card := card_low_nonNbr K W q hq hnon
  have hZW : Z ⊆ W := filter_subset _ _
  have hZdeg : ∀ v ∈ Z, ((nonNbr K W v).card : ℝ) ≤ 2 * q * n := fun v hv => (mem_filter.1 hv).2
  set β : ℝ := 3 * n * (36 * q / 7) ^ l with hβ_def
  have hpow : ∀ p : ℝ, 7 * n / 18 ≤ p → (t : ℝ) * (β / p) ^ l ≤ 1 / 6 := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hb1 : β / p ≤ 54 / 7 * (36 * q / 7) ^ l := by
      rw [div_le_iff₀ hp0]
      have hx : 0 ≤ (36 * q / 7) ^ l := by positivity
      have h3 : 3 * (n : ℝ) ≤ 54 / 7 * p := by linarith
      calc β = 3 * n * (36 * q / 7) ^ l := rfl
        _ ≤ 54 / 7 * p * (36 * q / 7) ^ l := mul_le_mul_of_nonneg_right h3 hx
        _ = _ := by ring
    have hll : l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l
    have hb2 : (β / p) ^ l ≤ (70 * q) ^ (l ^ 2) := by
      have hx0 : 0 ≤ (36 * q / 7) ^ (l ^ 2) := by positivity
      calc (β / p) ^ l ≤ (54 / 7 * (36 * q / 7) ^ l) ^ l :=
            pow_le_pow_left₀ (by positivity) hb1 l
        _ = (54 / 7) ^ l * (36 * q / 7) ^ (l ^ 2) := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ (54 / 7) ^ (l ^ 2) * (36 * q / 7) ^ (l ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hll) hx0
        _ = (54 / 7 * (36 * q / 7)) ^ (l ^ 2) := by rw [mul_pow]
        _ ≤ (70 * q) ^ (l ^ 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h6 : (t : ℝ) * (70 * q) ^ (l ^ 2) ≤ 1 / 6 := by linarith
    calc (t : ℝ) * (β / p) ^ l ≤ t * (70 * q) ^ (l ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ ≤ 1 / 6 := h6
  obtain ⟨f, hf1, hf2⟩ := lemma31_greedy K W Z t l q β hq ht hZW hnR hZ hZdeg htlR hlR rfl hpow
    t le_rfl
  exact lemma31_model K W Z t l q ht hl1 hnR htlR hq70 hZdeg f
    (fun j hj => ⟨(hf1 j hj).1, (hf1 j hj).2.1⟩) hf2

end DelcourtPostle
