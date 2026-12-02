/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.Contract

/-!
# Counting tools for the Norin–Postle bipartite density theorem

* `choose_le_real`: `C(m, l) ≤ C(p, l) (M / p)^l` for `m ≤ p` and `m ≤ M` (the probability that a
  uniformly random `l`-subset of a `p`-set lies in a given `m`-subset is at most `(m/p)^l`).
* `exists_injOn_choice`: a greedy system of distinct representatives when every set is at least
  as large as the index set.
* `fibresConnected_of_star`: a map `π` all of whose non-fixed points are adjacent to their
  (fixed) image has connected fibres.
* `isMinor_of_clique_finset`: a clique on at least `t` vertices gives a `K_t` minor.
* `nonNbr`, `nonPairs`: non-neighbours inside a vertex set, and the number of ordered
  non-adjacent pairs of distinct vertices.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

theorem sub_mul_le_sub_mul (m p l : ℕ) (h : m ≤ p) : (m - l) * p ≤ (p - l) * m := by
  rw [Nat.sub_mul, Nat.sub_mul, mul_comm p m]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left l h) _

theorem choose_mul_pow_le (m p : ℕ) (h : m ≤ p) :
    ∀ l : ℕ, m.choose l * p ^ l ≤ p.choose l * m ^ l
  | 0 => by simp
  | l + 1 => by
    have ih := choose_mul_pow_le m p h l
    have hm := Nat.choose_succ_right_eq m l
    have hp := Nat.choose_succ_right_eq p l
    have key : m.choose (l + 1) * p ^ (l + 1) * (l + 1) ≤
        p.choose (l + 1) * m ^ (l + 1) * (l + 1) := by
      calc m.choose (l + 1) * p ^ (l + 1) * (l + 1)
          = (m.choose (l + 1) * (l + 1)) * (p ^ l * p) := by ring
        _ = (m.choose l * p ^ l) * ((m - l) * p) := by rw [hm]; ring
        _ ≤ (p.choose l * m ^ l) * ((p - l) * m) :=
          Nat.mul_le_mul ih (sub_mul_le_sub_mul m p l h)
        _ = (p.choose l * (p - l)) * (m ^ l * m) := by ring
        _ = p.choose (l + 1) * m ^ (l + 1) * (l + 1) := by rw [← hp]; ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos l)

theorem choose_le_real {m p l : ℕ} (hmp : m ≤ p) (hp : 0 < p) {M : ℝ} (hmM : (m : ℝ) ≤ M) :
    (m.choose l : ℝ) ≤ p.choose l * (M / p) ^ l := by
  have h := choose_mul_pow_le m p hmp l
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h' : (m.choose l : ℝ) * (p : ℝ) ^ l ≤ p.choose l * (m : ℝ) ^ l := by exact_mod_cast h
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc (m.choose l : ℝ) * (p : ℝ) ^ l ≤ p.choose l * (m : ℝ) ^ l := h'
    _ ≤ p.choose l * M ^ l := by gcongr

/-- Greedy distinct representatives. -/
theorem exists_injOn_choice {ι α : Type*} [Nonempty α] (I : Finset ι) (S : ι → Finset α)
    (h : ∀ i ∈ I, I.card ≤ (S i).card) :
    ∃ g : ι → α, (∀ i ∈ I, g i ∈ S i) ∧ Set.InjOn g I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨g, hg, hinj⟩ := ih fun i hi =>
      (card_le_card (subset_insert a I)).trans (h i (mem_insert_of_mem hi))
    have hlt : (I.image g).card < (S a).card := by
      calc (I.image g).card ≤ I.card := card_image_le
        _ < (insert a I).card := by rw [card_insert_of_notMem ha]; omega
        _ ≤ (S a).card := h a (mem_insert_self a I)
    obtain ⟨x, hxS, hxg⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hne : ∀ k ∈ I, k ≠ a := fun k hk e => ha (e ▸ hk)
    refine ⟨fun i => if i = a then x else g i, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simp [hxS]
      · simp [hne i hi, hg i hi]
    · intro i hi j hj hij
      have hi' : i = a ∨ i ∈ I := by simpa using hi
      have hj' : j = a ∨ j ∈ I := by simpa using hj
      dsimp only at hij
      rcases hi' with rfl | hi' <;> rcases hj' with rfl | hj'
      · rfl
      · rw [if_pos rfl, if_neg (hne j hj')] at hij
        exact absurd (hij ▸ mem_image_of_mem g hj') hxg
      · rw [if_pos rfl, if_neg (hne i hi')] at hij
        exact absurd (hij.symm ▸ mem_image_of_mem g hi') hxg
      · rw [if_neg (hne i hi'), if_neg (hne j hj')] at hij
        exact hinj hi' hj' hij

variable {V : Type*} [Fintype V]

/-- A map whose non-fixed points are adjacent to their image, which is fixed, has connected
fibres. -/
theorem fibresConnected_of_star {G : SimpleGraph V} {π : V → V}
    (h : ∀ v, π v = v ∨ (π (π v) = π v ∧ G.Adj v (π v))) : FibresConnected G π := by
  intro u w huw
  have hz : π (π u) = π u := by
    rcases h u with h1 | ⟨h1, -⟩
    · rw [h1, h1]
    · exact h1
  have hmem : ∀ v, π v = π u → v ∈ fibre π u := fun v hv => by simp [fibre, hv]
  have hzu : ReflTransGen (InAdj G (fibre π u)) u (π u) := by
    rcases h u with h1 | ⟨-, h2⟩
    · rw [h1]
    · exact ReflTransGen.single ⟨hmem u rfl, hmem _ hz, h2⟩
  have hzw : ReflTransGen (InAdj G (fibre π u)) (π u) w := by
    rcases h w with h1 | ⟨-, h2⟩
    · rw [huw, h1]
    · rw [← huw] at h2
      exact ReflTransGen.single ⟨hmem _ hz, hmem w huw.symm, h2.symm⟩
  exact hzu.trans hzw

/-- A clique on at least `t` vertices gives a `K_t` minor. -/
theorem isMinor_of_clique_finset {K : SimpleGraph V} (s : Finset V) {t : ℕ} (hs : t ≤ s.card)
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → K.Adj u v) : IsMinor (⊤ : SimpleGraph (Fin t)) K := by
  let f : Fin t → V := fun i => (s.equivFin.symm ⟨i, lt_of_lt_of_le i.2 hs⟩).1
  refine isMinor_of_clique f fun i j hij => h _ (s.equivFin.symm _).2 _ (s.equivFin.symm _).2 ?_
  intro e
  have := s.equivFin.symm.injective (Subtype.ext e)
  exact hij (Fin.ext (by simpa using this))

/-- The non-neighbours of `v` in `W`, other than `v`. -/
noncomputable def nonNbr (K : SimpleGraph V) (W : Finset V) (v : V) : Finset V :=
  W.filter (fun u => u ≠ v ∧ ¬ K.Adj v u)

/-- The number of ordered pairs of distinct non-adjacent vertices of `W`. -/
noncomputable def nonPairs (K : SimpleGraph V) (W : Finset V) : ℕ :=
  ∑ v ∈ W, (nonNbr K W v).card

theorem mem_nonNbr {K : SimpleGraph V} {W : Finset V} {v u : V} :
    u ∈ nonNbr K W v ↔ u ∈ W ∧ u ≠ v ∧ ¬ K.Adj v u := by
  simp [nonNbr]

/-- If there is no ordered non-adjacent pair, `W` is a clique. -/
theorem adj_of_nonPairs_eq_zero {K : SimpleGraph V} {W : Finset V} (h : nonPairs K W = 0)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) (huv : u ≠ v) : K.Adj u v := by
  by_contra hn
  have h0 := (sum_eq_zero_iff.1 h) u hu
  rw [card_eq_zero] at h0
  have : v ∈ nonNbr K W u := mem_nonNbr.2 ⟨hv, huv.symm, hn⟩
  rw [h0] at this
  simp at this

end DelcourtPostle
