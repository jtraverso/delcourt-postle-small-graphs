/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Neighbour counts and Lemma 4.2 of Delcourt–Postle

`nbr G v A` is the set of neighbours of `v` in `A`. For a vertex set `S`,
`inSum G S = ∑_{v ∈ S} |N(v) ∩ S| = 2 e(G[S])` and `outSum G S = ∑_{v ∈ S} |N(v) \ S| = e(S, V \ S)`.

`little_lemma` (**Lemma 4.2**, "that remarkable little lemma"): if `r > 2`, `δ > 0` and
`(r - 2) e(G[S]) > (r - 1) δ |S| + e(S, V \ S)`, then some nonempty `S' ⊆ S` has minimum degree at
least `δ` in `G[S']` and `deg_G(v) ≤ r |N(v) ∩ S'|` for every `v ∈ S'`.
-/

@[expose] public section

open SimpleGraph Finset

namespace DelcourtPostle

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbours of `v` in `A`. -/
def nbr (v : V) (A : Finset V) : Finset V := A.filter (G.Adj v)

/-- `∑_{v ∈ S} |N(v) ∩ S|`, twice the number of edges of `G[S]`. -/
def inSum (S : Finset V) : ℕ := ∑ v ∈ S, (nbr G v S).card

/-- `∑_{v ∈ S} |N(v) \ S|`, the number of edges between `S` and its complement. -/
def outSum (S : Finset V) : ℕ := ∑ v ∈ S, (nbr G v Sᶜ).card

variable {G}

theorem nbr_card_add (v : V) (S : Finset V) :
    (nbr G v S).card + (nbr G v Sᶜ).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree, nbr, nbr, ← card_union_of_disjoint]
  · congr 1
    ext u; simp [mem_neighborFinset]; tauto
  · exact disjoint_filter_filter (disjoint_compl_right)

theorem nbr_erase_card {u v : V} {S : Finset V} (hv : v ∈ S) :
    (nbr G u S).card = (nbr G u (S.erase v)).card + if G.Adj u v then 1 else 0 := by
  unfold nbr
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.2 ⟨hv, h⟩)]
    have : 0 < (S.filter (G.Adj u)).card := card_pos.2 ⟨v, mem_filter.2 ⟨hv, h⟩⟩
    omega
  · rw [erase_eq_of_notMem (by simp [h])]; rfl

theorem nbr_compl_erase_card {u v : V} {S : Finset V} (hv : v ∈ S) :
    (nbr G u (S.erase v)ᶜ).card = (nbr G u Sᶜ).card + if G.Adj u v then 1 else 0 := by
  unfold nbr
  have : (S.erase v)ᶜ = insert v Sᶜ := by
    ext w; by_cases hw : w = v <;> simp [hw, hv]
  rw [this, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hv])]
  · rfl

theorem sum_adj_erase {v : V} {S : Finset V} :
    (∑ u ∈ S.erase v, if G.Adj u v then 1 else 0) = (nbr G v S).card := by
  rw [sum_boole, Nat.cast_id, nbr]
  congr 1
  ext u
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, hu⟩, h⟩; exact ⟨hu, h.symm⟩
  · rintro ⟨hu, h⟩; exact ⟨⟨h.ne', hu⟩, h.symm⟩

theorem inSum_erase {v : V} {S : Finset V} (hv : v ∈ S) :
    (inSum G (S.erase v) : ℝ) = inSum G S - 2 * (nbr G v S).card := by
  unfold inSum
  rw [← add_sum_erase S _ hv]
  have : ∑ u ∈ S.erase v, (nbr G u S).card =
      ∑ u ∈ S.erase v, (nbr G u (S.erase v)).card + (nbr G v S).card := by
    rw [← sum_adj_erase, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => nbr_erase_card hv
  rw [this]; push_cast; ring

theorem outSum_erase {v : V} {S : Finset V} (hv : v ∈ S) :
    (outSum G (S.erase v) : ℝ) = outSum G S - (nbr G v Sᶜ).card + (nbr G v S).card := by
  unfold outSum
  rw [← add_sum_erase S _ hv]
  have : ∑ u ∈ S.erase v, (nbr G u (S.erase v)ᶜ).card =
      ∑ u ∈ S.erase v, (nbr G u Sᶜ).card + (nbr G v S).card := by
    rw [← sum_adj_erase, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => nbr_compl_erase_card hv
  rw [this]; push_cast; ring

/-- **Delcourt–Postle, Lemma 4.2.** Here `inSum G S / 2 = e(G[S])` and
`outSum G S = e(G(S, V \ S))`. -/
theorem little_lemma (r δ : ℝ) (hr : 2 < r) (hδ : 0 < δ) (S : Finset V)
    (h : (r - 2) * (inSum G S / 2) > (r - 1) * δ * S.card + outSum G S) :
    ∃ S' ⊆ S, S'.Nonempty ∧ ∀ v ∈ S', δ ≤ (nbr G v S').card ∧
      (G.degree v : ℝ) ≤ r * (nbr G v S').card := by
  induction S using Finset.strongInduction with
  | H S ih =>
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [inSum, outSum] at h
    · exact hS
  by_cases hgood : ∀ v ∈ S, δ ≤ (nbr G v S).card ∧ (G.degree v : ℝ) ≤ r * (nbr G v S).card
  · exact ⟨S, le_rfl, hne, hgood⟩
  push_neg at hgood
  obtain ⟨v, hv, hbad⟩ := hgood
  have hlt : S.erase v ⊂ S := erase_ssubset hv
  have hdeg := nbr_card_add (G := G) v S
  have hdeg' : (G.degree v : ℝ) = (nbr G v S).card + (nbr G v Sᶜ).card := by
    exact_mod_cast hdeg.symm
  have hcard : ((S.erase v).card : ℝ) = S.card - 1 := by
    rw [card_erase_of_mem hv, Nat.cast_sub (one_le_card.2 hne)]; simp
  have hin := inSum_erase (G := G) hv
  have hout := outSum_erase (G := G) hv
  set a : ℝ := ((nbr G v S).card : ℝ)
  set b : ℝ := ((nbr G v Sᶜ).card : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hS' : (r - 2) * (inSum G (S.erase v) / 2) >
      (r - 1) * δ * (S.erase v).card + outSum G (S.erase v) := by
    rw [hin, hout, hcard]
    by_cases h1 : δ ≤ a
    · have h2 := hbad h1
      rw [hdeg'] at h2
      nlinarith
    · push_neg at h1
      nlinarith
  obtain ⟨S', hS'S, hne', hgood'⟩ := ih _ hlt hS'
  exact ⟨S', hS'S.trans (erase_subset _ _), hne', hgood'⟩

end DelcourtPostle
