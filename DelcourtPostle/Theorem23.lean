/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.Valid
public import DelcourtPostle.KTBound
public import DelcourtPostle.Arith

/-!
# Theorem 2.3 of Delcourt–Postle: small dense subgraphs

`NPBipartite C₁` is the unbalanced bipartite density theorem of Norin and Postle (Theorem 4.1 of
Delcourt–Postle, Theorem 3.2 of Norin–Postle, *Connectivity and choosability of graphs with no
`K_t` minor*): for `t ≥ 3`, a graph without a `K_t` minor has at most
`C₁ t √(log t) √(|A||B|) + (t - 2)(|A| + |B|)` edges between disjoint sets `A` and `B`.

`core`: the proof of Theorem 2.3 for a graph with exactly `C k |V|` edges, assuming
`NPBipartite C₁`. The argument is the one of the paper: contract a maximal family of disjoint
connected sets of size `L = ⌈10 log² t (t/k)²⌉` losing at most `d/10` edges per contracted vertex,
remove the contracted vertices `X`, the vertices `Y` with many neighbours in `X` and the vertices
`Z` of large degree, apply Lemma 4.2 to the rest, contract one more maximal connected set inside
the set `S'` it gives, and take `R = N(x_{m+1}) \ X`.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

universe u

/-- The unbalanced bipartite density theorem of Norin–Postle, with constant `C₁`. -/
def NPBipartite (C₁ : ℝ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → ∀ A B : Finset V,
    Disjoint A B → ((G.interedges A B).card : ℝ) ≤
      C₁ * t * Real.sqrt (Real.log t) * Real.sqrt (A.card * B.card) + (t - 2) * (A.card + B.card)

variable {V : Type u} [Fintype V]

theorem card_interedges_eq (G : SimpleGraph V) (A B : Finset V) :
    (G.interedges A B).card = ∑ a ∈ A, (nbr G a B).card := by
  rw [interedges_def, card_filter, sum_product]
  exact sum_congr rfl fun a _ => by rw [nbr, card_filter]

/-- `2 e(K) = 2 e(K[S]) + 2 e(S, T) + 2 e(K[T])` when all edges lie in `S ∪ T`. -/
theorem twice_edges_split (K : SimpleGraph V) (S T : Finset V) (hST : Disjoint S T)
    (hnb : ∀ v w, K.Adj v w → w ∈ S ∪ T) :
    2 * K.edgeFinset.card = inSum K S + 2 * outSum K S + inSum K T := by
  have hc : ∀ v, nbr K v Sᶜ = nbr K v T := by
    intro v; ext w
    simp only [nbr, mem_filter, mem_compl]
    constructor
    · rintro ⟨hw, h⟩
      rcases mem_union.1 (hnb v w h) with h' | h'
      · exact absurd h' hw
      · exact ⟨h', h⟩
    · rintro ⟨hw, h⟩; exact ⟨disjoint_right.1 hST hw, h⟩
  rw [← sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl S]
  have h1 : ∑ v ∈ S, K.degree v = inSum K S + outSum K S := by
    rw [inSum, outSum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => (nbr_card_add v S).symm
  have h2 : ∑ v ∈ Sᶜ, K.degree v = outSum K S + inSum K T := by
    have : ∑ v ∈ Sᶜ, K.degree v = ∑ v ∈ Sᶜ, (nbr K v S).card + ∑ v ∈ Sᶜ, (nbr K v T).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by rw [← hc]; exact (nbr_card_add v S).symm
    have h3 : ∑ v ∈ Sᶜ, (nbr K v S).card = outSum K S := double_count (K := K) Sᶜ S
    rw [this, h3]
    congr 1
    rw [inSum]
    symm
    apply sum_subset (fun v hv => mem_compl.2 (disjoint_right.1 hST hv))
    intro v hvS hvT
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    simp only [nbr, mem_filter] at hw
    rcases mem_union.1 (hnb w v hw.2.symm) with h | h
    · exact (mem_compl.1 hvS) h
    · exact hvT h
  rw [h1, h2]; ring

end DelcourtPostle
