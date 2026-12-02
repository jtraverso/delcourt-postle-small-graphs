/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.Core

/-!
# Theorem 2.3 of Delcourt–Postle, assuming the Norin–Postle bipartite density theorem

`small_dense_subgraph_of_np`: if the unbalanced bipartite density theorem of Norin–Postle holds
with some constant `C₁` (`NPBipartite C₁`), then there is an integer `C ≥ 1` such that for all
integers `1 ≤ t ≤ k`, every graph with at least `C k |V|` edges and no `K_t` minor has a nonempty
vertex set `R` with `|R| ≤ C² t log³ t` and `e(G[R]) ≥ 2k |R|` (average degree at least `4k`).

This is Theorem 2.3 of the paper up to its last line (Mader's lemma, which turns `d(G[R]) ≥ 2k`
into a `k`-connected subgraph of `G[R]`).
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

universe u

theorem NPBipartite.mono {C₁ C₁' : ℝ} (h : NPBipartite.{u} C₁) (hle : C₁ ≤ C₁') :
    NPBipartite.{u} C₁' := by
  intro t ht V _ _ G _ hG A B hAB
  refine le_trans (h t ht V G hG A B hAB) ?_
  gcongr

theorem isMinor_of_edge_le_two {V : Type u} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : IsMinor (⊤ : SimpleGraph (Fin t)) G := by
  interval_cases t
  · exact isMinor_of_clique (fun _ => u) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · exact (hasModelIn_two (S := ({u, v} : Finset V)) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) huv).isMinor

theorem small_dense_subgraph_of_np (C₁ : ℝ) (hNP : NPBipartite.{u} C₁) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ R : Finset V, R.Nonempty ∧ (R.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 ∧
        2 * k * R.card ≤ (G.induce (R : Set V)).edgeFinset.card := by
  obtain ⟨C₀, hC₀2, hKT⟩ := kt_density.{u}
  set C₁' := max C₁ 1
  have hC₁' : 1 ≤ C₁' := le_max_right _ _
  have hNP' : NPBipartite.{u} C₁' := hNP.mono (le_max_left _ _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈48 + 6 * C₁' + C₀⌉₊ := ⟨_, rfl⟩
  have hNr : 48 + 6 * C₁' + C₀ ≤ N := hN ▸ Nat.le_ceil _
  refine ⟨10 * N, ?_, ?_⟩
  · have : (1 : ℝ) ≤ N := by linarith
    have h1 : 1 ≤ N := by exact_mod_cast this
    omega
  intro t k ht1 htk V _ _ G hE hmin
  have hCr : ((10 * N : ℕ) : ℝ) = 10 * N := by push_cast; ring
  -- `G` has an edge
  have hpos : 0 < G.edgeFinset.card := by
    have h1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have h2 : 0 < Fintype.card V := Fintype.card_pos
    have : 0 < 10 * N * k * Fintype.card V :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) h1) (by omega)) h2
    omega
  by_cases ht3 : t ≤ 2
  · exfalso
    obtain ⟨e, he⟩ := card_pos.1 hpos
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      exact hmin (isMinor_of_edge_le_two he t ht1 ht3)
  push_neg at ht3
  -- a spanning subgraph with exactly `C k |V|` edges
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hE
  set G₀ := fromEdgeSet (E : Set (Sym2 V))
  have hG₀le : G₀ ≤ G := by
    intro a b h
    rw [fromEdgeSet_adj] at h
    have := hEsub h.1
    rwa [mem_edgeFinset, mem_edgeSet] at this
  have hG₀E : G₀.edgeFinset = E := by
    ext e
    rw [mem_edgeFinset, edgeSet_fromEdgeSet]
    simp only [Set.mem_sdiff, mem_coe, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun hd => ?_⟩
      have := hEsub h
      rw [mem_edgeFinset] at this
      exact G.not_isDiag_of_mem_edgeSet this hd
  have hG₀min : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G₀ := fun h => hmin (isMinor_mono hG₀le h)
  obtain ⟨R, hRne, hRsize, hRdens⟩ := core C₁' C₀ hC₁' hNP' (by linarith) hKT (10 * N) N rfl
    (by have h48 : (48 : ℝ) ≤ N := by linarith
        have h48' : 48 ≤ N := by exact_mod_cast h48
        omega)
    (by rw [hCr]; linarith) (by rw [hCr]; linarith) (by rw [hCr]; linarith)
    t k (by omega) htk G₀ (by convert (congrArg Finset.card hG₀E).trans hEcard) hG₀min
  refine ⟨R, hRne, by exact_mod_cast hRsize, ?_⟩
  have hmono : inSum G₀ R ≤ inSum G R :=
    sum_le_sum fun v _ => card_le_card fun w hw => by
      simp only [nbr, mem_filter] at hw ⊢; exact ⟨hw.1, hG₀le hw.2⟩
  have heq := inSum_eq_induce G R
  have h4 : 2 * (2 * k * R.card) ≤ 2 * (G.induce (R : Set V)).edgeFinset.card := by
    rw [← heq]
    calc 2 * (2 * k * R.card) = 4 * k * R.card := by ring
      _ ≤ inSum G R := le_trans hRdens hmono
  exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

end DelcourtPostle
