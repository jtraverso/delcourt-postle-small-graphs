/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Delcourt–Postle, *Reducing linear Hadwiger's conjecture to coloring small graphs*: Section 3, Lemma 4.2 and Theorem 2.3

Finite simple graphs; minors are branch-set models (`CliqueMinors.MinorModel`, copied verbatim
from `CliqueMinorsLib/Minors.lean` of the registered entry PALOMAR-2026-10-16-000001,
jtraverso/hadwiger-mader).

* `DelcourtPostle.duchet_meyniel` (**Duchet–Meyniel 1982**, Theorem 3.3 of the paper): if `G` has
  no `K_t` minor (`t ≥ 2`), every vertex set `S` contains an independent set `I` with
  `|S| ≤ (2t - 3)|I|` (Hall ratio at most `2t - 3 ≤ 2(t - 1)`).
* `DelcourtPostle.colorable_of_hallRatio` (**Lemma 3.1 and Corollary 3.2**): Hall ratio at most
  `p ≥ 1` implies `χ(G) ≤ (2 + max (log (|V|/p)) 0) p`.
* `DelcourtPostle.colorable_of_not_isMinor`: a `K_t`-minor-free graph on `n` vertices is
  `⌊(2 + max (log (n/(2t-3))) 0)(2t-3)⌋`-colourable (the colouring of small graphs, Section 3).
* `DelcourtPostle.thm15_of_thm16` (**Theorem 1.6 ⇒ Theorem 1.5**, Section 3): if Theorem 1.6 holds
  with some constant (`Thm16 C`), graphs without a `K_t` minor are `⌈C' t log log t⌉`-colourable.
* `DelcourtPostle.little_lemma` (**Lemma 4.2**).
* `DelcourtPostle.small_dense_subgraph_of_np` (**Theorem 2.3**, small dense subgraphs, without its
  last step through Mader's lemma), assuming the unbalanced bipartite density theorem of
  Norin–Postle (Theorem 4.1 of the paper) as the explicit hypothesis `NPBipartite C₁`.

Version 2 adds (`Mader.IsKConnected` is copied verbatim from `MaderLib/Mader.lean` of the
registered entry PALOMAR-2026-10-23-000016, jtraverso/mader-connectivity):

* `DelcourtPostle.np_bipartite` (**Norin–Postle, Theorem 3.2** = Theorem 4.1 of the paper): the
  unbalanced bipartite density theorem holds with some constant, `∃ C₁, NPBipartite C₁`.
* `DelcourtPostle.small_dense_subgraph`: the conclusion of `small_dense_subgraph_of_np` without
  hypothesis.
* `DelcourtPostle.small_connected_subgraph_of_np` (**Theorem 2.3** with its final step through
  Mader's lemma, assuming `NPBipartite C₁`) and `DelcourtPostle.small_connected_subgraph`
  (**Theorem 2.3**, unconditional): a nonempty `k`-connected induced subgraph on at most
  `C² t log³ t` vertices.
-/

@[expose] public section

open SimpleGraph

namespace CliqueMinors

variable {V W : Type*}

/-- A branch-set model of `H` as a minor of `G`: disjoint, nonempty, connected branch sets, one
for every vertex of `H`, with an edge of `G` between the branch sets of adjacent vertices. -/
structure MinorModel (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : W → Finset V
  branch_nonempty : ∀ w, (branch w).Nonempty
  branch_connected : ∀ w, (G.induce (↑(branch w) : Set V)).Connected
  branch_disjoint : ∀ w w', w ≠ w' → Disjoint (branch w) (branch w')
  branch_adjacent : ∀ w w', H.Adj w w' → ∃ u ∈ branch w, ∃ v ∈ branch w', G.Adj u v

/-- `H` is a minor of `G`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop := Nonempty (MinorModel G H)

end CliqueMinors

namespace Mader

variable {V : Type*}

/-- `G` is `k`-connected: it has more than `k` vertices and stays connected after the deletion of
any set of fewer than `k` vertices. -/
def IsKConnected [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Set V, S.ncard < k → (G.induce Sᶜ).Connected

end Mader

open CliqueMinors

namespace DelcourtPostle

/-! ## Section 3: colouring small graphs -/

/-- **Duchet–Meyniel (1982).** If `G` has no `K_t` minor (`t ≥ 2`), every vertex set `S`
contains an independent set `I` with `|S| ≤ (2t - 3)|I|`. -/
theorem duchet_meyniel {V : Type*} (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t)
    (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G) (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ (2 * t - 3) * I.card := by
  sorry

/-- **Delcourt–Postle, Lemma 3.1 and Corollary 3.2.** If every vertex set `S` contains an
independent set `I` with `|S| ≤ p |I|` (`p ≥ 1`), then `G` is
`⌊(2 + max (log (|V| / p)) 0) · p⌋`-colourable. -/
theorem colorable_of_hallRatio {V : Type*} {G : SimpleGraph V} [Fintype V] (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ S : Finset V, ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ p * I.card) :
    G.Colorable ⌊(2 + max (Real.log (Fintype.card V / p)) 0) * p⌋₊ := by
  sorry

/-- **Small `K_t`-minor-free graphs** (Delcourt–Postle, Section 3, with Duchet–Meyniel): a graph
on `n` vertices with no `K_t` minor (`t ≥ 2`) is
`⌊(2 + max (log (n / (2t - 3))) 0) · (2t - 3)⌋`-colourable. -/
theorem colorable_of_not_isMinor {V : Type*} {G : SimpleGraph V} [Fintype V] (t : ℕ) (ht : 2 ≤ t)
    (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G) :
    G.Colorable
      ⌊(2 + max (Real.log (Fintype.card V / ((2 * t - 3 : ℕ) : ℝ))) 0) * ((2 * t - 3 : ℕ) : ℝ)⌋₊ := by
  sorry

universe u

/-- The statement of Theorem 1.6 of Delcourt–Postle with constant `C` (graphs on `Type u`): for
`t ≥ 3` and `G` without a `K_t` minor, `χ(G) ≤ C t (1 + f(G, t))`, where `f(G, t)` is the maximum
of `χ(H)/a` over integers `t/√(log t) ≤ a ≤ t` and subgraphs `H` of `G` (a spanning subgraph
`H ≤ G` restricted to a vertex set `S`) with `|S| ≤ C a log⁴ a` and no `K_a` minor; the maximum is
expressed through any upper bound `φ ≥ 0`. -/
def Thm16 (C : ℝ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → ∀ φ : ℝ, 0 ≤ φ →
    (∀ a : ℕ, (t : ℝ) / Real.sqrt (Real.log t) ≤ a → a ≤ t →
      ∀ H : SimpleGraph V, H ≤ G → ∀ S : Finset V,
        (S.card : ℝ) ≤ C * a * Real.log a ^ 4 →
        ¬ IsMinor (⊤ : SimpleGraph (Fin a)) (H.induce (S : Set V)) →
        (H.induce (S : Set V)).Colorable ⌊a * φ⌋₊) →
    G.Colorable ⌊C * t * (1 + φ)⌋₊

/-- **Delcourt–Postle, Theorem 1.6 ⇒ Theorem 1.5.** If Theorem 1.6 holds with some constant `C`,
then graphs with no `K_t` minor are `O(t log log t)`-colourable. -/
theorem thm15_of_thm16 (C : ℝ) (h : Thm16.{u} C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ t : ℕ, 3 ≤ t → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      G.Colorable ⌈C' * t * Real.log (Real.log t)⌉₊ := by
  sorry

/-! ## Lemma 4.2 -/

section Little

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbours of `v` in `A`. -/
def nbr (v : V) (A : Finset V) : Finset V := A.filter (G.Adj v)

/-- `∑_{v ∈ S} |N(v) ∩ S|`, twice the number of edges of `G[S]`. -/
def inSum (S : Finset V) : ℕ := ∑ v ∈ S, (nbr G v S).card

/-- `∑_{v ∈ S} |N(v) \ S|`, the number of edges between `S` and its complement. -/
def outSum (S : Finset V) : ℕ := ∑ v ∈ S, (nbr G v Sᶜ).card

variable {G}

/-- **Delcourt–Postle, Lemma 4.2.** Here `inSum G S / 2 = e(G[S])` and
`outSum G S = e(G(S, V \ S))`. -/
theorem little_lemma (r δ : ℝ) (hr : 2 < r) (hδ : 0 < δ) (S : Finset V)
    (h : (r - 2) * (inSum G S / 2) > (r - 1) * δ * S.card + outSum G S) :
    ∃ S' ⊆ S, S'.Nonempty ∧ ∀ v ∈ S', δ ≤ (nbr G v S').card ∧
      (G.degree v : ℝ) ≤ r * (nbr G v S').card := by
  sorry

end Little

/-! ## Theorem 2.3 -/

/-- The unbalanced bipartite density theorem of Norin–Postle (Theorem 4.1 of Delcourt–Postle),
with constant `C₁`: for `t ≥ 3`, a graph without a `K_t` minor has at most
`C₁ t √(log t) √(|A||B|) + (t - 2)(|A| + |B|)` edges between disjoint vertex sets `A` and `B`. -/
def NPBipartite (C₁ : ℝ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → ∀ A B : Finset V,
    Disjoint A B → ((G.interedges A B).card : ℝ) ≤
      C₁ * t * Real.sqrt (Real.log t) * Real.sqrt (A.card * B.card) + (t - 2) * (A.card + B.card)

open Classical in
/-- **Delcourt–Postle, Theorem 2.3** (up to the final application of Mader's lemma), assuming the
Norin–Postle bipartite density theorem: there is an integer `C ≥ 1` such that for integers
`1 ≤ t ≤ k`, every graph with at least `C k |V|` edges and no `K_t` minor has a nonempty vertex
set `R` with `|R| ≤ C² t log³ t` spanning at least `2k |R|` edges. -/
theorem small_dense_subgraph_of_np (C₁ : ℝ) (hNP : NPBipartite.{u} C₁) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ R : Finset V, R.Nonempty ∧ (R.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 ∧
        2 * k * R.card ≤ (G.induce (R : Set V)).edgeFinset.card := by
  sorry

/-! ## Theorem 4.1 (Norin–Postle) and Theorem 2.3 (version 2) -/

/-- **Norin–Postle, Theorem 3.2** (Theorem 4.1 of Delcourt–Postle), the unbalanced bipartite
density theorem: there is `C₁` such that for `t ≥ 3`, a graph without a `K_t` minor has at most
`C₁ t √(log t) √(|A||B|) + (t - 2)(|A| + |B|)` edges between disjoint vertex sets `A` and `B`. -/
theorem np_bipartite : ∃ C₁ : ℝ, NPBipartite.{u} C₁ := by
  sorry

open Classical in
/-- **Delcourt–Postle, Theorem 2.3** before its final application of Mader's lemma
(unconditional): the conclusion of `small_dense_subgraph_of_np`. -/
theorem small_dense_subgraph :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ R : Finset V, R.Nonempty ∧ (R.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 ∧
        2 * k * R.card ≤ (G.induce (R : Set V)).edgeFinset.card := by
  sorry

open Classical in
/-- **Delcourt–Postle, Theorem 2.3**, assuming the Norin–Postle bipartite density theorem: there
is an integer `C ≥ 1` such that for integers `1 ≤ t ≤ k`, every graph with at least `C k |V|` edges
and no `K_t` minor has a nonempty vertex set `S` with `|S| ≤ C² t log³ t` inducing a `k`-connected
subgraph. -/
theorem small_connected_subgraph_of_np (C₁ : ℝ) (hNP : NPBipartite.{u} C₁) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ S : Finset V, S.Nonempty ∧ Mader.IsKConnected (G.induce (S : Set V)) k ∧
        (S.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 := by
  sorry

open Classical in
/-- **Delcourt–Postle, Theorem 2.3** (unconditional): there is an integer `C ≥ 1` such that for
integers `1 ≤ t ≤ k`, every graph with at least `C k |V|` edges and no `K_t` minor has a nonempty
vertex set `S` with `|S| ≤ C² t log³ t` inducing a `k`-connected subgraph. -/
theorem small_connected_subgraph :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ S : Finset V, S.Nonempty ∧ Mader.IsKConnected (G.induce (S : Set V)) k ∧
        (S.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 := by
  sorry

end DelcourtPostle
