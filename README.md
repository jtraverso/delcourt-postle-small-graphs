# Delcourt–Postle: colouring small graphs, Lemma 4.2, the Norin–Postle bipartite density theorem and small highly connected subgraphs (Lean 4)

A Lean 4 / Mathlib formalization of parts of

> Michelle Delcourt, Luke Postle, *Reducing linear Hadwiger's conjecture to coloring small graphs*,
> Journal of the AMS (2024); arXiv:2108.01633.

and of the unbalanced bipartite density theorem it uses,

> Sergey Norin, Luke Postle, *Connectivity and choosability of graphs with no `K_t` minor*,
> arXiv:2004.10367, Lemma 3.1 and Theorem 3.2 (Theorem 4.1 of Delcourt–Postle).

The main theorem of Delcourt–Postle (graphs without a `K_t` minor are `O(t log log t)`-colourable,
Theorem 1.5) is **not** proved here unconditionally; see "Scope" below.

## Statements (`DelcourtPostleChallenge.lean`)

Finite simple graphs; minors are branch-set models (`CliqueMinors.MinorModel`, the definition of
the registered entry PALOMAR-2026-10-16-000001, jtraverso/hadwiger-mader); `k`-connectivity is
`Mader.IsKConnected` (more than `k` vertices, connected after deleting any set of fewer than `k`
vertices; the definition of the registered entry PALOMAR-2026-10-23-000016,
jtraverso/mader-connectivity).

| Lean name | Source | Status |
|---|---|---|
| `DelcourtPostle.duchet_meyniel` | Duchet–Meyniel 1982; Theorem 3.3 of the paper (with `2t − 3` instead of `2(t − 1)`) | proved |
| `DelcourtPostle.colorable_of_hallRatio` | Lemma 3.1 and Corollary 3.2 | proved |
| `DelcourtPostle.colorable_of_not_isMinor` | colouring of small `K_t`-minor-free graphs (Section 3) | proved |
| `DelcourtPostle.thm15_of_thm16` | Section 3: Theorem 1.6 ⇒ Theorem 1.5 | proved (Theorem 1.6 is the hypothesis `Thm16 C`) |
| `DelcourtPostle.little_lemma` | Lemma 4.2 | proved |
| `DelcourtPostle.small_dense_subgraph_of_np` | Theorem 2.3 (up to its last line, Mader's lemma) | proved, assuming Theorem 4.1 (Norin–Postle) as the hypothesis `NPBipartite C₁` |
| `DelcourtPostle.np_bipartite` (v2) | Theorem 4.1 = Norin–Postle Theorem 3.2: `∃ C₁, NPBipartite C₁` | proved |
| `DelcourtPostle.small_dense_subgraph` (v2) | Theorem 2.3 up to its last line | proved |
| `DelcourtPostle.small_connected_subgraph_of_np` (v2) | Theorem 2.3 (nonempty `k`-connected subgraph on `≤ C² t log³ t` vertices) | proved, assuming `NPBipartite C₁` |
| `DelcourtPostle.small_connected_subgraph` (v2) | Theorem 2.3 | proved |

## Version 2

* **Norin–Postle, Theorem 3.2** (`DelcourtPostle/NPTheorem.lean`): a minimal counterexample over
  all graphs on the vertex type, by induction on `|A| + |B|`, with constant `C₁ = 600 C₀`, where
  `C₀` is the (existential) Kostochka–Thomason constant of PALOMAR-2026-11-04-000001 (the paper
  uses Kostochka's `3.2 t √(log t)` and `C = 6400`). Deleting a vertex `v₀ ∈ A` and identifying
  two of its neighbours `x, y ∈ B` is a quotient (`quot`) by a map with connected fibres.
* **Lemma 3.1** (`DelcourtPostle/NPLemma31.lean`): the random choice of `l`-subsets is replaced
  by counting. The sets `X_1, …, X_t` are chosen greedily among the `l`-subsets of the remaining
  part of `Z`; at every step more than half of them are good and joined by an edge to all earlier
  ones (Markov's inequality and `C(m, l) ≤ C(p, l)(m/p)^l`), which makes the paper's sets `Y_j`
  unnecessary. The branch sets are completed with distinct common neighbours of each vertex and a
  root (a greedy system of distinct representatives).
* **The random contraction** in the proof of Theorem 3.2 (`DelcourtPostle/NPSample.lean`) is an
  average over all choice functions (`Fintype.piFinset`): some choice leaves at most
  `n (n − 1) e^{−2s/n}` ordered non-adjacent pairs in `X = N(v₀)`.
* **Theorem 2.3** (`DelcourtPostle/Mader23.lean`): Mader's theorem (`Mader.mader`, pinned
  dependency jtraverso/mader-connectivity) applied to `G[R]` gives a `(k + 1)`-connected, hence
  `k`-connected, induced subgraph.
* Source remarks (Norin–Postle, proof of Theorem 3.2): "As `α ≤ 1`" should read `α ≥ 1`; the
  bound `exp(−sl/(18t)) ≤ exp(−(C/72) log t)` should read `exp(−(C/1296) log t)` (harmless, as
  `6400/1296 > 3`); in the proof of Lemma 3.1 the estimate `2qn/(|Z| − 1) ≤ 7q` needs
  `⌊n/3⌋ − 1 ≥ 2n/7`, which fails for small `n` (e.g. `n = 9`) but holds where the lemma is
  applied (`n ≥ 20t`); the formal proof uses `|Z| ≥ n/2` and other constants and covers all
  `n ≥ 9t`. None of this affects the results.

## Scope

* Theorem 1.6 (Sections 5–7) is not formalized. It uses, as black boxes, Girão–Narayanan
  (`χ ≥ 7k` gives a `k`-connected subgraph losing `≤ 6k` colours), Bollobás–Thomason linkage,
  Wollan's rooted-minor theorem and Kawarabayashi's lemma, none of which is in Mathlib or in the
  Palomar registry. Consequently Theorem 1.5 is only proved conditionally (`thm15_of_thm16`).
* The Kostochka–Thomason bound (Theorem 4.3 of Delcourt–Postle, Theorem 2.2 of Norin–Postle) is
  taken from the registered entry PALOMAR-2026-11-04-000001 (pinned dependency) with an
  existential constant; so the constants of `np_bipartite` and Theorem 2.3 are existential.
* Corollaries 1.7–1.10 and Corollary 3.5 (Molloy) are not formalized.

## Build

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`; dependencies
`jtraverso/kostochka-thomason-minors @ c7ddf34` (which requires `jtraverso/hadwiger-mader @ cb10154`)
and `jtraverso/mader-connectivity @ b471abc`.

```
lake build DelcourtPostle DelcourtPostleChallenge DelcourtPostleSolution
```

## License

Apache 2.0 (see `LICENSE`).
