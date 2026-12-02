# Delcourt–Postle: colouring small graphs, Lemma 4.2 and small dense subgraphs (Lean 4)

A Lean 4 / Mathlib formalization of parts of

> Michelle Delcourt, Luke Postle, *Reducing linear Hadwiger's conjecture to coloring small graphs*,
> Journal of the AMS (2024); arXiv:2108.01633.

The main theorem of the paper (graphs without a `K_t` minor are `O(t log log t)`-colourable,
Theorem 1.5) is **not** proved here unconditionally; see "Scope" below.

## Statements (`DelcourtPostleChallenge.lean`)

Finite simple graphs; minors are branch-set models (`CliqueMinors.MinorModel`, the definition of
the registered entry PALOMAR-2026-10-16-000001, jtraverso/hadwiger-mader).

| Lean name | Source | Status |
|---|---|---|
| `DelcourtPostle.duchet_meyniel` | Duchet–Meyniel 1982; Theorem 3.3 of the paper (with `2t − 3` instead of `2(t − 1)`) | proved |
| `DelcourtPostle.colorable_of_hallRatio` | Lemma 3.1 and Corollary 3.2 | proved |
| `DelcourtPostle.colorable_of_not_isMinor` | colouring of small `K_t`-minor-free graphs (Section 3) | proved |
| `DelcourtPostle.thm15_of_thm16` | Section 3: Theorem 1.6 ⇒ Theorem 1.5 | proved (Theorem 1.6 is the hypothesis `Thm16 C`) |
| `DelcourtPostle.little_lemma` | Lemma 4.2 | proved |
| `DelcourtPostle.small_dense_subgraph_of_np` | Theorem 2.3 (up to its last line, Mader's lemma) | proved, assuming Theorem 4.1 (Norin–Postle) as the hypothesis `NPBipartite C₁` |

## Scope

* Theorem 1.6 (Sections 5–7) is not formalized. It uses, as black boxes, Girão–Narayanan
  (`χ ≥ 7k` gives a `k`-connected subgraph losing `≤ 6k` colours), Bollobás–Thomason linkage,
  Wollan's rooted-minor theorem and Kawarabayashi's lemma, none of which is in Mathlib or in the
  Palomar registry. Consequently Theorem 1.5 is only proved conditionally (`thm15_of_thm16`).
* Theorem 4.1 (Norin–Postle, *Connectivity and choosability of graphs with no `K_t` minor*,
  Theorem 3.2) is not formalized; it is the explicit hypothesis of
  `small_dense_subgraph_of_np`. The Kostochka–Thomason bound (Theorem 4.3) is taken from the
  registered entry PALOMAR-2026-11-04-000001 (pinned dependency) with an existential constant.
* Theorem 2.3 is stated with its conclusion before Mader's lemma: a nonempty `R` with
  `|R| ≤ C² t log³ t` and `e(G[R]) ≥ 2k|R|` (the paper then takes a `k`-connected subgraph of
  `G[R]`). Corollary 1.7–1.10 and Corollary 3.5 (Molloy) are not formalized.

## Build

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`; dependency
`jtraverso/kostochka-thomason-minors @ c7ddf34` (which requires `jtraverso/hadwiger-mader @ cb10154`).

```
lake build DelcourtPostle DelcourtPostleChallenge DelcourtPostleSolution
```

## License

Apache 2.0 (see `LICENSE`).
