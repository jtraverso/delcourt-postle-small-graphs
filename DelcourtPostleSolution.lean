/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import CliqueMinorsLib.Minors
public import DelcourtPostle.SmallColouring
public import DelcourtPostle.Reduction
public import DelcourtPostle.Main23

/-!
# Solution

`CliqueMinors.MinorModel` and `CliqueMinors.IsMinor` come from `CliqueMinorsLib.Minors` of the
registered entry PALOMAR-2026-10-16-000001 (jtraverso/hadwiger-mader at
`cb10154cd439a419d0bbf34052839dd27242b619`, a dependency of the registered entry
PALOMAR-2026-11-04-000001, jtraverso/kostochka-thomason-minors at
`c7ddf34b1e4f9ba71932003c91176e2e6bb92d9f`). The statements of the Challenge are proved in
`DelcourtPostle.DuchetMeyniel` (`duchet_meyniel`), `DelcourtPostle.SmallColouring`
(`colorable_of_hallRatio`, `colorable_of_not_isMinor`), `DelcourtPostle.Reduction` (`Thm16`,
`thm15_of_thm16`), `DelcourtPostle.LittleLemma` (`nbr`, `inSum`, `outSum`, `little_lemma`),
`DelcourtPostle.Theorem23` (`NPBipartite`) and `DelcourtPostle.Main23`
(`small_dense_subgraph_of_np`).
-/
