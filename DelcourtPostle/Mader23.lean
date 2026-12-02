/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MaderLib.Mader
public import DelcourtPostle.Main23
public import DelcourtPostle.NPTheorem

/-!
# Theorem 2.3 of Delcourt–Postle with its final application of Mader's lemma

* `small_connected_subgraph_of_np`: Theorem 2.3 (a nonempty `k`-connected subgraph on at most
  `C² t log³ t` vertices), assuming the Norin–Postle bipartite density theorem `NPBipartite C₁`.
  The dense set `R` of `small_dense_subgraph_of_np` has `e(G[R]) ≥ 2k|R|`, and Mader's theorem
  (`Mader.mader`, registered entry PALOMAR-2026-10-23-000016, jtraverso/mader-connectivity) gives a
  `(k + 1)`-connected induced subgraph of `G[R]`.
* `small_dense_subgraph`, `small_connected_subgraph`: the same statements without hypothesis,
  through `np_bipartite`.

`k`-connectivity is `Mader.IsKConnected` (more than `k` vertices, connected after deleting fewer
than `k` vertices).
-/

@[expose] public section

open SimpleGraph Finset CliqueMinors

namespace DelcourtPostle

open Classical

universe u

theorem isKConnected_of_succ {W : Type*} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (h : Mader.IsKConnected H (k + 1)) : Mader.IsKConnected H k :=
  ⟨by have := h.1; omega, fun T hT => h.2 T (by omega)⟩

theorem isKConnected_of_iso {W W' : Type*} [Fintype W] [Fintype W'] {H : SimpleGraph W}
    {H' : SimpleGraph W'} (e : H ≃g H') {k : ℕ} (h : Mader.IsKConnected H k) :
    Mader.IsKConnected H' k := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact h.1, fun T hT => ?_⟩
  have hT' : (e.symm '' T).ncard < k := by
    rw [Set.ncard_image_of_injective _ e.symm.injective]; exact hT
  have hc := h.2 _ hT'
  have hmem : ∀ v : W, v ∈ (e.symm '' T)ᶜ ↔ e v ∉ T := by
    intro v
    rw [Set.mem_compl_iff, not_iff_not]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hv; exact ⟨e v, hv, by simp⟩
  let f : H.induce (e.symm '' T)ᶜ →g H'.induce Tᶜ :=
    { toFun := fun v => ⟨e v.1, (hmem v.1).1 v.2⟩
      map_rel' := fun {a b} hab => by
        simp only [comap_adj, Function.Embedding.coe_subtype] at hab ⊢
        exact e.map_adj_iff.2 hab }
  refine hc.map f fun w => ⟨⟨e.symm w.1, (hmem _).2 (by rw [RelIso.apply_symm_apply]; exact w.2)⟩, ?_⟩
  apply Subtype.ext
  simp [f]

theorem mem_map_subtype_iff {V : Type*} {R : Set V} {S : Finset R} {v : V} :
    v ∈ S.map (Function.Embedding.subtype (· ∈ R)) ↔ ∃ h : v ∈ R, (⟨v, h⟩ : R) ∈ S := by
  simp only [mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h, hS⟩; exact ⟨_, hS, rfl⟩

/-- An induced subgraph of an induced subgraph is an induced subgraph. -/
noncomputable def inducedIso {V : Type*} (G : SimpleGraph V) (R : Set V) (S : Finset R) :
    (G.induce R).induce (S : Set R) ≃g
      G.induce ((S.map (Function.Embedding.subtype (· ∈ R)) : Finset V) : Set V) where
  toFun x := ⟨x.1.1, mem_map_subtype_iff.2 ⟨x.1.2, x.2⟩⟩
  invFun y := ⟨⟨y.1, (mem_map_subtype_iff.1 y.2).fst⟩, (mem_map_subtype_iff.1 y.2).snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem small_connected_subgraph_of_np (C₁ : ℝ) (hNP : NPBipartite.{u} C₁) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ S : Finset V, S.Nonempty ∧ Mader.IsKConnected (G.induce (S : Set V)) k ∧
        (S.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 := by
  obtain ⟨C, hC, h⟩ := small_dense_subgraph_of_np C₁ hNP
  refine ⟨C, hC, fun t k ht htk V _ _ G hE hG => ?_⟩
  obtain ⟨R, hRne, hRc, hRe⟩ := h t k ht htk V G hE hG
  have hk : 1 ≤ k := le_trans ht htk
  have : Nonempty (R : Set V) := ⟨⟨_, hRne.choose_spec⟩⟩
  have hd : 4 * k * Fintype.card (R : Set V) ≤ 2 * (G.induce (R : Set V)).edgeSet.ncard := by
    have h2 : (G.induce (R : Set V)).edgeSet.ncard = (G.induce (R : Set V)).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    have hcR : Fintype.card (R : Set V) = R.card := by simp
    rw [h2, hcR]
    calc 4 * k * R.card = 2 * (2 * k * R.card) := by ring
      _ ≤ 2 * (G.induce (R : Set V)).edgeFinset.card := Nat.mul_le_mul_left 2 hRe
  obtain ⟨S, hS, -⟩ := Mader.mader (G.induce (R : Set V)) hk hd
  set S' := S.map (Function.Embedding.subtype (· ∈ (R : Set V))) with hS'
  have hS'c : S'.card = S.card := card_map _
  have hSR : S'.card ≤ R.card := by
    rw [hS'c]
    calc S.card ≤ Fintype.card (R : Set V) := card_le_univ S
      _ = R.card := by simp
  have hconn : Mader.IsKConnected (G.induce (S' : Set V)) k :=
    isKConnected_of_succ (isKConnected_of_iso (inducedIso G (R : Set V) S) hS)
  refine ⟨S', ?_, hconn, le_trans (by exact_mod_cast hSR) hRc⟩
  rw [← card_pos]
  have := hconn.1
  simp only [coe_sort_coe, Fintype.card_coe] at this
  omega

/-- **Delcourt–Postle, Theorem 2.3** before its final application of Mader's lemma
(unconditional). -/
theorem small_dense_subgraph :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ R : Finset V, R.Nonempty ∧ (R.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 ∧
        2 * k * R.card ≤ (G.induce (R : Set V)).edgeFinset.card := by
  obtain ⟨C₁, hNP⟩ := np_bipartite.{u}
  exact small_dense_subgraph_of_np C₁ hNP

/-- **Delcourt–Postle, Theorem 2.3** (unconditional). -/
theorem small_connected_subgraph :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t k : ℕ, 1 ≤ t → t ≤ k → ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V), C * k * Fintype.card V ≤ G.edgeFinset.card →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∃ S : Finset V, S.Nonempty ∧ Mader.IsKConnected (G.induce (S : Set V)) k ∧
        (S.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 := by
  obtain ⟨C₁, hNP⟩ := np_bipartite.{u}
  exact small_connected_subgraph_of_np C₁ hNP

end DelcourtPostle
