/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.SmallColouring

/-!
# Theorem 1.6 implies Theorem 1.5 (Delcourt–Postle, Section 3)

`Thm16 C` is the statement of Theorem 1.6 of Delcourt–Postle with constant `C`: for `t ≥ 3`, a
graph `G` without a `K_t` minor satisfies `χ(G) ≤ C t (1 + f(G, t))`, where `f(G, t)` is the
maximum of `χ(H)/a` over integers `t/√(log t) ≤ a ≤ t` and subgraphs `H` of `G` with
`v(H) ≤ C a log⁴ a` and no `K_a` minor. The maximum is expressed through an upper bound `φ`:
whenever `χ(H) ≤ a φ` for every such pair `(a, H)`, then `χ(G) ≤ C t (1 + φ)`.

A subgraph `H` of `G` is given by a spanning subgraph `H ≤ G` and a vertex set `S`; it is
`H.induce S`.

`thm15_of_thm16`: **the deduction of Theorem 1.5 from Theorem 1.6** in Section 3 of the paper. If
`Thm16 C` holds then there is `C'` with `χ(G) ≤ ⌈C' t log log t⌉` for every `t ≥ 3` and every
graph without a `K_t` minor. The small graphs are coloured by `colorable_of_not_isMinor`
(Duchet–Meyniel and Lemma 3.1).
-/

@[expose] public section

open SimpleGraph CliqueMinors

namespace DelcourtPostle

universe u

/-- The statement of Theorem 1.6 of Delcourt–Postle with constant `C` (graphs on `Type u`). -/
def Thm16 (C : ℝ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → ∀ φ : ℝ, 0 ≤ φ →
    (∀ a : ℕ, (t : ℝ) / Real.sqrt (Real.log t) ≤ a → a ≤ t →
      ∀ H : SimpleGraph V, H ≤ G → ∀ S : Finset V,
        (S.card : ℝ) ≤ C * a * Real.log a ^ 4 →
        ¬ IsMinor (⊤ : SimpleGraph (Fin a)) (H.induce (S : Set V)) →
        (H.induce (S : Set V)).Colorable ⌊a * φ⌋₊) →
    G.Colorable ⌊C * t * (1 + φ)⌋₊

theorem three_le_of_ge (t a : ℕ) (ht : 3 ≤ t) (ha : (t : ℝ) / Real.sqrt (Real.log t) ≤ a) :
    3 ≤ a := by
  by_contra h
  push_neg at h
  have ha2 : (a : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 h
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.2 hlog
  have h1 : (t : ℝ) ≤ 2 * Real.sqrt (Real.log t) := by
    rw [div_le_iff₀ hs] at ha; nlinarith
  have h2 : (t : ℝ) ^ 2 ≤ 4 * Real.log t := by
    have := Real.sq_sqrt hlog.le
    nlinarith
  have h3 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  nlinarith

theorem log_log_pos (t : ℕ) (ht : 3 ≤ t) : 0 < Real.log (Real.log 3) ∧
    Real.log (Real.log 3) ≤ Real.log (Real.log t) := by
  have h3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  refine ⟨Real.log_pos h3, Real.log_le_log (by linarith) ?_⟩
  exact Real.log_le_log (by norm_num) (by exact_mod_cast ht)

/-- The colour bound for the small subgraphs in the proof of Theorem 1.5. -/
theorem small_bound (Cp : ℝ) (hC : 1 ≤ Cp) (t a : ℕ) (ha3 : 3 ≤ a) (hat : a ≤ t) (n : ℝ)
    (hn0 : 0 ≤ n) (hn : n ≤ Cp * a * Real.log a ^ 4) :
    (2 + max (Real.log (n / ((2 * a - 3 : ℕ) : ℝ))) 0) * ((2 * a - 3 : ℕ) : ℝ) ≤
      a * (2 * (2 + Real.log Cp + 4 * Real.log (Real.log t))) := by
  have ha3' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hp : ((2 * a - 3 : ℕ) : ℝ) = 2 * a - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hp]
  have hlC : 0 ≤ Real.log Cp := Real.log_nonneg hC
  have hla : 1 < Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le
      (lt_trans Real.exp_one_lt_d9 (by norm_num)) ha3')
  have hlat : Real.log (Real.log a) ≤ Real.log (Real.log t) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by exact_mod_cast hat))
  have hll : 0 ≤ Real.log (Real.log a) := Real.log_nonneg hla.le
  have hmax : max (Real.log (n / (2 * a - 3))) 0 ≤ Real.log Cp + 4 * Real.log (Real.log t) := by
    apply max_le _ (by linarith)
    rcases hn0.lt_or_eq with hpos | hzero
    · have hq : n / (2 * a - 3) ≤ Cp * Real.log a ^ 4 := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Cp * Real.log a ^ 4 := by positivity
        nlinarith
      calc Real.log (n / (2 * a - 3)) ≤ Real.log (Cp * Real.log a ^ 4) :=
            Real.log_le_log (div_pos hpos (by linarith)) hq
        _ = Real.log Cp + 4 * Real.log (Real.log a) := by
            rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ Real.log Cp + 4 * Real.log (Real.log t) := by linarith
    · rw [← hzero, zero_div, Real.log_zero]; linarith
  have hll' : 0 ≤ Real.log (Real.log t) := le_trans hll hlat
  have hA : 0 ≤ 2 + max (Real.log (n / (2 * a - 3))) 0 := by
    have := le_max_right (Real.log (n / (2 * a - 3))) 0; linarith
  calc (2 + max (Real.log (n / (2 * a - 3))) 0) * (2 * a - 3)
      ≤ (2 + (Real.log Cp + 4 * Real.log (Real.log t))) * (2 * a - 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (2 + (Real.log Cp + 4 * Real.log (Real.log t))) * (2 * a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = a * (2 * (2 + Real.log Cp + 4 * Real.log (Real.log t))) := by ring

/-- **Delcourt–Postle, Theorem 1.6 ⇒ Theorem 1.5.** If Theorem 1.6 holds with some constant `C`,
then graphs with no `K_t` minor are `O(t log log t)`-colourable. -/
theorem thm15_of_thm16 (C : ℝ) (h : Thm16.{u} C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ t : ℕ, 3 ≤ t → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      G.Colorable ⌈C' * t * Real.log (Real.log t)⌉₊ := by
  set Cp := max C 1 with hCp
  have hC1 : 1 ≤ Cp := le_max_right _ _
  have hlC : 0 ≤ Real.log Cp := Real.log_nonneg hC1
  set L := Real.log (Real.log 3)
  have hL : 0 < L := (log_log_pos 3 le_rfl).1
  refine ⟨Cp * (8 + (5 + 2 * Real.log Cp) / L), by positivity, ?_⟩
  intro t ht V _ G hG
  obtain ⟨-, hLt⟩ := log_log_pos t ht
  set ll := Real.log (Real.log t)
  set φ := 2 * (2 + Real.log Cp + 4 * ll)
  have hφ : 0 ≤ φ := by
    have : 0 ≤ ll := le_trans hL.le hLt
    positivity
  have hcol := h t ht V G hG φ hφ (by
    intro a ha hat H _ S hS hH
    have ha3 := three_le_of_ge t a ht ha
    have hS' : (S.card : ℝ) ≤ Cp * a * Real.log a ^ 4 := by
      refine le_trans hS (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    have hc := colorable_of_not_isMinor (G := H.induce (S : Set V)) a (by omega) hH
    refine hc.mono (Nat.floor_le_floor ?_)
    have hcard : Fintype.card (S : Set V) = S.card := by simp
    rw [hcard]
    exact small_bound Cp hC1 t a ha3 hat _ (by positivity) hS')
  refine hcol.mono (le_trans (Nat.floor_le_floor ?_) (Nat.floor_le_ceil _))
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hll : L ≤ ll := hLt
  have h1 : 1 + φ ≤ (8 + (5 + 2 * Real.log Cp) / L) * ll := by
    have e : (5 + 2 * Real.log Cp) / L * ll ≥ 5 + 2 * Real.log Cp := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hL]
      exact mul_le_mul_of_nonneg_left hll (by linarith)
    simp only [φ]; nlinarith
  have hφ1 : 0 ≤ 1 + φ := by linarith
  calc C * t * (1 + φ) ≤ Cp * t * (1 + φ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0) hφ1
    _ ≤ Cp * t * ((8 + (5 + 2 * Real.log Cp) / L) * ll) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Cp * (8 + (5 + 2 * Real.log Cp) / L) * t * ll := by ring

end DelcourtPostle
