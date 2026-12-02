/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import KostochkaThomason.Main
public import DelcourtPostle.LittleLemma
public import DelcourtPostle.DuchetMeyniel

/-!
# The Kostochka–Thomason bound in the form used by Delcourt–Postle

`kt_density` (the form of Theorem 4.3 of Delcourt–Postle, with an existential constant): there is
`C₀` such that a graph without a `K_t` minor (`t ≥ 3`) has at most `C₀ t √(log t) |V|` edges. It is
derived from the registered entry PALOMAR-2026-11-04-000001 (`KostochkaThomason.kostochka_thomason`).

`kt_inSum`: the same bound for the subgraph induced by a vertex set `T`, in the form
`∑_{v ∈ T} |N(v) ∩ T| ≤ 2 C₀ t √(log t) |T|`.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

universe u

theorem kt_density : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ t : ℕ, 3 ≤ t → ∀ (V : Type u) [Fintype V]
    (G : SimpleGraph V), ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
    (G.edgeFinset.card : ℝ) ≤ C₀ * t * Real.sqrt (Real.log t) * Fintype.card V := by
  obtain ⟨c, hc, hKT⟩ := KostochkaThomason.kostochka_thomason.{u}
  refine ⟨max 2 (8 / c ^ 2), le_max_left _ _, ?_⟩
  intro t ht V _ G hG
  set C₀ := max 2 (8 / c ^ 2) with hC₀
  have hC2 : 2 ≤ C₀ := le_max_left _ _
  have hCc : 8 / c ^ 2 ≤ C₀ := le_max_right _ _
  by_contra hlt
  push_neg at hlt
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog1 : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9
      (by norm_num))) ht3)
  have hs1 : 1 ≤ Real.sqrt (Real.log t) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hlog1
  set X := C₀ * t * Real.sqrt (Real.log t) with hX
  have hX6 : 6 ≤ X := by
    have : 2 * 3 * 1 ≤ C₀ * t * Real.sqrt (Real.log t) := by gcongr
    linarith
  set d := ⌊X⌋₊ with hd
  have hdX : (d : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXd : X < d + 1 := Nat.lt_floor_add_one X
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) < d := by linarith
    exact_mod_cast this.le
  have hn : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · exfalso
      have he := G.card_edgeFinset_le_card_choose_two
      rw [h] at he hlt
      have he0 : G.edgeFinset.card = 0 := by simpa using he
      rw [he0] at hlt; simp at hlt
    · exact h
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  apply hG
  refine hKT d hd2 V G ?_ t ?_
  · have : (d : ℝ) * Fintype.card V ≤ G.edgeFinset.card :=
      le_trans (mul_le_mul_of_nonneg_right hdX (by positivity)) hlt.le
    exact_mod_cast this
  · -- `t ≤ c d / √(log d)`
    have hd0 : (0 : ℝ) < d := by positivity
    have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd2)
    have hdhalf : X / 2 ≤ d := by linarith
    -- `log d ≤ (C₀ + 2) log t`
    have hlogX : Real.log d ≤ (C₀ + 2) * Real.log t := by
      have h1 : Real.log d ≤ Real.log X := Real.log_le_log hd0 hdX
      have h2 : Real.log X = Real.log C₀ + Real.log t + Real.log (Real.sqrt (Real.log t)) := by
        rw [hX, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
      have h3 : Real.log C₀ ≤ C₀ * Real.log t := by
        have := Real.log_le_sub_one_of_pos (show 0 < C₀ by linarith)
        nlinarith
      have h4 : Real.log (Real.sqrt (Real.log t)) ≤ Real.log t := by
        have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.log t) by positivity)
        have h5 : Real.sqrt (Real.log t) ≤ Real.log t := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        linarith
      linarith
    have hsq : Real.sqrt (Real.log d) ≤ Real.sqrt (C₀ + 2) * Real.sqrt (Real.log t) := by
      rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hlogX
    have hsd : 0 < Real.sqrt (Real.log d) := Real.sqrt_pos.2 hlogd
    rw [le_div_iff₀ hsd]
    -- `c C₀ ≥ 2 √(C₀ + 2)`
    have hkey : 2 * Real.sqrt (C₀ + 2) ≤ c * C₀ := by
      have h1 : Real.sqrt (C₀ + 2) ≤ Real.sqrt (2 * C₀) := Real.sqrt_le_sqrt (by linarith)
      have h2 : 2 * Real.sqrt (2 * C₀) ≤ c * C₀ := by
        rw [show 2 * Real.sqrt (2 * C₀) = Real.sqrt (8 * C₀) by
          rw [show (8 : ℝ) * C₀ = 2 ^ 2 * (2 * C₀) by ring,
            Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num) (2 * C₀),
            Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]]
        rw [Real.sqrt_le_left (by positivity)]
        have : 8 ≤ c ^ 2 * C₀ := by
          rw [div_le_iff₀ (by positivity)] at hCc; linarith
        nlinarith
      linarith
    have hst : 0 < Real.sqrt (Real.log t) := by linarith
    calc (t : ℝ) * Real.sqrt (Real.log d)
        ≤ t * (Real.sqrt (C₀ + 2) * Real.sqrt (Real.log t)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * Real.sqrt (C₀ + 2)) * (t * Real.sqrt (Real.log t)) / 2 := by ring
      _ ≤ (c * C₀) * (t * Real.sqrt (Real.log t)) / 2 := by gcongr
      _ = c * (X / 2) := by rw [hX]; ring
      _ ≤ c * d := mul_le_mul_of_nonneg_left hdhalf hc.le

variable {V : Type u}

/-- A clique minor of an induced subgraph is a clique minor of the graph. -/
theorem isMinor_of_induce {K : SimpleGraph V} {T : Set V} {r : ℕ}
    (h : IsMinor (⊤ : SimpleGraph (Fin r)) (K.induce T)) : IsMinor (⊤ : SimpleGraph (Fin r)) K := by
  obtain ⟨M⟩ := h
  let P : Fin r → Finset V := fun i => (M.branch i).map (Function.Embedding.subtype _)
  refine ⟨⟨P, fun i => (M.branch_nonempty i).map, fun i => ?_, fun i j hij => ?_,
    fun i j hij => ?_⟩⟩
  · obtain ⟨b, hb⟩ := M.branch_nonempty i
    have hbP : b.1 ∈ P i := mem_map_of_mem _ hb
    apply induce_connected_of_root K (P i) b.1 hbP
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
    have := reflTransGen_of_connected (M.branch_connected i) hb hw
    exact this.lift Subtype.val (fun a c hac => ⟨mem_map_of_mem _ hac.1, mem_map_of_mem _ hac.2.1,
      hac.2.2⟩)
  · exact (disjoint_map _).2 (M.branch_disjoint i j hij)
  · obtain ⟨a, ha, b, hb, hab⟩ := M.branch_adjacent i j hij
    exact ⟨a.1, mem_map_of_mem _ ha, b.1, mem_map_of_mem _ hb, hab⟩

variable [Fintype V]

theorem inSum_eq_induce (K : SimpleGraph V) (T : Finset V) :
    inSum K T = 2 * (K.induce (T : Set V)).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges, inSum]
  rw [← Finset.sum_coe_sort T]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun v => by simp)) _ _ fun v => ?_
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun a ha => ⟨a, (mem_filter.1 ha).1⟩) (fun a ha => ?_) (fun a _ b _ h => ?_)
    (fun b hb => ?_)
  · simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype]
    exact (mem_filter.1 ha).2
  · simpa using h
  · refine ⟨b.1, ?_, rfl⟩
    simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype] at hb
    exact mem_filter.2 ⟨b.2, hb⟩

theorem kt_inSum (C₀ : ℝ) (hC₀ : ∀ t : ℕ, 3 ≤ t → ∀ (W : Type u) [Fintype W]
    (G : SimpleGraph W), ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
    (G.edgeFinset.card : ℝ) ≤ C₀ * t * Real.sqrt (Real.log t) * Fintype.card W)
    (t : ℕ) (ht : 3 ≤ t) (K : SimpleGraph V) (hK : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) K)
    (T : Finset V) : (inSum K T : ℝ) ≤ 2 * C₀ * t * Real.sqrt (Real.log t) * T.card := by
  have h := hC₀ t ht (T : Set V) (K.induce (T : Set V)) (fun h => hK (isMinor_of_induce h))
  rw [inSum_eq_induce]
  have hc : Fintype.card (T : Set V) = T.card := by simp
  rw [hc] at h
  have h2 : ((K.induce (T : Set V)).edgeFinset.card : ℝ) ≤
      C₀ * t * Real.sqrt (Real.log t) * T.card := by convert h
  push_cast
  linarith

end DelcourtPostle
