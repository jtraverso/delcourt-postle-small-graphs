/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.NPLemma31
public import DelcourtPostle.NPSample
public import DelcourtPostle.NPArith
public import DelcourtPostle.KTBound
public import DelcourtPostle.Theorem23

/-!
# The Norin–Postle unbalanced bipartite density theorem

`np_bipartite`: there is `C₁` with `NPBipartite C₁` (Theorem 3.2 of Norin–Postle, *Connectivity
and choosability of graphs with no `K_t` minor*; Theorem 4.1 of Delcourt–Postle): for `t ≥ 3`, a
graph with no `K_t` minor has at most `C₁ t √(log t) √(|A||B|) + (t - 2)(|A| + |B|)` edges between
disjoint vertex sets `A` and `B`.

The proof follows Norin–Postle: a minimal counterexample (induction on `|A| + |B|`, over all
graphs on the vertex type) with `|A| ≥ |B|`; every vertex of `A` has many neighbours in `B`
(`npf_sub1`); a vertex `v₀ ∈ A` of degree at most `2 C₀ t √(log t)` exists by the
Kostochka–Thomason bound; any two neighbours `x, y` of `v₀` have at least
`s = (C/4) t √(log t) √(|A|/|B|)` common neighbours in `A - v₀` (delete `v₀` and identify `x` with
`y`, `npf_sub2`); contracting the vertices of `A - v₀` onto neighbours in `X = N(v₀)`
(`exists_contraction`) gives either a clique on `X ∪ {v₀}` or a graph on `X` to which Lemma 3.1
(`lemma31`) applies (`final_arith`). Here `C = 600 C₀`, where `C₀` is the Kostochka–Thomason
constant of `kt_density`.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

universe u

variable {V : Type u} [Fintype V]

theorem np_step (C₀ : ℝ) (hC₀ : 2 ≤ C₀) (hKT : ∀ t : ℕ, 3 ≤ t → ∀ (W : Type u) [Fintype W]
      (G : SimpleGraph W), ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      (G.edgeFinset.card : ℝ) ≤ C₀ * t * Real.sqrt (Real.log t) * Fintype.card W)
    (t : ℕ) (ht : 3 ≤ t) (G : SimpleGraph V) (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G)
    (A B : Finset V) (hAB : Disjoint A B) (hba : B.card ≤ A.card)
    (IH : ∀ (G' : SimpleGraph V), ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G' → ∀ A' B' : Finset V,
      Disjoint A' B' → A'.card + B'.card < A.card + B.card →
      ∑ w ∈ A', ((nbr G' w B').card : ℝ) ≤ npf (600 * C₀) t A'.card B'.card) :
    ∑ w ∈ A, ((nbr G w B).card : ℝ) ≤ npf (600 * C₀) t A.card B.card := by
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog1 : 1 ≤ Real.log t := log_ge_one_of_three htR
  have hsq1 : 1 ≤ Real.sqrt (Real.log t) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hlog1
  have hL0 : 0 ≤ (t : ℝ) * Real.sqrt (Real.log t) := by positivity
  have hK0 : 0 ≤ 600 * C₀ * t * Real.sqrt (Real.log t) := by positivity
  have hKL : 600 * C₀ * t * Real.sqrt (Real.log t) = 600 * C₀ * ((t : ℝ) * Real.sqrt (Real.log t)) :=
    by ring
  by_contra hcon
  push_neg at hcon
  -- `|B| ≥ 1`
  have hb1 : 1 ≤ B.card := by
    by_contra h
    push_neg at h
    have hB : B = ∅ := card_eq_zero.1 (by omega)
    have h0 : ∑ w ∈ A, ((nbr G w B).card : ℝ) = 0 :=
      sum_eq_zero fun w _ => by rw [hB]; simp [nbr]
    rw [h0] at hcon
    exact absurd hcon (not_lt.2 (npf_nonneg _ _ _ _ hK0 (by linarith) (by positivity)
      (by positivity)))
  have ha1 : 1 ≤ A.card := le_trans hb1 hba
  have haR : (1 : ℝ) ≤ A.card := by exact_mod_cast ha1
  have hbR : (1 : ℝ) ≤ B.card := by exact_mod_cast hb1
  have hbaR : (B.card : ℝ) ≤ A.card := by exact_mod_cast hba
  -- `ρ = √(|A||B|)`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt ((A.card : ℝ) * B.card) := ⟨_, rfl⟩
  have hab0 : (0 : ℝ) < (A.card : ℝ) * B.card := by positivity
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.2 hab0
  have hρ2 : ρ ^ 2 = (A.card : ℝ) * B.card := hρ ▸ Real.sq_sqrt hab0.le
  have hρa : ρ ≤ A.card := by
    rw [hρ]
    calc Real.sqrt ((A.card : ℝ) * B.card) ≤ Real.sqrt ((A.card : ℝ) * A.card) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = A.card := Real.sqrt_mul_self (by positivity)
  have hA1 : 1 / 2 ≤ (A.card : ℝ) / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hB1 : 0 ≤ (B.card : ℝ) / (2 * ρ) := by positivity
  have hA1B1 : (A.card : ℝ) / (2 * ρ) * ((B.card : ℝ) / (2 * ρ)) = 1 / 4 := by
    have h4 : (2 * ρ) * (2 * ρ) = 4 * ((A.card : ℝ) * B.card) := by nlinarith [hρ2]
    rw [div_mul_div_comm, h4, div_eq_iff (by positivity)]; ring
  -- (i) every vertex of `A` has many neighbours in `B`
  have hdeg : ∀ v ∈ A, 600 * C₀ * t * Real.sqrt (Real.log t) * ((B.card : ℝ) / (2 * ρ)) +
      (t - 2) < (nbr G v B).card := by
    intro v hv
    have h1 := IH G hG (A.erase v) B (disjoint_of_subset_left (erase_subset _ _) hAB)
      (by rw [card_erase_of_mem hv]; omega)
    rw [card_erase_of_mem hv, Nat.cast_sub ha1, Nat.cast_one] at h1
    have hsplit := add_sum_erase A (fun w => ((nbr G w B).card : ℝ)) hv
    have h2 := npf_sub1 (600 * C₀) t A.card B.card hK0 haR hbR
    rw [← hρ] at h2
    linarith
  -- (ii) a vertex `v₀ ∈ A` of small degree (Kostochka–Thomason)
  have hKTi := kt_inSum C₀ hKT t ht G hG (A ∪ B)
  have hin : 2 * (∑ w ∈ A, (nbr G w B).card) ≤ inSum G (A ∪ B) := by
    rw [inSum, sum_union hAB]
    have hdc := double_count (K := G) A B
    have h1 : ∑ w ∈ A, (nbr G w B).card ≤ ∑ w ∈ A, (nbr G w (A ∪ B)).card :=
      sum_le_sum fun w _ => card_le_card (filter_subset_filter _ subset_union_right)
    have h2 : ∑ w ∈ B, (nbr G w A).card ≤ ∑ w ∈ B, (nbr G w (A ∪ B)).card :=
      sum_le_sum fun w _ => card_le_card (filter_subset_filter _ subset_union_left)
    omega
  have hinR : 2 * (∑ w ∈ A, ((nbr G w B).card : ℝ)) ≤ inSum G (A ∪ B) := by exact_mod_cast hin
  have hcardU : ((A ∪ B).card : ℝ) = A.card + B.card := by
    rw [card_union_of_disjoint hAB]; push_cast; ring
  rw [hcardU] at hKTi
  have hC0L := mul_nonneg (by linarith : (0 : ℝ) ≤ C₀) hL0
  have heAB : ∑ w ∈ A, ((nbr G w B).card : ℝ) ≤ 2 * C₀ * ((t : ℝ) * Real.sqrt (Real.log t)) * A.card := by
    have := mul_le_mul_of_nonneg_left hbaR hC0L
    linarith
  obtain ⟨v0, hv0A, hv0⟩ : ∃ v0 ∈ A,
      ((nbr G v0 B).card : ℝ) ≤ 2 * C₀ * ((t : ℝ) * Real.sqrt (Real.log t)) := by
    by_contra hno
    push_neg at hno
    have hAne : A.Nonempty := card_pos.1 (by omega)
    have := sum_lt_sum_of_nonempty hAne hno
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hv0B : v0 ∉ B := Finset.disjoint_left.1 hAB hv0A
  have hdeg0 := hdeg v0 hv0A
  -- (iii) common neighbours
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 600 * C₀ * t * Real.sqrt (Real.log t) * ((A.card : ℝ) / (2 * ρ)) / 2 :=
    ⟨_, rfl⟩
  have hcommon : ∀ x ∈ (nbr G v0 B), ∀ y ∈ (nbr G v0 B), x ≠ y →
      s ≤ (((A.erase v0).filter (fun w => G.Adj w x ∧ G.Adj w y)).card : ℝ) := by
    intro x hx y hy hxy
    have hxB : x ∈ B := (mem_filter.1 hx).1
    have hyB : y ∈ B := (mem_filter.1 hy).1
    have hv0x : G.Adj v0 x := (mem_filter.1 hx).2
    have hv0y : G.Adj v0 y := (mem_filter.1 hy).2
    have hxv0 : x ≠ v0 := fun e => hv0B (e ▸ hxB)
    have hyv0 : y ≠ v0 := fun e => hv0B (e ▸ hyB)
    let H : Finset V := {v0, x, y}
    have hv0H : v0 ∈ H := mem_insert_self _ _
    have hπ : FibresConnected G (contractTo H v0) := by
      apply fibresConnected_of_star
      intro v
      by_cases hvH : v ∈ H
      · rw [contractTo_of_mem hvH, contractTo_of_mem hv0H]
        by_cases hvv : v = v0
        · exact Or.inl hvv.symm
        · refine Or.inr ⟨rfl, ?_⟩
          have : v = x ∨ v = y := by
            simp only [H, mem_insert, mem_singleton] at hvH; tauto
          rcases this with h | h
          · rw [h]; exact hv0x.symm
          · rw [h]; exact hv0y.symm
      · exact Or.inl (contractTo_of_notMem hvH)
    have hG' : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) (quot G (contractTo H v0)) :=
      fun h => hG (isMinor_of_quot hπ (by omega) h)
    have hyBx : y ∈ B.erase x := mem_erase.2 ⟨hxy.symm, hyB⟩
    have hv0B2 : v0 ∉ (B.erase x).erase y := fun h => hv0B (mem_of_mem_erase (mem_of_mem_erase h))
    have hA'B' : Disjoint (A.erase v0) (insert v0 ((B.erase x).erase y)) := by
      rw [disjoint_insert_right]
      exact ⟨fun h => (mem_erase.1 h).1 rfl,
        disjoint_of_subset_left (erase_subset _ _)
          (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _)) hAB)⟩
    have hA'c : (A.erase v0).card = A.card - 1 := card_erase_of_mem hv0A
    have hB'c : (insert v0 ((B.erase x).erase y)).card = B.card - 1 := by
      rw [card_insert_of_notMem hv0B2, card_erase_of_mem hyBx, card_erase_of_mem hxB]
      have : 2 ≤ B.card := by
        have := card_le_card (show ({x, y} : Finset V) ⊆ B by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        rwa [card_pair hxy] at this
      omega
    have h1 := IH (quot G (contractTo H v0)) hG' (A.erase v0) (insert v0 ((B.erase x).erase y))
      hA'B' (by rw [hA'c, hB'c]; omega)
    rw [hA'c, hB'c, Nat.cast_sub ha1, Nat.cast_sub hb1, Nat.cast_one] at h1
    have hwH : ∀ w ∈ A.erase v0, w ∉ H := by
      intro w hw hwH
      have hwA := mem_of_mem_erase hw
      have hwv0 := ne_of_mem_erase hw
      simp only [H, mem_insert, mem_singleton] at hwH
      rcases hwH with h | h | h
      · exact hwv0 h
      · exact Finset.disjoint_left.1 hAB hwA (h ▸ hxB)
      · exact Finset.disjoint_left.1 hAB hwA (h ▸ hyB)
    have hper : ∀ w ∈ A.erase v0, (nbr G w B).card ≤
        (nbr (quot G (contractTo H v0)) w (insert v0 ((B.erase x).erase y))).card +
          (if G.Adj w x ∧ G.Adj w y then 1 else 0) := by
      intro w hw
      have hwH' := hwH w hw
      have e1 := nbr_erase_card (G := G) (u := w) hxB
      have e2 := nbr_erase_card (G := G) (u := w) hyBx
      have e3 := nbr_erase_card (G := quot G (contractTo H v0)) (u := w)
        (mem_insert_self v0 ((B.erase x).erase y))
      rw [erase_insert hv0B2] at e3
      have hmono : (nbr G w ((B.erase x).erase y)).card ≤
          (nbr (quot G (contractTo H v0)) w ((B.erase x).erase y)).card := by
        apply card_le_card
        intro z hz
        rw [mem_nbr] at hz ⊢
        refine ⟨hz.1, ?_⟩
        have hzH : z ∉ H := by
          have hzx := ne_of_mem_erase (mem_of_mem_erase hz.1)
          have hzy := ne_of_mem_erase hz.1
          have hzB := mem_of_mem_erase (mem_of_mem_erase hz.1)
          have hzv0 : z ≠ v0 := fun e => hv0B (e ▸ hzB)
          simp only [H, mem_insert, mem_singleton]
          tauto
        exact (contract_adj_out hv0H hwH' hzH).2 hz.2
      have hv0adj : (G.Adj w x ∨ G.Adj w y) → (quot G (contractTo H v0)).Adj w v0 := by
        intro h
        refine ((contract_adj_x hv0H hwH').2 ?_).symm
        rcases h with h | h
        · exact ⟨x, by simp [H], h.symm⟩
        · exact ⟨y, by simp [H], h.symm⟩
      by_cases hx' : G.Adj w x <;> by_cases hy' : G.Adj w y
      · rw [if_pos hx'] at e1; rw [if_pos hy'] at e2; rw [if_pos (hv0adj (Or.inl hx'))] at e3
        rw [if_pos ⟨hx', hy'⟩]; omega
      · rw [if_pos hx'] at e1; rw [if_neg hy'] at e2; rw [if_pos (hv0adj (Or.inl hx'))] at e3
        rw [if_neg (fun h => hy' h.2)]; omega
      · rw [if_neg hx'] at e1; rw [if_pos hy'] at e2; rw [if_pos (hv0adj (Or.inr hy'))] at e3
        rw [if_neg (fun h => hx' h.1)]; omega
      · rw [if_neg hx'] at e1; rw [if_neg hy'] at e2
        rw [if_neg (fun h => hx' h.1)]
        have : (nbr (quot G (contractTo H v0)) w ((B.erase x).erase y)).card ≤
            (nbr (quot G (contractTo H v0)) w (insert v0 ((B.erase x).erase y))).card := by
          rw [e3]; exact Nat.le_add_right _ _
        omega
    have hsum : ∑ w ∈ A, (nbr G w B).card ≤ (nbr G v0 B).card +
        (∑ w ∈ A.erase v0, (nbr (quot G (contractTo H v0)) w (insert v0 ((B.erase x).erase y))).card +
          ((A.erase v0).filter (fun w => G.Adj w x ∧ G.Adj w y)).card) := by
      rw [← add_sum_erase _ _ hv0A]
      apply Nat.add_le_add_left
      calc ∑ w ∈ A.erase v0, (nbr G w B).card
          ≤ ∑ w ∈ A.erase v0,
            ((nbr (quot G (contractTo H v0)) w (insert v0 ((B.erase x).erase y))).card +
              (if G.Adj w x ∧ G.Adj w y then 1 else 0)) := sum_le_sum hper
        _ = _ := by rw [sum_add_distrib, card_filter]
    have hsumR : ∑ w ∈ A, ((nbr G w B).card : ℝ) ≤ (nbr G v0 B).card +
        (∑ w ∈ A.erase v0,
          ((nbr (quot G (contractTo H v0)) w (insert v0 ((B.erase x).erase y))).card : ℝ) +
          (((A.erase v0).filter (fun w => G.Adj w x ∧ G.Adj w y)).card : ℝ)) := by
      exact_mod_cast hsum
    have h2 := npf_sub2 (600 * C₀) t A.card B.card hK0 haR hbR
    rw [← hρ] at h2
    have hKA : 600 * C₀ * t * Real.sqrt (Real.log t) * ((A.card : ℝ) / (2 * ρ)) ≥
        600 * C₀ * t * Real.sqrt (Real.log t) * (1 / 2) := mul_le_mul_of_nonneg_left hA1 hK0
    rw [hs]
    linarith
  -- the contraction
  have hn2 : 2 ≤ (nbr G v0 B).card := by
    have hKB := mul_nonneg hK0 hB1
    have : (1 : ℝ) < (nbr G v0 B).card := by linarith
    have : 1 < (nbr G v0 B).card := by exact_mod_cast this
    omega
  have hdisj : Disjoint (A.erase v0) (nbr G v0 B) :=
    disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (filter_subset _ _) hAB)
  obtain ⟨π, hπ, hπfix, hnon⟩ := exists_contraction G (A.erase v0) (nbr G v0 B) hdisj hn2 s hcommon
  have hπv0 : π v0 = v0 := hπfix v0 (fun h => (mem_erase.1 h).1 rfl)
  have hπX : ∀ x ∈ (nbr G v0 B), π x = x := fun x hx =>
    hπfix x (fun h => Finset.disjoint_left.1 hdisj h hx)
  rcases Nat.eq_zero_or_pos (nonPairs (quot G π) (nbr G v0 B)) with h0 | hpos
  · -- `(nbr G v0 B) ∪ {v₀}` is a clique of the contracted graph
    apply hG
    apply isMinor_of_quot hπ (by omega)
    have hv0X : v0 ∉ (nbr G v0 B) := fun h => hv0B (mem_filter.1 h).1
    refine isMinor_of_clique_finset (insert v0 (nbr G v0 B)) ?_ ?_
    · rw [card_insert_of_notMem hv0X]
      have h' : (t : ℝ) < (nbr G v0 B).card + 2 := by
        have hKB := mul_nonneg hK0 hB1
        linarith
      have h'' : t < (nbr G v0 B).card + 2 := by exact_mod_cast h'
      omega
    · have hv0adj : ∀ x ∈ (nbr G v0 B), (quot G π).Adj v0 x := fun x hx =>
        ⟨fun e => hv0X (e ▸ hx), v0, x, hπv0, hπX x hx, (mem_filter.1 hx).2⟩
      intro u hu v hv huv
      rcases mem_insert.1 hu with rfl | hu <;> rcases mem_insert.1 hv with rfl | hv
      · exact absurd rfl huv
      · exact hv0adj v hv
      · exact (hv0adj u hu).symm
      · exact adj_of_nonPairs_eq_zero h0 hu hv huv
  · -- Lemma 3.1
    have h1 : 1 ≤ ((nbr G v0 B).card : ℝ) * ((nbr G v0 B).card - 1) * Real.exp (-2 * s / (nbr G v0 B).card) := by
      have : (1 : ℝ) ≤ nonPairs (quot G π) (nbr G v0 B) := by exact_mod_cast hpos
      linarith
    have hKB := mul_nonneg hK0 hB1
    have hXR : 600 * C₀ * t * Real.sqrt (Real.log t) * ((B.card : ℝ) / (2 * ρ)) ≤ (nbr G v0 B).card := by
      linarith
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have hK2 : (600 * C₀ * t * Real.sqrt (Real.log t)) ^ 2 =
        (600 * C₀) ^ 2 * ((t : ℝ) ^ 2 * Real.log t) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hsn : (600 * C₀) ^ 2 / 8 * ((t : ℝ) ^ 2 * Real.log t) ≤ s * (nbr G v0 B).card := by
      have hm := mul_le_mul_of_nonneg_left hXR hs0
      have e : s * (600 * C₀ * t * Real.sqrt (Real.log t) * ((B.card : ℝ) / (2 * ρ))) =
          (600 * C₀ * t * Real.sqrt (Real.log t)) ^ 2 *
            ((A.card : ℝ) / (2 * ρ) * ((B.card : ℝ) / (2 * ρ))) / 2 := by rw [hs]; ring
      rw [hA1B1, hK2] at e
      linarith
    have hs75 : 75 * ((nbr G v0 B).card : ℝ) ≤ s := by
      have hKA : 600 * C₀ * t * Real.sqrt (Real.log t) * ((A.card : ℝ) / (2 * ρ)) ≥
          600 * C₀ * t * Real.sqrt (Real.log t) * (1 / 2) := mul_le_mul_of_nonneg_left hA1 hK0
      rw [hs]
      nlinarith
    obtain ⟨h9, h6⟩ := final_arith t (nbr G v0 B).card ht s (600 * C₀) (by linarith) hsn hs75 h1
    apply hG
    apply isMinor_of_quot hπ (by omega)
    exact lemma31 (quot G π) (nbr G v0 B) t (by omega) h9 (Real.exp (-2 * s / (nbr G v0 B).card))
      (Real.exp_pos _).le (by linarith) h6

/-- The bipartite density bound, by induction on `|A| + |B|`. -/
theorem np_bound (C₀ : ℝ) (hC₀ : 2 ≤ C₀) (hKT : ∀ t : ℕ, 3 ≤ t → ∀ (W : Type u) [Fintype W]
      (G : SimpleGraph W), ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      (G.edgeFinset.card : ℝ) ≤ C₀ * t * Real.sqrt (Real.log t) * Fintype.card W)
    (t : ℕ) (ht : 3 ≤ t) (N : ℕ) : ∀ (G : SimpleGraph V), ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      ∀ A B : Finset V, Disjoint A B → A.card + B.card = N →
      ∑ w ∈ A, ((nbr G w B).card : ℝ) ≤ npf (600 * C₀) t A.card B.card := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G hG A B hAB hN
    have IH : ∀ (G' : SimpleGraph V), ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G' →
        ∀ A' B' : Finset V, Disjoint A' B' → A'.card + B'.card < A.card + B.card →
        ∑ w ∈ A', ((nbr G' w B').card : ℝ) ≤ npf (600 * C₀) t A'.card B'.card :=
      fun G' hG' A' B' hd hlt => ih _ (hN ▸ hlt) G' hG' A' B' hd rfl
    by_cases hba : B.card ≤ A.card
    · exact np_step C₀ hC₀ hKT t ht G hG A B hAB hba IH
    · have h := np_step C₀ hC₀ hKT t ht G hG B A hAB.symm (by omega)
        (fun G' hG' A' B' hd hlt => IH G' hG' A' B' hd (by omega))
      have hdc : ∑ w ∈ A, ((nbr G w B).card : ℝ) = ∑ w ∈ B, ((nbr G w A).card : ℝ) := by
        exact_mod_cast double_count (K := G) A B
      rw [hdc, npf_symm]
      exact h

/-- **Norin–Postle, Theorem 3.2** (Delcourt–Postle, Theorem 4.1): the unbalanced bipartite
density theorem holds with some constant. -/
theorem np_bipartite : ∃ C₁ : ℝ, NPBipartite.{u} C₁ := by
  obtain ⟨C₀, hC₀, hKT⟩ := kt_density.{u}
  refine ⟨600 * C₀, ?_⟩
  intro t ht V _ _ G _ hG A B hAB
  have h := np_bound C₀ hC₀ hKT t ht (A.card + B.card) G hG A B hAB rfl
  unfold npf at h
  convert h using 1
  rw [← Nat.cast_sum]
  congr 1
  convert card_interedges_eq G A B

end DelcourtPostle
