/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import CliqueMinorsLib.Minors
public import DelcourtPostle.LittleLemma
public import DelcourtPostle.DuchetMeyniel

/-!
# Contractions as quotient graphs

For `π : V → V`, `quot G π` is the graph on `V` in which `a ≠ b` are adjacent when some edge of
`G` joins the fibres `π⁻¹ a` and `π⁻¹ b`. Contracting disjoint connected sets is `quot G π` for a
`π` sending each set to one of its vertices.

* `quot_quot`: `quot (quot G π) f = quot G (f ∘ π)`.
* `isMinor_of_quot`: if the fibres of `π` are connected in `G`, clique minors of `quot G π` lift
  to `G`.
* `contractTo H x` sends `H` to `x`; `twice_edges_contract` is the exact edge count of
  `quot K (contractTo H x)`, with consequences `card_le_contract` (Delcourt–Postle's
  `|R'| ≥ ∑ |N(v) ∩ S'| - 2 (e(G') - e(G''))`) and `loss_pair` (contracting an edge `xv` loses
  `1 + |N(x) ∩ N(v)|` edges).
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

variable {V : Type*}

/-- The quotient graph of `G` by `π`. -/
def quot (G : SimpleGraph V) (π : V → V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ a' b', π a' = a ∧ π b' = b ∧ G.Adj a' b'
  symm := ⟨fun _ _ ⟨h, a', b', ha, hb, hab⟩ => ⟨h.symm, b', a', hb, ha, hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem quot_adj {G : SimpleGraph V} {π : V → V} {a b : V} :
    (quot G π).Adj a b ↔ a ≠ b ∧ ∃ a' b', π a' = a ∧ π b' = b ∧ G.Adj a' b' := Iff.rfl

theorem quot_quot (G : SimpleGraph V) (π f : V → V) : quot (quot G π) f = quot G (f ∘ π) := by
  ext a b
  simp only [quot_adj, Function.comp]
  constructor
  · rintro ⟨hab, a'', b'', ha, hb, -, a', b', ha', hb', h⟩
    exact ⟨hab, a', b', by rw [ha', ha], by rw [hb', hb], h⟩
  · rintro ⟨hab, a', b', ha, hb, h⟩
    refine ⟨hab, π a', π b', ha, hb, fun he => hab ?_, a', b', rfl, rfl, h⟩
    rw [← ha, ← hb, he]

theorem quot_mem_range {G : SimpleGraph V} {π : V → V} {a b : V} (h : (quot G π).Adj a b) :
    ∃ a', π a' = a := by
  obtain ⟨-, a', -, ha, -⟩ := h; exact ⟨a', ha⟩

section Lift

variable [Fintype V]

/-- The fibre of `π` through `u`. -/
noncomputable def fibre (π : V → V) (u : V) : Finset V := univ.filter (fun v => π v = π u)

/-- Fibres of `π` connected in `G`. -/
def FibresConnected (G : SimpleGraph V) (π : V → V) : Prop :=
  ∀ u w, π u = π w → ReflTransGen (InAdj G (fibre π u)) u w

theorem isMinor_of_quot {G : SimpleGraph V} {π : V → V} (hπ : FibresConnected G π) {r : ℕ}
    (hr : 2 ≤ r) (h : IsMinor (⊤ : SimpleGraph (Fin r)) (quot G π)) :
    IsMinor (⊤ : SimpleGraph (Fin r)) G := by
  obtain ⟨M⟩ := h
  let P : Fin r → Finset V := fun i => univ.filter (fun v => π v ∈ M.branch i)
  have hlift : ∀ i, ∀ b ∈ M.branch i, ∃ a, π a = b := fun i b hb => by
    obtain ⟨c, hc⟩ := M.exists_adj hr i hb
    exact quot_mem_range hc
  have hfibP : ∀ i a, π a ∈ M.branch i → fibre π a ⊆ P i := fun i a ha v hv => by
    simp only [fibre, mem_filter, mem_univ, true_and] at hv
    simp only [P, mem_filter, mem_univ, true_and]; rw [hv]; exact ha
  refine ⟨⟨P, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩⟩
  · obtain ⟨b, hb⟩ := M.branch_nonempty i
    obtain ⟨a, rfl⟩ := hlift i b hb
    exact ⟨a, by simp [P, hb]⟩
  · obtain ⟨b, hb⟩ := M.branch_nonempty i
    obtain ⟨a, rfl⟩ := hlift i _ hb
    have haP : a ∈ P i := by simp [P, hb]
    apply induce_connected_of_root G (P i) a haP
    have key : ∀ c, ReflTransGen (InAdj (quot G π) (M.branch i)) (π a) c →
        ∀ w, π w = c → ReflTransGen (InAdj G (P i)) a w := by
      intro c hc
      induction hc with
      | refl =>
        intro w hw
        exact reach_mono (hfibP i a hb) (hπ a w hw.symm)
      | @tail c c' _ hcc' ih =>
        intro w hw
        obtain ⟨hc, hc', -, x, y, hx, hy, hxy⟩ := hcc'
        have hxP : x ∈ P i := by simp [P, hx, hc]
        have hyP : y ∈ P i := by simp [P, hy, hc']
        exact ((ih x hx).tail ⟨hxP, hyP, hxy⟩).trans
          (reach_mono (hfibP i y (by rw [hy]; exact hc')) (hπ y w (by rw [hy, hw])))
    intro w hw
    have hw' : π w ∈ M.branch i := by simpa [P] using hw
    exact key (π w) (reflTransGen_of_connected (M.branch_connected i) hb hw') w rfl
  · exact disjoint_left.2 fun v hvi hvj => by
      simp only [P, mem_filter, mem_univ, true_and] at hvi hvj
      exact disjoint_left.1 (M.branch_disjoint i j hij) hvi hvj
  · obtain ⟨u, hu, v, hv, -, a, b, ha, hb, hab⟩ := M.branch_adjacent i j hij
    exact ⟨a, by simp [P, ha, hu], b, by simp [P, hb, hv], hab⟩

end Lift

/-- `contractTo H x` sends every vertex of `H` to `x` and fixes the others. -/
noncomputable def contractTo (H : Finset V) (x : V) (v : V) : V := if v ∈ H then x else v

theorem contractTo_eq_iff {H : Finset V} {x a v : V} :
    contractTo H x v = a ↔ (v ∈ H ∧ a = x) ∨ (v ∉ H ∧ v = a) := by
  unfold contractTo
  split_ifs with hv
  · constructor
    · intro h; exact Or.inl ⟨hv, h.symm⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩); exact h.symm; exact absurd hv h
  · constructor
    · intro h; exact Or.inr ⟨hv, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩); exact absurd h hv; exact h

theorem contractTo_of_mem {H : Finset V} {x v : V} (hv : v ∈ H) : contractTo H x v = x := by
  unfold contractTo; simp [hv]

theorem contractTo_of_notMem {H : Finset V} {x v : V} (hv : v ∉ H) : contractTo H x v = v := by
  unfold contractTo; simp [hv]

theorem mem_nbr {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} {A : Finset V} :
    w ∈ nbr G v A ↔ w ∈ A ∧ G.Adj v w := mem_filter

section Count

variable [Fintype V] {K : SimpleGraph V} {H : Finset V} {x : V}

theorem contract_adj_out (hx : x ∈ H) {a b : V} (ha : a ∉ H) (hb : b ∉ H) :
    (quot K (contractTo H x)).Adj a b ↔ K.Adj a b := by
  rw [quot_adj]
  constructor
  · rintro ⟨-, a', b', h1, h2, h⟩
    rw [contractTo_eq_iff] at h1 h2
    rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hx ha
    rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hx hb
    exact h
  · intro h
    exact ⟨h.ne, a, b, contractTo_of_notMem ha, contractTo_of_notMem hb, h⟩

theorem contract_adj_x (hx : x ∈ H) {b : V} (hb : b ∉ H) :
    (quot K (contractTo H x)).Adj x b ↔ ∃ h ∈ H, K.Adj h b := by
  rw [quot_adj]
  constructor
  · rintro ⟨-, a', b', h1, h2, h⟩
    rw [contractTo_eq_iff] at h1 h2
    rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hx hb
    rcases h1 with ⟨ha', -⟩ | ⟨-, hax⟩
    · exact ⟨a', ha', h⟩
    · exact ⟨a', hax ▸ hx, h⟩
  · rintro ⟨h, hh, hhb⟩
    exact ⟨fun e => hb (e ▸ hx), h, b, contractTo_of_mem hh, contractTo_of_notMem hb, hhb⟩

theorem contract_not_adj_inner (hx : x ∈ H) {a b : V} (ha : a ∈ H) (hax : a ≠ x) :
    ¬ (quot K (contractTo H x)).Adj a b := by
  rintro ⟨-, a', b', h1, -, -⟩
  rw [contractTo_eq_iff] at h1
  rcases h1 with ⟨-, h⟩ | ⟨h1, rfl⟩
  · exact hax h
  · exact h1 ha

theorem contract_not_adj_mem (hx : x ∈ H) {b : V} (hb : b ∈ H) :
    ¬ (quot K (contractTo H x)).Adj x b := by
  intro h
  by_cases hbx : b = x
  · subst hbx; exact h.ne rfl
  · exact contract_not_adj_inner hx hb hbx h.symm

/-- Indicator that `w` has a neighbour in `H`. -/
noncomputable def hasNbr (K : SimpleGraph V) (H : Finset V) (w : V) : ℕ :=
  if 0 < (nbr K w H).card then 1 else 0

theorem hasNbr_le (w : V) : hasNbr K H w ≤ (nbr K w H).card := by
  unfold hasNbr; split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem pos_iff_exists {w : V} : 0 < (nbr K w H).card ↔ ∃ h ∈ H, K.Adj h w := by
  rw [card_pos]
  constructor
  · rintro ⟨h, hh⟩; rw [mem_nbr] at hh; exact ⟨h, hh.1, hh.2.symm⟩
  · rintro ⟨h, hh, hhw⟩; exact ⟨h, mem_nbr.2 ⟨hh, hhw.symm⟩⟩

theorem degree_eq_nbr_univ (G : SimpleGraph V) (v : V) : G.degree v = (nbr G v univ).card := by
  rw [← card_neighborFinset_eq_degree]; congr 1; ext u
  rw [mem_neighborFinset, mem_nbr]; simp

/-- The neighbours of `x` in `W` after contracting `H` to `x`. -/
theorem nbr_contract_x (hx : x ∈ H) (W : Finset V) :
    nbr (quot K (contractTo H x)) x W = (W \ H).filter (fun w => 0 < (nbr K w H).card) := by
  ext b
  rw [mem_nbr, mem_filter, mem_sdiff]
  by_cases hb : b ∈ H
  · simp only [hb, not_true_eq_false, and_false, false_and, iff_false, not_and]
    exact fun _ => contract_not_adj_mem hx hb
  · rw [contract_adj_x hx hb, pos_iff_exists]
    simp [hb]

theorem degree_contract_x (hx : x ∈ H) :
    (quot K (contractTo H x)).degree x = ∑ w ∈ Hᶜ, hasNbr K H w := by
  rw [degree_eq_nbr_univ, nbr_contract_x hx, card_filter, ← compl_eq_univ_sdiff]
  rfl

theorem degree_contract_out (hx : x ∈ H) {w : V} (hw : w ∉ H) :
    (quot K (contractTo H x)).degree w = (nbr K w Hᶜ).card + hasNbr K H w := by
  rw [degree_eq_nbr_univ]
  have hsplit : nbr (quot K (contractTo H x)) w univ =
      nbr K w Hᶜ ∪ (if 0 < (nbr K w H).card then {x} else ∅) := by
    ext b
    rw [mem_nbr, mem_union, mem_nbr, mem_compl]
    simp only [mem_univ, true_and]
    by_cases hb : b ∈ H
    · by_cases hbx : b = x
      · subst hbx
        rw [(quot K _).adj_comm, contract_adj_x hx hw, ← pos_iff_exists]
        split_ifs with hne <;> simp [hb, hne]
      · rw [(quot K _).adj_comm]
        simp only [contract_not_adj_inner hx hb hbx, false_iff, hb, not_true_eq_false,
          false_and, false_or]
        split_ifs <;> simp [hbx]
    · rw [contract_adj_out hx hw hb]
      have : b ≠ x := fun e => hb (e ▸ hx)
      split_ifs <;> simp [hb, this]
  rw [hsplit, card_union_of_disjoint]
  · unfold hasNbr; split_ifs <;> simp
  · split_ifs
    · rw [disjoint_singleton_right, mem_nbr, mem_compl]; simp [hx]
    · exact disjoint_empty_right _

theorem degree_contract_inner (hx : x ∈ H) {a : V} (ha : a ∈ H) (hax : a ≠ x) :
    (quot K (contractTo H x)).degree a = 0 := by
  rw [degree_eq_nbr_univ, card_eq_zero, eq_empty_iff_forall_notMem]
  intro b hb
  rw [mem_nbr] at hb
  exact contract_not_adj_inner hx ha hax hb.2

theorem double_count (A B : Finset V) :
    ∑ v ∈ A, (nbr K v B).card = ∑ w ∈ B, (nbr K w A).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) (r := K.Adj)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [show (∑ v ∈ A, (nbr K v B).card) = ∑ a ∈ A, (B.filter (K.Adj a)).card from rfl, this]
  exact sum_congr rfl fun w _ => by
    congr 1; ext a; rw [mem_filter, mem_nbr, K.adj_comm]

/-- Exact edge count of a contraction. -/
theorem twice_edges_contract (hx : x ∈ H) :
    2 * K.edgeFinset.card + 2 * ∑ w ∈ Hᶜ, hasNbr K H w =
      2 * (quot K (contractTo H x)).edgeFinset.card + ∑ v ∈ H, (nbr K v H).card +
        2 * ∑ w ∈ Hᶜ, (nbr K w H).card := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges,
    ← sum_add_sum_compl H, ← sum_add_sum_compl H (fun v => (quot K _).degree v)]
  have h1 : ∑ v ∈ H, (quot K (contractTo H x)).degree v = ∑ w ∈ Hᶜ, hasNbr K H w := by
    rw [← add_sum_erase H _ hx, degree_contract_x hx, sum_eq_zero (fun a ha =>
      degree_contract_inner hx (mem_of_mem_erase ha) (ne_of_mem_erase ha)), add_zero]
  have h2 : ∑ w ∈ Hᶜ, (quot K (contractTo H x)).degree w =
      ∑ w ∈ Hᶜ, (nbr K w Hᶜ).card + ∑ w ∈ Hᶜ, hasNbr K H w := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w hw => degree_contract_out hx (mem_compl.1 hw)
  have h3 : ∑ v ∈ H, K.degree v = ∑ v ∈ H, (nbr K v H).card + ∑ w ∈ Hᶜ, (nbr K w H).card := by
    rw [← double_count (K := K) H Hᶜ, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => (nbr_card_add v H).symm
  have h4 : ∑ w ∈ Hᶜ, K.degree w = ∑ w ∈ Hᶜ, (nbr K w H).card + ∑ w ∈ Hᶜ, (nbr K w Hᶜ).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (nbr_card_add v H).symm
  rw [h1, h2, h3, h4]
  ring

theorem sum_hasNbr_le : ∑ w ∈ Hᶜ, hasNbr K H w ≤ ∑ w ∈ Hᶜ, (nbr K w H).card :=
  sum_le_sum fun w _ => hasNbr_le w

/-- Contraction to one vertex does not create edges. -/
theorem edges_contract_le (hx : x ∈ H) :
    (quot K (contractTo H x)).edgeFinset.card ≤ K.edgeFinset.card := by
  have := twice_edges_contract (K := K) hx
  have := sum_hasNbr_le (K := K) (H := H)
  omega

/-- `∑_{v ∈ H} |N(v) ∩ W| ≤ |N_{G''}(x) ∩ W| + 2 (e(K) - e(K''))` for `H ⊆ W`. -/
theorem card_le_contract (hx : x ∈ H) {W : Finset V} (hHW : H ⊆ W) :
    ∑ v ∈ H, (nbr K v W).card + 2 * (quot K (contractTo H x)).edgeFinset.card ≤
      (nbr (quot K (contractTo H x)) x W).card + 2 * K.edgeFinset.card := by
  have htw := twice_edges_contract (K := K) hx
  have hsplit : ∀ v, (nbr K v W).card = (nbr K v H).card + (nbr K v (W \ H)).card := by
    intro v
    rw [← card_union_of_disjoint]
    · congr 1; ext u
      rw [mem_union, mem_nbr, mem_nbr, mem_nbr, mem_sdiff]
      constructor
      · rintro ⟨hu, h⟩
        by_cases huH : u ∈ H
        · exact Or.inl ⟨huH, h⟩
        · exact Or.inr ⟨⟨hu, huH⟩, h⟩
      · rintro (⟨hu, h⟩ | ⟨⟨hu, -⟩, h⟩)
        · exact ⟨hHW hu, h⟩
        · exact ⟨hu, h⟩
    · exact disjoint_filter_filter disjoint_sdiff
  have hdc : ∑ v ∈ H, (nbr K v (W \ H)).card = ∑ w ∈ W \ H, (nbr K w H).card := double_count _ _
  have hxW : (nbr (quot K (contractTo H x)) x W).card = ∑ w ∈ W \ H, hasNbr K H w := by
    rw [nbr_contract_x hx, card_filter]; rfl
  have hex : ∑ w ∈ W \ H, ((nbr K w H).card - hasNbr K H w) ≤
      ∑ w ∈ Hᶜ, ((nbr K w H).card - hasNbr K H w) :=
    sum_le_sum_of_subset (fun w hw => mem_compl.2 (mem_sdiff.1 hw).2)
  have hex1 : ∑ w ∈ W \ H, ((nbr K w H).card - hasNbr K H w) =
      ∑ w ∈ W \ H, (nbr K w H).card - ∑ w ∈ W \ H, hasNbr K H w :=
    sum_tsub_distrib _ fun w _ => hasNbr_le w
  have hex2 : ∑ w ∈ Hᶜ, ((nbr K w H).card - hasNbr K H w) =
      ∑ w ∈ Hᶜ, (nbr K w H).card - ∑ w ∈ Hᶜ, hasNbr K H w :=
    sum_tsub_distrib _ fun w _ => hasNbr_le w
  have hle1 : ∑ w ∈ W \ H, hasNbr K H w ≤ ∑ w ∈ W \ H, (nbr K w H).card :=
    sum_le_sum fun w _ => hasNbr_le w
  have hle2 := sum_hasNbr_le (K := K) (H := H)
  rw [sum_congr rfl fun v _ => hsplit v, sum_add_distrib, hdc, hxW]
  omega

theorem nbr_pair_card {v w : V} (hne : x ≠ v) :
    (nbr K w {x, v}).card = (if K.Adj w x then 1 else 0) + (if K.Adj w v then 1 else 0) := by
  have : nbr K w {x, v} = (if K.Adj w x then {x} else ∅) ∪ (if K.Adj w v then {v} else ∅) := by
    ext u
    rw [mem_nbr, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · left; simp [h]
      · right; simp [h]
    · rintro (h | h)
      · split_ifs at h with h1
        · rw [mem_singleton.1 h]; exact ⟨Or.inl rfl, h1⟩
        · simp at h
      · split_ifs at h with h1
        · rw [mem_singleton.1 h]; exact ⟨Or.inr rfl, h1⟩
        · simp at h
  rw [this, card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs <;> simp [hne]

/-- Contracting an edge `xv`: at most `1 + |N(x) ∩ N(v)|` edges are lost. -/
theorem loss_pair {v : V} (hxv : K.Adj x v) :
    K.edgeFinset.card ≤
      (quot K (contractTo {x, v} x)).edgeFinset.card + 1 + (nbr K v (nbr K x univ)).card := by
  have hx : x ∈ ({x, v} : Finset V) := mem_insert_self _ _
  have htw := twice_edges_contract (K := K) hx
  have hne : x ≠ v := hxv.ne
  have hin : ∑ u ∈ ({x, v} : Finset V), (nbr K u {x, v}).card = 2 := by
    rw [sum_pair hne, nbr_pair_card hne, nbr_pair_card hne]
    simp [hxv, hxv.symm]
  have hex : ∑ w ∈ ({x, v} : Finset V)ᶜ, (nbr K w {x, v}).card ≤
      ∑ w ∈ ({x, v} : Finset V)ᶜ, hasNbr K {x, v} w + (nbr K v (nbr K x univ)).card := by
    have hpt : ∀ w ∈ ({x, v} : Finset V)ᶜ, (nbr K w {x, v}).card ≤
        hasNbr K {x, v} w + if K.Adj w x ∧ K.Adj w v then 1 else 0 := by
      intro w _
      have hc := nbr_pair_card (K := K) (w := w) hne
      unfold hasNbr
      rw [hc]
      by_cases h1 : K.Adj w x <;> by_cases h2 : K.Adj w v <;> simp [h1, h2]
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib]
    gcongr
    rw [sum_boole, Nat.cast_id]
    apply card_le_card
    intro w hw
    rw [mem_filter] at hw
    rw [mem_nbr, mem_nbr]
    exact ⟨⟨mem_univ _, hw.2.1.symm⟩, hw.2.2.symm⟩
  rw [hin] at htw
  omega

end Count

end DelcourtPostle
