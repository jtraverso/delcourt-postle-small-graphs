/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.Contract

/-!
# Collections of contracted sets (proof of Theorem 2.3 of Delcourt–Postle)

A collection of pairwise disjoint connected sets `H₁, …, H_m` of `G`, each of size `L`, together
with the graph `G'` obtained by contracting each `Hᵢ` to a vertex `xᵢ`, is encoded by a map
`π : V → V` (`π v = xᵢ` for `v ∈ Hᵢ`, `π v = v` otherwise): `G' = quot G π`. `Valid G L D π` also
records the condition `e(G) - e(G') ≤ D (v(G) - v(G'))` of the proof (`D = d/10`), with
`v(G') = |π(V)|`. `Xs L π` is the set of the `xᵢ`, `Us π` the set of uncontracted vertices.

`Valid.extend`: contracting one more connected set `H ⊆ Us π` of size `L` whose contraction loses
at most `D (L - 1)` edges gives a valid collection with one more set.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

variable {V : Type*} [Fintype V]

structure Valid (G : SimpleGraph V) (L D : ℕ) (π : V → V) : Prop where
  idem : ∀ v, π (π v) = π v
  fib : FibresConnected G π
  size : ∀ v, π v = v → (fibre π v).card = 1 ∨ (fibre π v).card = L
  edges : G.edgeFinset.card ≤
    (quot G π).edgeFinset.card + D * (Fintype.card V - (univ.image π).card)

/-- The contracted vertices. -/
noncomputable def Xs (L : ℕ) (π : V → V) : Finset V :=
  univ.filter (fun v => π v = v ∧ (fibre π v).card = L)

/-- The uncontracted vertices. -/
noncomputable def Us (π : V → V) : Finset V :=
  univ.filter (fun v => π v = v ∧ (fibre π v).card = 1)

variable {G : SimpleGraph V} {L D : ℕ} {π : V → V}

theorem mem_fibre {u v : V} : v ∈ fibre π u ↔ π v = π u := by simp [fibre]

theorem mem_image_iff (hπ : ∀ v, π (π v) = π v) {v : V} : v ∈ univ.image π ↔ π v = v := by
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩; exact hπ w
  · intro h; exact ⟨v, h⟩

theorem eq_of_mem_Us {u w : V} (hu : u ∈ Us π) (h : π w = u) : w = u := by
  simp only [Us, mem_filter, mem_univ, true_and] at hu
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨a, ha⟩ := card_eq_one.1 hu2
  have hw : w ∈ fibre π u := by rw [mem_fibre, h, hu1]
  have huu : u ∈ fibre π u := by rw [mem_fibre]
  rw [ha] at hw huu
  rw [mem_singleton.1 hw, mem_singleton.1 huu]

theorem fixed_of_mem_Us {u : V} (hu : u ∈ Us π) : π u = u := by
  simp only [Us, mem_filter, mem_univ, true_and] at hu; exact hu.1

theorem quot_adj_Us {u w : V} (hu : u ∈ Us π) (hw : w ∈ Us π) :
    (quot G π).Adj u w ↔ G.Adj u w := by
  rw [quot_adj]
  constructor
  · rintro ⟨-, a, b, ha, hb, h⟩
    rw [eq_of_mem_Us hu ha, eq_of_mem_Us hw hb] at h; exact h
  · intro h
    exact ⟨h.ne, u, w, fixed_of_mem_Us hu, fixed_of_mem_Us hw, h⟩

theorem disjoint_Xs_Us (hL : 2 ≤ L) : Disjoint (Xs L π) (Us π) := by
  refine disjoint_left.2 fun v hX hU => ?_
  simp only [Xs, Us, mem_filter, mem_univ, true_and] at hX hU
  omega

theorem image_eq (hv : Valid G L D π) : univ.image π = Xs L π ∪ Us π := by
  ext v
  rw [mem_image_iff hv.idem, mem_union]
  simp only [Xs, Us, mem_filter, mem_univ, true_and]
  constructor
  · intro h; rcases hv.size v h with h1 | h1
    · exact Or.inr ⟨h, h1⟩
    · exact Or.inl ⟨h, h1⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h

theorem card_univ_eq (hv : Valid G L D π) (hL : 2 ≤ L) :
    Fintype.card V = (Us π).card + L * (Xs L π).card := by
  rw [← card_univ, card_eq_sum_card_image π univ, image_eq hv,
    sum_union (disjoint_Xs_Us hL).symm.symm]
  have h1 : ∀ y ∈ Xs L π, (univ.filter (fun a => π a = y)).card = L := by
    intro y hy
    simp only [Xs, mem_filter, mem_univ, true_and] at hy
    rw [← hy.2]; congr 1; ext a; simp [fibre, hy.1]
  have h2 : ∀ y ∈ Us π, (univ.filter (fun a => π a = y)).card = 1 := by
    intro y hy
    simp only [Us, mem_filter, mem_univ, true_and] at hy
    rw [← hy.2]; congr 1; ext a; simp [fibre, hy.1]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  ring

theorem card_image_eq (hv : Valid G L D π) (hL : 2 ≤ L) :
    (univ.image π).card = (Us π).card + (Xs L π).card := by
  rw [image_eq hv, card_union_of_disjoint (disjoint_Xs_Us hL)]; ring

/-- The trivial collection. -/
theorem quot_id (G : SimpleGraph V) : quot G id = G := by
  ext a b
  simp only [quot_adj, id]
  constructor
  · rintro ⟨-, a', b', rfl, rfl, h⟩; exact h
  · intro h; exact ⟨h.ne, a, b, rfl, rfl, h⟩

theorem valid_id (G : SimpleGraph V) (L D : ℕ) : Valid G L D id := by
  have hf : ∀ u, fibre (id : V → V) u = {u} := fun u => by ext v; simp [fibre]
  refine ⟨fun v => rfl, fun u w h => ?_, fun v _ => Or.inl (by rw [hf]; simp), ?_⟩
  · simp only [id] at h; subst h; exact ReflTransGen.refl
  · rw [quot_id]; exact Nat.le_add_right _ _

theorem mem_Us_of_mem_image {u : V} (hv : Valid G L D π) (hL : 2 ≤ L) (hu : π u = u)
    (hX : u ∉ Xs L π) : u ∈ Us π := by
  have := (image_eq hv) ▸ (mem_image_iff hv.idem).2 hu
  rcases mem_union.1 this with h | h
  · exact absurd h hX
  · exact h

section Extend

variable {H : Finset V} {x : V}

theorem pi_mem_iff (hHU : H ⊆ Us π) (v : V) : π v ∈ H ↔ v ∈ H := by
  constructor
  · intro h
    have e : v = π v := eq_of_mem_Us (hHU h) rfl
    rw [e]; exact h
  · intro h; rw [fixed_of_mem_Us (hHU h)]; exact h

theorem ext_eq (hHU : H ⊆ Us π) (v : V) :
    contractTo H x (π v) = if v ∈ H then x else π v := by
  unfold contractTo; simp [pi_mem_iff hHU]

theorem symm_reach {B : Finset V} {a b : V} (h : ReflTransGen (InAdj G B) a b) :
    ReflTransGen (InAdj G B) b a :=
  by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

theorem fibre_ext_in (hHU : H ⊆ Us π) (hx : x ∈ H) {u : V} (hu : u ∈ H) :
    fibre (fun v => contractTo H x (π v)) u = H := by
  ext v
  simp only [fibre, mem_filter, mem_univ, true_and, ext_eq hHU, hu, ite_true]
  constructor
  · intro h
    by_contra hv
    simp only [hv, ite_false] at h
    exact hv (eq_of_mem_Us (hHU hx) h ▸ hx)
  · intro hv; simp [hv]

theorem fibre_ext_out (hHU : H ⊆ Us π) (hx : x ∈ H) {u : V} (hu : u ∉ H) :
    fibre (fun v => contractTo H x (π v)) u = fibre π u := by
  ext v
  simp only [fibre, mem_filter, mem_univ, true_and, ext_eq hHU, hu, ite_false]
  by_cases hv : v ∈ H
  · simp only [hv, ite_true]
    constructor
    · intro h; exact absurd (eq_of_mem_Us (hHU hx) h.symm ▸ hx) hu
    · intro h
      rw [← pi_mem_iff hHU] at hv hu
      exact absurd (h ▸ hv) hu
  · simp [hv]

theorem Valid.extend (hv : Valid G L D π) (hL : 2 ≤ L) (hHU : H ⊆ Us π) (hx : x ∈ H)
    (hcard : H.card = L) (hconn : ∀ u ∈ H, ReflTransGen (InAdj G H) x u)
    (hloss : (quot G π).edgeFinset.card ≤
      (quot (quot G π) (contractTo H x)).edgeFinset.card + D * (L - 1)) :
    Valid G L D (fun v => contractTo H x (π v)) ∧
      Xs L (fun v => contractTo H x (π v)) = insert x (Xs L π) ∧ x ∉ Xs L π := by
  set π' : V → V := fun v => contractTo H x (π v) with hπ'
  have hπ'eq : ∀ v, π' v = if v ∈ H then x else π v := ext_eq hHU
  have hxX : x ∉ Xs L π := fun h =>
    disjoint_left.1 (disjoint_Xs_Us hL) h (hHU hx)
  have hfixed : ∀ w, π' w = w ↔ w = x ∨ (w ∉ H ∧ π w = w) := by
    intro w
    rw [hπ'eq]
    by_cases hw : w ∈ H
    · simp only [hw, ite_true, not_true_eq_false, false_and, or_false]; exact eq_comm
    · simp only [hw, ite_false, not_false_eq_true, true_and]
      constructor
      · exact Or.inr
      · rintro (rfl | h); exact absurd hx hw; exact h
  refine ⟨⟨fun v => ?_, fun u w huw => ?_, fun w hw => ?_, ?_⟩, ?_, hxX⟩
  · rw [hπ'eq v]
    by_cases h : v ∈ H
    · simp only [h, ite_true]; rw [hπ'eq]; simp [hx]
    · simp only [h, ite_false]
      rw [hπ'eq]
      have : π v ∉ H := (pi_mem_iff hHU v).not.2 h
      simp [this, hv.idem]
  · by_cases hu : u ∈ H
    · rw [fibre_ext_in hHU hx hu]
      have hw : w ∈ H := by
        have : w ∈ fibre π' u := by rw [mem_fibre]; exact huw.symm
        rwa [fibre_ext_in hHU hx hu] at this
      exact (symm_reach (hconn u hu)).trans (hconn w hw)
    · rw [fibre_ext_out hHU hx hu]
      have hw : w ∉ H := by
        intro hw
        have : w ∈ fibre π' u := by rw [mem_fibre]; exact huw.symm
        rw [fibre_ext_out hHU hx hu, mem_fibre] at this
        rw [← pi_mem_iff hHU, this, pi_mem_iff hHU] at hw
        exact hu hw
      rw [hπ'eq, hπ'eq] at huw
      simp only [hu, hw, ite_false] at huw
      exact hv.fib u w huw
  · rcases (hfixed w).1 hw with rfl | ⟨hwH, hpw⟩
    · right; rw [fibre_ext_in hHU hx hx, hcard]
    · rw [fibre_ext_out hHU hx hwH]; exact hv.size w hpw
  · -- edge condition
    have hq : quot G π' = quot (quot G π) (contractTo H x) := by
      rw [quot_quot]; rfl
    rw [hq]
    have himg : univ.image π' = insert x (univ.image π \ H) := by
      ext w
      rw [mem_image_iff (fun v => by
        rw [hπ'eq v]
        by_cases h : v ∈ H
        · simp only [h, ite_true]; rw [hπ'eq]; simp [hx]
        · simp only [h, ite_false]
          rw [hπ'eq]
          have : π v ∉ H := (pi_mem_iff hHU v).not.2 h
          simp [this, hv.idem]), hfixed, mem_insert, mem_sdiff, mem_image_iff hv.idem]
      tauto
    have hHimg : H ⊆ univ.image π := fun h hh =>
      (mem_image_iff hv.idem).2 (fixed_of_mem_Us (hHU hh))
    have hcimg : (univ.image π').card + (L - 1) = (univ.image π).card := by
      rw [himg, card_insert_of_notMem (by simp [hx]), card_sdiff_of_subset hHimg, hcard]
      have := card_le_card hHimg; rw [hcard] at this; omega
    have hle : (univ.image π).card ≤ Fintype.card V := by
      rw [← card_univ]; exact card_le_card (subset_univ _)
    have e1 := hv.edges
    have e2 : D * (Fintype.card V - (univ.image π').card) =
        D * (Fintype.card V - (univ.image π).card) + D * (L - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [e2]; omega
  · ext w
    simp only [Xs, mem_filter, mem_univ, true_and, mem_insert]
    rw [hfixed]
    constructor
    · rintro ⟨rfl | ⟨hwH, hpw⟩, hc⟩
      · exact Or.inl rfl
      · rw [fibre_ext_out hHU hx hwH] at hc; exact Or.inr ⟨hpw, hc⟩
    · rintro (rfl | ⟨hpw, hc⟩)
      · exact ⟨Or.inl rfl, by rw [fibre_ext_in hHU hx hx, hcard]⟩
      · have hwH : w ∉ H := fun h => disjoint_left.1 (disjoint_Xs_Us hL)
          (by simp [Xs, hpw, hc] : w ∈ Xs L π) (hHU h)
        exact ⟨Or.inr ⟨hwH, hpw⟩, by rw [fibre_ext_out hHU hx hwH]; exact hc⟩

end Extend

/-- Contraction does not create edges. -/
theorem edges_quot_le (G : SimpleGraph V) (π : V → V) :
    (quot G π).edgeFinset.card ≤ G.edgeFinset.card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := Sym2.map π) (s := G.edgeFinset))
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    obtain ⟨-, a', b', ha, hb, h⟩ := he
    exact mem_image.2 ⟨s(a', b'), by rw [mem_edgeFinset]; exact h, by simp [ha, hb]⟩

/-- Neighbours in `quot G π` lie in the image of `π`. -/
theorem mem_XU_of_adj (hv : Valid G L D π) {a b : V} (h : (quot G π).Adj a b) :
    b ∈ Xs L π ∪ Us π := by
  obtain ⟨c, hc⟩ := quot_mem_range h.symm
  rw [← image_eq hv, mem_image_iff hv.idem, ← hc, hv.idem]


end DelcourtPostle
