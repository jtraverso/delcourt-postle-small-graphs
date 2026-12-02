/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import CliqueMinorsLib.Minors

/-!
# The Duchet–Meyniel bound on the Hall ratio of `K_t`-minor-free graphs

Duchet and Meyniel (1982): if `G` has no `K_t` minor (`t ≥ 2`), then every set `S` of vertices
contains an independent set `I` with `|S| ≤ (2t - 3) |I|`. In the notation of Delcourt–Postle
(Theorem 3.3), the Hall ratio of a `K_t`-minor-free graph is at most `2t - 3 ≤ 2(t - 1)`.

Proof (classical): in a component `C` of `G[S]` grow greedily an independent set `I` together with
a connected set `T ⊇ I` with `|T| ≤ 2|I| - 1` until `I` dominates `C`. Contracting `T` shows that
`C \ T` has no `K_{t-1}` minor; induct on `t` and on `|S|`.
-/

@[expose] public section

open SimpleGraph Relation CliqueMinors

namespace DelcourtPostle

variable {V : Type*} {G : SimpleGraph V}

/-- `G` has a `K_r` model all of whose branch sets lie inside `S`. -/
def HasModelIn (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Prop :=
  ∃ M : MinorModel G (⊤ : SimpleGraph (Fin r)), ∀ i, M.branch i ⊆ S

theorem HasModelIn.mono {S S' : Finset V} {r : ℕ} (h : HasModelIn G S r) (hS : S ⊆ S') :
    HasModelIn G S' r := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun i => (hM i).trans hS⟩

theorem HasModelIn.isMinor {S : Finset V} {r : ℕ} (h : HasModelIn G S r) :
    IsMinor (⊤ : SimpleGraph (Fin r)) G := by
  obtain ⟨M, -⟩ := h
  exact ⟨M⟩

theorem reach_mono {B B' : Finset V} (hB : B ⊆ B') {a b : V}
    (h : ReflTransGen (InAdj G B) a b) : ReflTransGen (InAdj G B') a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail ⟨hB hxy.1, hB hxy.2.1, hxy.2.2⟩

/-- Along a chain from a point satisfying `P` to one that does not, some step leaves `P`. -/
theorem exists_cross {α : Type*} {R : α → α → Prop} {P : α → Prop} {a b : α}
    (h : ReflTransGen R a b) (ha : P a) (hb : ¬ P b) : ∃ y x, R y x ∧ P y ∧ ¬ P x := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : P c
    · exact ⟨c, d, hcd, hc, hb⟩
    · exact ih hc

/-- A `K_2` model inside `S` from an edge inside `S`. -/
theorem hasModelIn_two {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    HasModelIn G S 2 := by
  classical
  let f : Fin 2 → V := ![u, v]
  have hf : ∀ i j : Fin 2, i ≠ j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, huv.symm]
  refine ⟨⟨fun i => {f i}, fun i => Finset.singleton_nonempty _,
    fun i => singleton_connected G (f i), fun i j hij => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · rw [Finset.disjoint_singleton]; exact (hf i j hij).ne
  · exact ⟨f i, Finset.mem_singleton_self _, f j, Finset.mem_singleton_self _,
      hf i j (by simpa using hij)⟩
  · intro x hx
    rw [Finset.mem_singleton.1 hx]
    fin_cases i <;> simp [f, hu, hv]

/-- Adding one more connected branch set `T`, adjacent to every branch set, to a `K_r` model. -/
theorem MinorModel.extend {r : ℕ} (M : MinorModel G (⊤ : SimpleGraph (Fin r))) (T : Finset V)
    (hT : T.Nonempty) (hTc : (G.induce (T : Set V)).Connected)
    (hdisj : ∀ i, Disjoint (M.branch i) T)
    (hadj : ∀ i, ∃ b ∈ M.branch i, ∃ x ∈ T, G.Adj b x) :
    ∃ M' : MinorModel G (⊤ : SimpleGraph (Fin (r + 1))),
      ∀ i, M'.branch i = T ∨ ∃ j, M'.branch i = M.branch j := by
  let B : Fin (r + 1) → Finset V := Fin.lastCases T M.branch
  have hBl : B (Fin.last r) = T := Fin.lastCases_last
  have hBc : ∀ i, B i.castSucc = M.branch i := fun i => Fin.lastCases_castSucc i
  refine ⟨⟨B, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [hBl]; exact hT
    | cast i => rw [hBc]; exact M.branch_nonempty i
  · induction i using Fin.lastCases with
    | last => rw [hBl]; exact hTc
    | cast i => rw [hBc]; exact M.branch_connected i
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => rw [hBl, hBc]; exact (hdisj j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [hBl, hBc]; exact hdisj i
      | cast j =>
        rw [hBc, hBc]
        exact M.branch_disjoint i j (fun h => hij (by rw [h]))
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (by simp)
      | cast j =>
        obtain ⟨b, hb, x, hx, hbx⟩ := hadj j
        rw [hBl, hBc]; exact ⟨x, hx, b, hb, hbx.symm⟩
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        obtain ⟨b, hb, x, hx, hbx⟩ := hadj i
        rw [hBl, hBc]; exact ⟨b, hb, x, hx, hbx⟩
      | cast j =>
        rw [hBc, hBc]
        exact M.branch_adjacent i j (by
          have : i.castSucc ≠ j.castSucc := by simpa using hij
          simpa using fun h => this (by rw [h]))
  · induction i using Fin.lastCases with
    | last => exact Or.inl hBl
    | cast i => exact Or.inr ⟨i, hBc i⟩

/-- The greedy step: inside a set `C` connected from `v`, there is an independent set `I ∋ v`
dominating `C` and a connected set `T` with `I ⊆ T ⊆ C` and `|T| + 1 ≤ 2|I|`. -/
theorem greedy [DecidableEq V] (C : Finset V) (v : V) (hv : v ∈ C)
    (hC : ∀ c ∈ C, ReflTransGen (InAdj G C) v c) :
    ∃ I T : Finset V, I ⊆ T ∧ T ⊆ C ∧ G.IsIndepSet (I : Set V) ∧ v ∈ I ∧
      (∀ u ∈ T, ReflTransGen (InAdj G T) v u) ∧ T.card + 1 ≤ 2 * I.card ∧
      ∀ c ∈ C, c ∈ I ∨ ∃ i ∈ I, G.Adj c i := by
  suffices key : ∀ n : ℕ, ∀ I T : Finset V, C.card - I.card ≤ n → I ⊆ T → T ⊆ C →
      G.IsIndepSet (I : Set V) → v ∈ I → (∀ u ∈ T, ReflTransGen (InAdj G T) v u) →
      T.card + 1 ≤ 2 * I.card →
      ∃ I T : Finset V, I ⊆ T ∧ T ⊆ C ∧ G.IsIndepSet (I : Set V) ∧ v ∈ I ∧
        (∀ u ∈ T, ReflTransGen (InAdj G T) v u) ∧ T.card + 1 ≤ 2 * I.card ∧
        ∀ c ∈ C, c ∈ I ∨ ∃ i ∈ I, G.Adj c i by
    refine key _ {v} {v} le_rfl le_rfl (by simpa using hv) (by simp) (by simp) ?_ (by simp)
    intro u hu
    rw [Finset.mem_singleton.1 hu]
  intro n
  induction n with
  | zero =>
    intro I T hn hIT hTC hI hvI hT hcard
    refine ⟨I, T, hIT, hTC, hI, hvI, hT, hcard, fun c hc => ?_⟩
    have hIC : I ⊆ C := hIT.trans hTC
    have : I = C := Finset.eq_of_subset_of_card_le hIC (by omega)
    exact Or.inl (this ▸ hc)
  | succ n ih =>
    intro I T hn hIT hTC hI hvI hT hcard
    by_cases hdom : ∀ c ∈ C, c ∈ I ∨ ∃ i ∈ I, G.Adj c i
    · exact ⟨I, T, hIT, hTC, hI, hvI, hT, hcard, hdom⟩
    push_neg at hdom
    obtain ⟨c, hc, hcI, hcN⟩ := hdom
    obtain ⟨y, x, hyx, hy, hx⟩ := exists_cross (P := fun z => z ∈ I ∨ ∃ i ∈ I, G.Adj z i)
      (hC c hc) (Or.inl hvI) (by push_neg; exact ⟨hcI, hcN⟩)
    push_neg at hx
    obtain ⟨hxI, hxN⟩ := hx
    obtain ⟨hyC, hxC, hyxa⟩ := hyx
    have hyI : y ∉ I := fun h => hxN y h hyxa.symm
    obtain ⟨i, hi, hyi⟩ := hy.resolve_left hyI
    have hIC : I ⊆ C := hIT.trans hTC
    refine ih (insert x I) (insert x (insert y T)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Finset.card_insert_of_notMem hxI]
      have : I.card < C.card := Finset.card_lt_card
        (Finset.ssubset_iff_of_subset hIC |>.2 ⟨x, hxC, hxI⟩)
      omega
    · exact Finset.insert_subset_insert _ (hIT.trans (Finset.subset_insert _ _))
    · refine Finset.insert_subset hxC (Finset.insert_subset hyC hTC)
    · rw [Finset.coe_insert, isIndepSet_iff]
      intro a ha b hb hab
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hxN b hb
      · rcases hb with rfl | hb
        · exact fun h => hxN a ha h.symm
        · exact hI ha hb hab
    · exact Finset.mem_insert_of_mem hvI
    · have hTT : T ⊆ insert x (insert y T) :=
        (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      have hyT : y ∈ insert x (insert y T) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hxT : x ∈ insert x (insert y T) := Finset.mem_insert_self _ _
      have hiT : i ∈ insert x (insert y T) := hTT (hIT hi)
      have hvy : ReflTransGen (InAdj G (insert x (insert y T))) v y :=
        (reach_mono hTT (hT i (hIT hi))).tail ⟨hiT, hyT, hyi.symm⟩
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hvy.tail ⟨hyT, hxT, hyxa⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hvy
      · exact reach_mono hTT (hT u hu)
    · rw [Finset.card_insert_of_notMem hxI]
      have h1 := Finset.card_insert_le x (insert y T)
      have h2 := Finset.card_insert_le y T
      omega

/-- Duchet–Meyniel, relative form: if `S` contains no `K_{r+1}` model then `S` contains an
independent set `I` with `|S| ≤ (2r - 1)|I|`. -/
theorem dm_aux [DecidableEq V] (r : ℕ) (hr : 1 ≤ r) :
    ∀ S : Finset V, ¬ HasModelIn G S (r + 1) →
      ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ (2 * r - 1) * I.card := by
  classical
  induction r, hr using Nat.le_induction with
  | base =>
    intro S hS
    refine ⟨S, le_rfl, ?_, by simp⟩
    rw [isIndepSet_iff]
    intro a ha b hb _ hab
    exact hS (hasModelIn_two ha hb hab)
  | succ r hr ih =>
    intro S
    induction S using Finset.strongInduction with
    | H S ihS =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hvS⟩
    · exact ⟨∅, le_rfl, by simp, by simp⟩
    -- the component of `v` in `G[S]`
    set C : Finset V := S.filter (fun u => ReflTransGen (InAdj G S) v u) with hCdef
    have hCS : C ⊆ S := Finset.filter_subset _ _
    have hvC : v ∈ C := Finset.mem_filter.2 ⟨hvS, ReflTransGen.refl⟩
    have hclosed : ∀ c ∈ C, ∀ u ∈ S, G.Adj c u → u ∈ C := by
      intro c hc u hu hcu
      obtain ⟨hcS, hvc⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨hu, hvc.tail ⟨hcS, hu, hcu⟩⟩
    have hconn : ∀ c ∈ C, ReflTransGen (InAdj G C) v c := by
      have : ∀ c, ReflTransGen (InAdj G S) v c → c ∈ S → ReflTransGen (InAdj G C) v c := by
        intro c h
        induction h with
        | refl => intro _; exact ReflTransGen.refl
        | @tail a b hva hab ihab =>
          intro _
          have haC : a ∈ C := Finset.mem_filter.2 ⟨hab.1, hva⟩
          have hbC : b ∈ C := Finset.mem_filter.2 ⟨hab.2.1, hva.tail hab⟩
          exact (ihab hab.1).tail ⟨haC, hbC, hab.2.2⟩
      intro c hc
      obtain ⟨hcS, hvc⟩ := Finset.mem_filter.1 hc
      exact this c hvc hcS
    obtain ⟨I, T, hIT, hTC, hI, hvI, hT, hcard, hdom⟩ := greedy C v hvC hconn
    -- `C \ T` has no `K_{r+1}` model
    have hCT : ¬ HasModelIn G (C \ T) (r + 1) := by
      rintro ⟨M, hM⟩
      have hTc : (G.induce (T : Set V)).Connected :=
        induce_connected_of_root G T v (hIT hvI) hT
      obtain ⟨M', hM'⟩ := MinorModel.extend M T ⟨v, hIT hvI⟩ hTc
        (fun i => Finset.disjoint_of_subset_left (hM i) Finset.sdiff_disjoint)
        (fun i => by
          obtain ⟨b, hb⟩ := M.branch_nonempty i
          have hb' := Finset.mem_sdiff.1 (hM i hb)
          rcases hdom b hb'.1 with hbI | ⟨x, hx, hbx⟩
          · exact absurd (hIT hbI) hb'.2
          · exact ⟨b, hb, x, hIT hx, hbx⟩)
      apply hS
      refine ⟨M', fun i => ?_⟩
      rcases hM' i with h | ⟨j, h⟩
      · rw [h]; exact hTC.trans hCS
      · rw [h]; exact (hM j).trans (Finset.sdiff_subset.trans hCS)
    obtain ⟨I₂, hI₂s, hI₂, hI₂c⟩ := ih (C \ T) hCT
    -- the rest of `S`
    have hlt : S \ C ⊂ S := Finset.sdiff_ssubset hCS ⟨v, hvC⟩
    obtain ⟨I₁, hI₁s, hI₁, hI₁c⟩ := ihS (S \ C) hlt (fun h => hS (h.mono Finset.sdiff_subset))
    -- choose the better of `I` and `I₂` inside `C`
    obtain ⟨J, hJC, hJ, hJc⟩ : ∃ J ⊆ C, G.IsIndepSet (J : Set V) ∧
        C.card ≤ (2 * (r + 1) - 1) * J.card := by
      have hCcard : C.card = T.card + (C \ T).card := by
        rw [Finset.card_sdiff_of_subset hTC]; have := Finset.card_le_card hTC; omega
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have e1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
      have e2 : 2 * (s + 1 + 1) - 1 = 2 * s + 3 := by omega
      rw [e1] at hI₂c; rw [e2]
      by_cases hle : I.card ≤ I₂.card
      · refine ⟨I₂, hI₂s.trans Finset.sdiff_subset, hI₂, ?_⟩
        have : (2 * s + 3) * I₂.card = (2 * s + 1) * I₂.card + 2 * I₂.card := by ring
        omega
      · refine ⟨I, hIT.trans hTC, hI, ?_⟩
        have h3 : (2 * s + 1) * I₂.card ≤ (2 * s + 1) * I.card :=
          Nat.mul_le_mul_left _ (by omega)
        have : (2 * s + 3) * I.card = (2 * s + 1) * I.card + 2 * I.card := by ring
        omega
    refine ⟨J ∪ I₁, Finset.union_subset (hJC.trans hCS) (hI₁s.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.coe_union, isIndepSet_iff]
      have hno : ∀ a ∈ J, ∀ b ∈ I₁, ¬ G.Adj a b := by
        intro a ha b hb hab
        have hb' := Finset.mem_sdiff.1 (hI₁s hb)
        exact hb'.2 (hclosed a (hJC ha) b hb'.1 hab)
      intro a ha b hb hab
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hJ ha hb hab
      · exact hno a ha b hb
      · exact fun h => hno b hb a ha h.symm
      · exact hI₁ ha hb hab
    · have hdisj : Disjoint J I₁ := Finset.disjoint_left.2 fun a ha hb =>
        (Finset.mem_sdiff.1 (hI₁s hb)).2 (hJC ha)
      rw [Finset.card_union_of_disjoint hdisj]
      have hS' : S.card = C.card + (S \ C).card := by
        rw [Finset.card_sdiff_of_subset hCS]; have := Finset.card_le_card hCS; omega
      rw [hS', Nat.mul_add]
      omega

/-- **Duchet–Meyniel (1982).** If `G` has no `K_t` minor (`t ≥ 2`), every vertex set `S`
contains an independent set `I` with `|S| ≤ (2t - 3)|I|`. -/
theorem duchet_meyniel (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t)
    (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G) (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ (2 * t - 3) * I.card := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  obtain ⟨I, hIS, hI, hc⟩ := dm_aux (G := G) r (by omega) S (fun h => hG h.isMinor)
  exact ⟨I, hIS, hI, by have : 2 * (r + 1) - 3 = 2 * r - 1 := by omega
                        rw [this]; exact hc⟩

end DelcourtPostle
