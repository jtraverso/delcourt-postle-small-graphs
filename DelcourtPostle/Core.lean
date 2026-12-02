/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.Theorem23

/-!
# The proof of Theorem 2.3 of Delcourt–Postle

`core` proves Theorem 2.3 for a graph with exactly `C k |V|` edges (in the paper: "by deleting
edges as necessary, we may assume that `d(G) = d`"), assuming `NPBipartite C₁` and the
Kostochka–Thomason bound with constant `C₀`, for every `C` with `10 ∣ C`, `C ≥ 480`,
`C ≥ 60 C₁`, `C ≥ C₀` and `C > 40 C₁ + 3 C₀`. The conclusion is a nonempty set `R` with
`|R| ≤ C² t log³ t` and `∑_{v ∈ R} |N(v) ∩ R| ≥ 4k|R|`, i.e. `d(G[R]) ≥ 2k`.
-/

@[expose] public section

open SimpleGraph Finset Relation CliqueMinors

namespace DelcourtPostle

open Classical

universe u

variable {V : Type u} [Fintype V]

theorem mul_card_le_sum {s : Finset V} {f : V → ℝ} {c : ℝ} (h : ∀ x ∈ s, c ≤ f x) :
    c * s.card ≤ ∑ x ∈ s, f x := by
  have := Finset.card_nsmul_le_sum s f c h
  rw [nsmul_eq_mul] at this; linarith

theorem sum_le_card_mul {s : Finset V} {f : V → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x ≤ c) :
    ∑ x ∈ s, f x ≤ s.card * c := by
  have := Finset.sum_le_card_nsmul s f c h
  rw [nsmul_eq_mul] at this; exact this

theorem contractTo_singleton (v : V) : contractTo {v} v = id := by
  funext w; unfold contractTo; split_ifs with h
  · exact (mem_singleton.1 h).symm
  · rfl

theorem contractTo_comp {H : Finset V} {x v : V} (hx : x ∈ H) (hv : v ∉ H) :
    (fun w => contractTo {x, v} x (contractTo H x w)) = contractTo (insert v H) x := by
  funext w
  unfold contractTo
  by_cases hw : w ∈ H
  · simp [hw]
  · have hwx : w ≠ x := fun h => hw (h ▸ hx)
    by_cases hwv : w = v
    · subst hwv; simp [hw]
    · simp [hw, hwv, hwx]

set_option maxHeartbeats 4000000 in
theorem core (C₁ C₀ : ℝ) (hC₁ : 1 ≤ C₁) (hNP : NPBipartite.{u} C₁) (hC₀0 : 0 ≤ C₀)
    (hKT : ∀ t : ℕ, 3 ≤ t → ∀ (W : Type u) [Fintype W] (G : SimpleGraph W),
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      (G.edgeFinset.card : ℝ) ≤ C₀ * t * Real.sqrt (Real.log t) * Fintype.card W)
    (C D : ℕ) (hD : C = 10 * D) (hC480 : 480 ≤ C) (hCC₁ : 60 * C₁ ≤ C) (hCC₀ : C₀ ≤ C)
    (hCmix : 40 * C₁ + 3 * C₀ < C)
    (t k : ℕ) (ht : 3 ≤ t) (htk : t ≤ k) [Nonempty V]
    (G : SimpleGraph V) (hG : G.edgeFinset.card = C * k * Fintype.card V)
    (hmin : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G) :
    ∃ R : Finset V, R.Nonempty ∧ (R.card : ℝ) ≤ (C : ℝ) ^ 2 * t * Real.log t ^ 3 ∧
      4 * k * R.card ≤ inSum G R := by
  -- notation and basic numerics
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨Dk, hDk⟩ : ∃ Dk, Dk = D * k := ⟨_, rfl⟩
  have hdD : C * k = 10 * Dk := by rw [hDk, hD]; ring
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log t := ⟨_, rfl⟩
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ log_ge_one_of_three ht3
  have htk' : (t : ℝ) ≤ k := by exact_mod_cast htk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : 0 < n := hn ▸ Fintype.card_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hCr : (480 : ℝ) ≤ C := by exact_mod_cast hC480
  have hdr : ((C * k : ℕ) : ℝ) = C * k := by push_cast; ring
  have hDkr : (Dk : ℝ) = C * k / 10 := by
    have : ((C * k : ℕ) : ℝ) = ((10 * Dk : ℕ) : ℝ) := by rw [hdD]
    push_cast at this; linarith
  -- Step 0: `k ≤ t √(log t)`
  have hkt : (k : ℝ) ≤ t * Real.sqrt ℓ := by
    have h := hKT t ht V G hmin
    rw [hG, ← hn, ← hℓ] at h
    push_cast at h
    have h1 : (C : ℝ) * k ≤ C₀ * t * Real.sqrt ℓ := le_of_mul_le_mul_right (by linarith) hnr
    have h2 : (C : ℝ) * k ≤ C * (t * Real.sqrt ℓ) := by
      have : 0 ≤ t * Real.sqrt ℓ := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((t : ℝ) / k) ^ 2 := ⟨_, rfl⟩
  have hq1 : 1 ≤ ℓ * q := by
    rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have := pow_le_pow_left₀ hk0.le hkt 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at this
    linarith
  have hq0 : 0 ≤ q := hq ▸ by positivity
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈10 * ℓ ^ 2 * q⌉₊ := ⟨_, rfl⟩
  have hLr : 10 * ℓ ^ 2 * q ≤ L := hL ▸ Nat.le_ceil _
  have hL1 : (L : ℝ) - 1 ≤ 10 * ℓ ^ 2 * q := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 10 * ℓ ^ 2 * q by positivity)
    rw [← hL] at this; linarith
  have hL2 : 2 ≤ L := by
    have h1 : (10 : ℝ) ≤ 10 * ℓ ^ 2 * q := by nlinarith
    have : (2 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  -- Step 1: a maximal valid collection of contracted sets
  obtain ⟨π, hπmem, hπmax⟩ := (univ.filter (Valid G L Dk)).exists_max_image
    (fun π => (Xs L π).card) ⟨id, mem_filter.2 ⟨mem_univ _, valid_id G L Dk⟩⟩
  have hv : Valid G L Dk π := (mem_filter.1 hπmem).2
  obtain ⟨G', hG'⟩ : ∃ G', G' = quot G π := ⟨_, rfl⟩
  have hG'min : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G' := fun h =>
    hmin (isMinor_of_quot hv.fib (by omega) (hG' ▸ h))
  obtain ⟨X, hX⟩ : ∃ X, X = Xs L π := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Us π := ⟨_, rfl⟩
  have hXU : Disjoint X U := hX ▸ hU ▸ disjoint_Xs_Us hL2
  have hnb : ∀ v w, G'.Adj v w → w ∈ X ∪ U := fun v w h => by
    rw [hX, hU]; exact mem_XU_of_adj hv (hG' ▸ h)
  -- edges of `G'`
  have heG' : (G'.edgeFinset.card : ℝ) ≤ C * k * n := by
    have := edges_quot_le G π
    rw [← hG', hG, ← hn] at this
    exact_mod_cast this
  have heG'low : (C : ℝ) * k * n - Dk * n ≤ G'.edgeFinset.card := by
    have h1 := hv.edges
    rw [← hG', hG, ← hn] at h1
    have h2 : Dk * (n - (univ.image π).card) ≤ Dk * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h3 : C * k * n ≤ G'.edgeFinset.card + Dk * n := le_trans h1 (by omega)
    have h4 : ((C * k * n : ℕ) : ℝ) ≤ ((G'.edgeFinset.card + Dk * n : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast at h4; linarith
  -- (B1) `L |X| ≤ n`
  have hXL : (L : ℝ) * X.card ≤ n := by
    have := card_univ_eq hv hL2
    rw [← hn, ← hX, ← hU] at this
    have h : L * X.card ≤ n := by omega
    exact_mod_cast h
  -- the sets `Y`, `Z`, `T`, `S`
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V,
      Y = U.filter (fun v => (C * k : ℝ) / 20 ≤ (nbr G' v X).card) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset V,
      Z = (U \ Y).filter (fun v => 20 * (C * k) * ℓ ≤ (G'.degree v : ℝ)) := ⟨_, rfl⟩
  have hYU : Y ⊆ U := hY ▸ filter_subset _ _
  have hZU : Z ⊆ U \ Y := hZ ▸ filter_subset _ _
  have hXY : Disjoint X Y := disjoint_of_subset_right hYU hXU
  -- (B2) Claim 2.3.1
  have hYb : (Y.card : ℝ) ≤ ℓ * q * X.card := by
    have h := hNP t ht V G' hG'min X Y hXY
    rw [card_interedges_eq, double_count, ← hℓ] at h
    have hE1 : (C * k : ℝ) / 20 * Y.card ≤ ∑ y ∈ Y, ((nbr G' y X).card : ℝ) := by
      exact mul_card_le_sum fun y hy => by rw [hY] at hy; exact (mem_filter.1 hy).2
    have := claimY C₁ t k ℓ (C * k) X.card Y.card _ hC₁ ht3 htk' hℓ1
      (by have : 60 * C₁ * k ≤ C * k := mul_le_mul_of_nonneg_right hCC₁ hk0.le; linarith)
      (by positivity) (by positivity) hE1 (by push_cast at h; exact h) (hq ▸ hq1)
    rw [hq]; exact this
  -- (B3) `|Z| (20 log t) ≤ 2 n`
  have hZb : (Z.card : ℝ) * (20 * ℓ) ≤ 2 * n := by
    have h1 : (Z.card : ℝ) * (20 * (C * k) * ℓ) ≤ ∑ v ∈ Z, (G'.degree v : ℝ) := by
      rw [mul_comm]
      exact mul_card_le_sum fun v hv => by rw [hZ] at hv; exact (mem_filter.1 hv).2
    have h2 : ∑ v ∈ Z, (G'.degree v : ℝ) ≤ 2 * G'.edgeFinset.card := by
      have := sum_degrees_eq_twice_card_edges G'
      have h3 : ∑ v ∈ Z, G'.degree v ≤ ∑ v, G'.degree v :=
        sum_le_sum_of_subset (subset_univ _)
      have h4 : ((∑ v ∈ Z, G'.degree v : ℕ) : ℝ) ≤ ((2 * G'.edgeFinset.card : ℕ) : ℝ) := by
        exact_mod_cast this ▸ h3
      push_cast at h4; exact h4
    have hCk : (0 : ℝ) < C * k := by positivity
    have : (Z.card : ℝ) * (20 * ℓ) * (C * k) ≤ 2 * n * (C * k) := by nlinarith
    exact le_of_mul_le_mul_right this hCk
  -- (B4) `|T| ≤ (3/10) n / log t`
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = X ∪ Y ∪ Z := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = U \ (Y ∪ Z) := ⟨_, rfl⟩
  have hTb : (T.card : ℝ) ≤ 3 / 10 * n / ℓ := by
    have h1 : T.card ≤ X.card + Y.card + Z.card := by
      rw [hT]; exact le_trans (card_union_le _ _) (by have := card_union_le X Y; omega)
    have h2 := boundT n L ℓ q X.card Y.card Z.card hℓ1 hq1 (by positivity) hLr hXL hYb hZb
    have h3 : (T.card : ℝ) ≤ X.card + Y.card + Z.card := by exact_mod_cast h1
    linarith
  have hST : Disjoint S T := by
    rw [hS, hT]
    refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩
    · exact disjoint_of_subset_left sdiff_subset hXU.symm
    · exact disjoint_of_subset_right subset_union_left sdiff_disjoint
    · exact disjoint_of_subset_right subset_union_right sdiff_disjoint
  have hSTall : ∀ v w, G'.Adj v w → w ∈ S ∪ T := by
    intro v w h
    have := hnb v w h
    rw [hS, hT]
    simp only [mem_union, mem_sdiff] at this ⊢
    tauto
  have hSU : S ⊆ U := hS ▸ sdiff_subset
  have hSXU : S.card + T.card ≤ n := by
    rw [← card_union_of_disjoint hST, hn, ← card_univ]; exact card_le_card (subset_univ _)
  -- (B5) `e(S, T) ≤ 2 C₁ t n`
  have hout : (outSum G' S : ℝ) ≤ 2 * C₁ * t * n := by
    have h := hNP t ht V G' hG'min S T hST
    rw [card_interedges_eq, ← hℓ] at h
    have hc : ∀ v, nbr G' v Sᶜ = nbr G' v T := by
      intro v; ext w
      simp only [nbr, mem_filter, mem_compl]
      constructor
      · rintro ⟨hw, h⟩
        rcases mem_union.1 (hSTall v w h) with h' | h'
        · exact absurd h' hw
        · exact ⟨h', h⟩
      · rintro ⟨hw, h⟩; exact ⟨disjoint_right.1 hST hw, h⟩
    have heq : outSum G' S = ∑ v ∈ S, (nbr G' v T).card := by
      rw [outSum]; exact sum_congr rfl fun v _ => by rw [hc]
    rw [heq]; push_cast
    push_cast at h
    exact boundST C₁ t ℓ n S.card T.card _ hC₁ ht3 hℓ1 (by positivity) (by positivity)
      (by have : S.card ≤ n := by omega
          exact_mod_cast this)
      (by exact_mod_cast hSXU) hTb h
  -- (B6) `e(G'[T]) ≤ (3/10) C₀ t n`
  have hinT : (inSum G' T : ℝ) ≤ 3 / 5 * C₀ * t * n := by
    have h := kt_inSum C₀ hKT t ht G' hG'min T
    rw [← hℓ] at h
    exact boundTT C₀ t ℓ n T.card _ hC₀0 (by positivity) hℓ1 (by positivity) hTb h
  -- (B8)–(B9): Lemma 4.2
  have hsplit := twice_edges_split G' S T hST hSTall
  have hsplitr : (2 * G'.edgeFinset.card : ℝ) = inSum G' S + 2 * outSum G' S + inSum G' T := by
    exact_mod_cast hsplit
  have hScard : (S.card : ℝ) ≤ n := by
    have : S.card ≤ n := by omega
    exact_mod_cast this
  have hkey : (40 * C₁ + 3 * C₀) * t * n < C * k * n := by
    have h1 : (40 * C₁ + 3 * C₀) * t < C * k := by
      calc (40 * C₁ + 3 * C₀) * t < C * t := mul_lt_mul_of_pos_right hCmix (by linarith)
        _ ≤ C * k := mul_le_mul_of_nonneg_left htk' (by linarith)
    exact mul_lt_mul_of_pos_right h1 hnr
  have hL42 : (3 - 2) * ((inSum G' S : ℝ) / 2) > (3 - 1) * (2 / 5 * (C * k)) * S.card +
      outSum G' S := by
    have hDn : (Dk : ℝ) * n = C * k * n / 10 := by rw [hDkr]; ring
    have hSn : (C * k : ℝ) * S.card ≤ C * k * n :=
      mul_le_mul_of_nonneg_left hScard (by positivity)
    linarith
  obtain ⟨S', hS'S, hS'ne, hS'⟩ := little_lemma (G := G') 3 (2 / 5 * (C * k)) (by norm_num)
    (by positivity) S hL42
  have hS'U : S' ⊆ U := hS'S.trans hSU
  -- Step 4: a maximal connected set `H ⊆ S'` whose contraction loses few edges
  obtain ⟨v₀, hv₀⟩ := hS'ne
  obtain ⟨⟨H, x⟩, hHmem, hHmax⟩ := ((S'.powerset ×ˢ S').filter (fun p : Finset V × V =>
      p.2 ∈ p.1 ∧ p.1.card ≤ L ∧ (∀ u ∈ p.1, ReflTransGen (InAdj G p.1) p.2 u) ∧
      G'.edgeFinset.card ≤ (quot G' (contractTo p.1 p.2)).edgeFinset.card +
        Dk * (p.1.card - 1))).exists_max_image (fun p => p.1.card)
    ⟨({v₀}, v₀), by
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hv₀), hv₀⟩,
        mem_singleton_self _, by simp; omega, fun u hu => ?_, ?_⟩
      · rw [mem_singleton.1 hu]
      · rw [contractTo_singleton, quot_id]; exact Nat.le_add_right _ _⟩
  obtain ⟨hHprod, hxH, hHL, hconn, hloss⟩ := mem_filter.1 hHmem
  try dsimp only at hxH hHL hconn hloss
  have hHS' : H ⊆ S' := mem_powerset.1 (mem_product.1 hHprod).1
  have hHU : H ⊆ U := hHS'.trans hS'U
  have hHne : 0 < H.card := card_pos.2 ⟨x, hxH⟩
  -- Step 5: `|H| ≤ L - 1`, by the maximality of the collection
  have hHL' : H.card + 1 ≤ L := by
    by_contra hcon
    have hcard : H.card = L := by omega
    obtain ⟨hv', hX', hxX⟩ := Valid.extend (G := G) (D := Dk) hv hL2 (hU ▸ hHU) hxH hcard hconn
      (by rw [← hG', ← hcard]; exact hloss)
    have := hπmax _ (mem_filter.2 ⟨mem_univ _, hv'⟩)
    rw [hX', card_insert_of_notMem hxX] at this
    omega
  -- Step 6: the set `R`
  obtain ⟨G'', hG''⟩ : ∃ G'', G'' = quot G' (contractTo H x) := ⟨_, rfl⟩
  have hHX : ∀ w ∈ X, w ∉ H := fun w hw hwH => disjoint_left.1 hXU hw (hHU hwH)
  have hR1 : ∀ w, G''.Adj x w → w ∉ H := by
    intro w h hwH
    rw [hG''] at h
    by_cases hwx : w = x
    · subst hwx; exact h.ne rfl
    · exact contract_not_adj_inner hxH hwH hwx h.symm
  have hR2 : ∀ w, G''.Adj x w → ∃ h ∈ H, G'.Adj h w := fun w h =>
    (contract_adj_x hxH (hR1 w h)).1 (by rw [← hG'']; exact h)
  obtain ⟨R, hR⟩ : ∃ R : Finset V, R = nbr G'' x univ \ X := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Finset V, R' = nbr G'' x S' := ⟨_, rfl⟩
  have hRU : ∀ w ∈ R, w ∈ U ∧ w ∉ H := by
    intro w hw
    rw [hR] at hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
    have hadj : G''.Adj x w := (mem_filter.1 hw1).2
    obtain ⟨h, -, hhw⟩ := hR2 w hadj
    rcases mem_union.1 (hnb h w hhw) with h' | h'
    · exact absurd h' hw2
    · exact ⟨h', hR1 w hadj⟩
  have hR'R : R' ⊆ R := by
    intro w hw
    rw [hR'] at hw
    obtain ⟨hwS', hadj⟩ := mem_filter.1 hw
    rw [hR]
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hadj⟩,
      fun hX => disjoint_left.1 hXU hX (hS'U hwS')⟩
  -- `|R| ≤ ∑_{h ∈ H} deg_{G'}(h)`
  have hRdeg : R.card ≤ ∑ h ∈ H, G'.degree h := by
    have hsub : R ⊆ H.biUnion (fun h => nbr G' h univ) := by
      intro w hw
      have hw' := hw
      rw [hR] at hw'
      obtain ⟨h, hh, hhw⟩ := hR2 w (mem_filter.1 (mem_sdiff.1 hw').1).2
      exact mem_biUnion.2 ⟨h, hh, mem_filter.2 ⟨mem_univ _, hhw⟩⟩
    refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
    exact le_of_eq (sum_congr rfl fun h _ => (degree_eq_nbr_univ G' h).symm)
  -- the sum `σ = ∑_{h ∈ H} |N(h) ∩ S'|`
  have hσ1 : (2 / 5 * (C * k) : ℝ) * H.card ≤ ∑ h ∈ H, ((nbr G' h S').card : ℝ) := by
    exact mul_card_le_sum fun h hh => (hS' h (hHS' hh)).1
  have hσ2 : ∑ h ∈ H, (G'.degree h : ℝ) ≤ 3 * ∑ h ∈ H, ((nbr G' h S').card : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun h hh => (hS' h (hHS' hh)).2
  have hσ3 : ∑ h ∈ H, ((nbr G' h S').card : ℝ) ≤ 2 * R'.card := by
    have h1 := card_le_contract (K := G') hxH hHS'
    rw [← hG'', ← hR'] at h1
    rw [← hG''] at hloss
    have h2 : ((∑ h ∈ H, (nbr G' h S').card + 2 * G''.edgeFinset.card : ℕ) : ℝ) ≤
        ((R'.card + 2 * G'.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (G'.edgeFinset.card : ℝ) ≤ G''.edgeFinset.card + Dk * H.card := by
      have : G'.edgeFinset.card ≤ G''.edgeFinset.card + Dk * H.card :=
        le_trans hloss (by have := Nat.mul_le_mul_left Dk (Nat.sub_le H.card 1); omega)
      exact_mod_cast this
    push_cast at h2
    rw [hDkr] at h3
    nlinarith
  -- every vertex of `R'` has at least `d/20` neighbours in `R`
  have hR'deg : ∀ v ∈ R', (C * k : ℝ) / 20 ≤ (nbr G v R).card := by
    intro v hvR'
    have hv' := hvR'
    rw [hR'] at hv'
    obtain ⟨hvS', hxv⟩ := mem_filter.1 hv'
    have hvH : v ∉ H := hR1 v hxv
    obtain ⟨h, hh, hhv⟩ := hR2 v hxv
    have hhv' : (quot G π).Adj h v := by rw [← hG']; exact hhv
    have hhUs : h ∈ Us π := by rw [← hU]; exact hHU hh
    have hvUs : v ∈ Us π := by rw [← hU]; exact hS'U hvS'
    have hGhv : G.Adj h v := (quot_adj_Us hhUs hvUs).1 hhv'
    -- the larger candidate `H ∪ {v}` violates the edge condition
    have hnot : ¬ G'.edgeFinset.card ≤
        (quot G' (contractTo (insert v H) x)).edgeFinset.card + Dk * H.card := by
      intro hle
      have := hHmax (insert v H, x) (mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2
        (insert_subset hvS' hHS'), (mem_product.1 hHprod).2⟩, mem_insert_of_mem hxH,
        by rw [card_insert_of_notMem hvH]; exact hHL', fun u hu => ?_,
        by rw [card_insert_of_notMem hvH, Nat.add_sub_cancel]; exact hle⟩)
      · simp only [card_insert_of_notMem hvH] at this; omega
      · rcases mem_insert.1 hu with rfl | hu
        · exact (reach_mono (subset_insert _ _) (hconn h hh)).tail
            ⟨mem_insert_of_mem hh, mem_insert_self _ _, hGhv⟩
        · exact reach_mono (subset_insert _ _) (hconn u hu)
    push_neg at hnot
    have hq3 : quot G' (contractTo (insert v H) x) = quot G'' (contractTo {x, v} x) := by
      rw [hG'', quot_quot, ← contractTo_comp hxH hvH]; rfl
    rw [hq3] at hnot
    have hlp := loss_pair (K := G'') hxv
    rw [← hG''] at hloss
    -- `|N(v) ∩ N(x)| ≥ d/10`
    have hcommon : Dk ≤ (nbr G'' v (nbr G'' x univ)).card := by
      obtain ⟨m, hm⟩ : ∃ m, H.card = m + 1 := ⟨H.card - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel] at hloss
      rw [hm, Nat.mul_succ] at hnot
      omega
    -- split the common neighbours into `R` and `X`
    have hsplitc : (nbr G'' v (nbr G'' x univ)).card ≤ (nbr G'' v R).card + (nbr G'' v X).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro w hw
      simp only [nbr, mem_filter, mem_univ, true_and] at hw
      by_cases hwX : w ∈ X
      · exact mem_union_right _ (mem_filter.2 ⟨hwX, hw.2⟩)
      · have hwR : w ∈ R := by
          rw [hR]; exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hw.1⟩, hwX⟩
        exact mem_union_left _ (mem_filter.2 ⟨hwR, hw.2⟩)
    have hvU : v ∈ U := hS'U hvS'
    have hX1 : nbr G'' v X = nbr G' v X := by
      ext w; simp only [nbr, mem_filter]
      constructor
      · rintro ⟨hw, h⟩; exact ⟨hw, (contract_adj_out hxH hvH (hHX w hw)).1 (by rw [← hG'']; exact h)⟩
      · rintro ⟨hw, h⟩; exact ⟨hw, by rw [hG'']; exact (contract_adj_out hxH hvH (hHX w hw)).2 h⟩
    have hX2 : ((nbr G' v X).card : ℝ) < (C * k : ℝ) / 20 := by
      have hvS : v ∈ S := hS'S hvS'
      rw [hS] at hvS
      have hvY : v ∉ Y := fun h => (mem_sdiff.1 hvS).2 (mem_union_left _ h)
      rw [hY] at hvY
      simp only [mem_filter, not_and, not_le] at hvY
      exact hvY hvU
    have hR3 : nbr G'' v R = nbr G v R := by
      ext w; simp only [nbr, mem_filter]
      constructor
      · rintro ⟨hw, h⟩
        obtain ⟨hwU, hwH⟩ := hRU w hw
        have h1 := (contract_adj_out (K := G') hxH hvH hwH).1 (by rw [← hG'']; exact h)
        rw [hG'] at h1
        exact ⟨hw, (quot_adj_Us (by rw [← hU]; exact hvU) (by rw [← hU]; exact hwU)).1 h1⟩
      · rintro ⟨hw, h⟩
        obtain ⟨hwU, hwH⟩ := hRU w hw
        refine ⟨hw, ?_⟩
        rw [hG'']
        refine (contract_adj_out hxH hvH hwH).2 ?_
        rw [hG']; exact (quot_adj_Us (by rw [← hU]; exact hvU) (by rw [← hU]; exact hwU)).2 h
    rw [hR3, hX1] at hsplitc
    have h1' := le_trans hcommon hsplitc
    have h1 : (Dk : ℝ) ≤ (nbr G v R).card + (nbr G' v X).card := by exact_mod_cast h1'
    rw [hDkr] at h1
    linarith
  -- conclusion
  have hR'pos : 0 < R'.card := by
    have hH0 : (0 : ℝ) < H.card := by exact_mod_cast hHne
    have : (0 : ℝ) < R'.card := by
      have : (0 : ℝ) < 2 / 5 * (C * k) * H.card := by positivity
      linarith
    exact_mod_cast this
  have hRR' : (R.card : ℝ) ≤ 6 * R'.card := by
    have : (R.card : ℝ) ≤ ∑ h ∈ H, (G'.degree h : ℝ) := by exact_mod_cast hRdeg
    linarith
  refine ⟨R, (card_pos.1 (lt_of_lt_of_le hR'pos (card_le_card hR'R))), ?_, ?_⟩
  · -- size
    have hdegH : ∀ h ∈ H, (G'.degree h : ℝ) ≤ 20 * (C * k) * ℓ := by
      intro h hh
      have hhS : h ∈ S := hS'S (hHS' hh)
      rw [hS] at hhS
      obtain ⟨hhU, hhYZ⟩ := mem_sdiff.1 hhS
      have hhY : h ∉ Y := fun hy => hhYZ (mem_union_left _ hy)
      have hhZ : h ∉ Z := fun hz => hhYZ (mem_union_right _ hz)
      rw [hZ] at hhZ
      simp only [mem_filter, mem_sdiff, not_and, not_le] at hhZ
      exact (hhZ ⟨hhU, hhY⟩).le
    have h1 : (R.card : ℝ) ≤ H.card * (20 * (C * k) * ℓ) := by
      have : (R.card : ℝ) ≤ ∑ h ∈ H, (G'.degree h : ℝ) := by exact_mod_cast hRdeg
      refine le_trans this ?_
      exact sum_le_card_mul hdegH
    have hh : (H.card : ℝ) ≤ L - 1 := by
      have : ((H.card + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hHL'
      push_cast at this; linarith
    rw [← hℓ]
    exact boundR C t k ℓ L H.card R.card (by linarith) (by linarith) htk' (by linarith)
      (hq ▸ hL1) hh (by positivity) h1
  · -- density
    have h1 : ((C * k : ℝ) / 20) * R'.card ≤ inSum G R := by
      have : ∑ v ∈ R', ((nbr G v R).card : ℝ) ≤ ∑ v ∈ R, ((nbr G v R).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hR'R (fun _ _ _ => by positivity)
      rw [inSum]; push_cast
      refine le_trans ?_ this
      exact mul_card_le_sum hR'deg
    have h2 : (4 * k * R.card : ℝ) ≤ inSum G R := by
      have : (4 : ℝ) * k * R.card ≤ (C * k / 20) * R'.card := by
        have h3 : (4 : ℝ) * k * R.card ≤ 4 * k * (6 * R'.card) :=
          mul_le_mul_of_nonneg_left hRR' (by positivity)
        have h4 : (24 : ℝ) * k ≤ C * k / 20 := by
          rw [le_div_iff₀ (by norm_num)]; nlinarith
        nlinarith
      linarith
    exact_mod_cast h2

end DelcourtPostle
