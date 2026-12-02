/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.DuchetMeyniel

/-!
# Colouring small graphs (Delcourt–Postle, Section 3)

* `colorable_of_hallRatio`: **Lemma 3.1 / Corollary 3.2.** If every vertex set `S` of a finite
  graph contains an independent set `I` with `|S| ≤ p |I|` (`p ≥ 1`, i.e. Hall ratio at most `p`),
  then `χ(G) ≤ (2 + max (log (n / p)) 0) · p` where `n = |V|`.
* `colorable_of_not_isMinor`: with Duchet–Meyniel, a `K_t`-minor-free graph on `n` vertices
  (`t ≥ 2`) is `⌊(2 + max (log (n / (2t - 3))) 0) · (2t - 3)⌋`-colourable.

The proof removes a largest independent set repeatedly: after `j` rounds at most
`n (1 - 1/p)^j ≤ n e^{-j/p}` vertices remain, and once at most `p` remain they get distinct colours.
-/

@[expose] public section

open SimpleGraph CliqueMinors

namespace DelcourtPostle

variable {V : Type*} {G : SimpleGraph V}

/-- `S` can be properly coloured with colours `< k` (colours of vertices outside `S` are
irrelevant). -/
def SColorable (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

theorem sColorable_of_card_le [DecidableEq V] (S : Finset V) (k : ℕ) (hk : S.card ≤ k) :
    SColorable G S k := by
  classical
  refine ⟨fun v => if h : v ∈ S then (S.equivFin ⟨v, h⟩ : ℕ) else 0, fun v hv => ?_,
    fun u hu v hv huv => ?_⟩
  · simp only [hv, dite_true]
    exact lt_of_lt_of_le (Fin.is_lt _) hk
  · simp only [hu, hv, dite_true]
    intro h
    have := S.equivFin.injective (Fin.ext h)
    exact huv.ne (congrArg Subtype.val this)

theorem sColorable_step [DecidableEq V] (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ S : Finset V, ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ p * I.card) (j : ℕ) :
    ∀ S : Finset V, (S.card : ℝ) * (1 - 1 / (p : ℝ)) ^ j ≤ p → SColorable G S (j + p) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp'
  induction j with
  | zero =>
    intro S hS
    simp only [pow_zero, mul_one] at hS
    exact sColorable_of_card_le S _ (by simpa using (show S.card ≤ p by exact_mod_cast hS))
  | succ j ih =>
    intro S hS
    obtain ⟨I, hIS, hI, hc⟩ := h S
    have hcard : ((S \ I).card : ℝ) ≤ S.card * (1 - 1 / (p : ℝ)) := by
      rw [Finset.card_sdiff_of_subset hIS, Nat.cast_sub (Finset.card_le_card hIS)]
      have : (S.card : ℝ) ≤ p * I.card := by exact_mod_cast hc
      have hpos : (0 : ℝ) < p := by linarith
      have : (S.card : ℝ) / p ≤ I.card := by rw [div_le_iff₀ hpos]; linarith
      have e : (S.card : ℝ) * (1 - 1 / p) = S.card - S.card / p := by ring
      rw [e]; linarith
    have hS' : ((S \ I).card : ℝ) * (1 - 1 / (p : ℝ)) ^ j ≤ p := by
      calc ((S \ I).card : ℝ) * (1 - 1 / (p : ℝ)) ^ j
          ≤ S.card * (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ j :=
            mul_le_mul_of_nonneg_right hcard (pow_nonneg hq0 _)
        _ = S.card * (1 - 1 / (p : ℝ)) ^ (j + 1) := by ring
        _ ≤ p := hS
    obtain ⟨c, hcb, hcp⟩ := ih (S \ I) hS'
    classical
    refine ⟨fun v => if v ∈ I then j + p else c v, fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · by_cases hvI : v ∈ I
      · simp [hvI]
      · simp only [hvI, ite_false]
        have := hcb v (Finset.mem_sdiff.2 ⟨hv, hvI⟩); omega
    · by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
      · exact absurd huv (hI huI hvI huv.ne)
      · simp only [huI, hvI, ite_true, ite_false]
        have := hcb v (Finset.mem_sdiff.2 ⟨hv, hvI⟩); omega
      · simp only [huI, hvI, ite_true, ite_false]
        have := hcb u (Finset.mem_sdiff.2 ⟨hu, huI⟩); omega
      · simp only [huI, hvI, ite_false]
        exact hcp u (Finset.mem_sdiff.2 ⟨hu, huI⟩) v (Finset.mem_sdiff.2 ⟨hv, hvI⟩) huv

theorem colorable_of_sColorable [Fintype V] {k : ℕ} (h : SColorable G Finset.univ k) :
    G.Colorable k := by
  obtain ⟨c, hcb, hcp⟩ := h
  exact ⟨Coloring.mk (fun v => ⟨c v, hcb v (Finset.mem_univ _)⟩) fun {u v} huv => by
    intro h
    exact hcp u (Finset.mem_univ _) v (Finset.mem_univ _) huv (congrArg Fin.val h)⟩

/-- `n (1 - 1/p)^j ≤ p` for `j = ⌈p · max (log (n/p)) 0⌉`. -/
theorem decay_bound (n p : ℝ) (hn : 0 ≤ n) (hp : 1 ≤ p) :
    n * (1 - 1 / p) ^ ⌈p * max (Real.log (n / p)) 0⌉₊ ≤ p := by
  have hp0 : 0 < p := by linarith
  have hq0 : (0 : ℝ) ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  have hq1 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  set j := ⌈p * max (Real.log (n / p)) 0⌉₊
  by_cases hnp : n ≤ p
  · calc n * (1 - 1 / p) ^ j ≤ n * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hn
      _ ≤ p := by linarith
  push_neg at hnp
  have hn0 : 0 < n := by linarith
  have hlog : 0 < Real.log (n / p) := Real.log_pos (by rw [one_lt_div hp0]; exact hnp)
  have hmax : max (Real.log (n / p)) 0 = Real.log (n / p) := max_eq_left hlog.le
  have hj : p * Real.log (n / p) ≤ j := by
    rw [← hmax]; exact Nat.le_ceil _
  have h1 : 1 - 1 / p ≤ Real.exp (-(1 / p)) := by
    have := Real.add_one_le_exp (-(1 / p)); linarith
  have h2 : (1 - 1 / p) ^ j ≤ Real.exp (-(1 / p)) ^ j := pow_le_pow_left₀ hq0 h1 j
  have h3 : Real.exp (-(1 / p)) ^ j = Real.exp (j * (-(1 / p))) := (Real.exp_nat_mul _ _).symm
  have h4 : (j : ℝ) * (-(1 / p)) ≤ -Real.log (n / p) := by
    have : Real.log (n / p) ≤ j / p := by rw [le_div_iff₀ hp0]; linarith
    have e : (j : ℝ) * (-(1 / p)) = -(j / p) := by ring
    rw [e]; linarith
  have h5 : Real.exp (-Real.log (n / p)) = p / n := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc n * (1 - 1 / p) ^ j ≤ n * Real.exp (j * (-(1 / p))) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hn
    _ ≤ n * Real.exp (-Real.log (n / p)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) hn
    _ = p := by rw [h5]; field_simp

/-- **Delcourt–Postle, Lemma 3.1 and Corollary 3.2.** If every vertex set `S` contains an
independent set `I` with `|S| ≤ p |I|` (`p ≥ 1`), then `G` is
`⌊(2 + max (log (|V| / p)) 0) · p⌋`-colourable. -/
theorem colorable_of_hallRatio [Fintype V] (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ S : Finset V, ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ p * I.card) :
    G.Colorable ⌊(2 + max (Real.log (Fintype.card V / p)) 0) * p⌋₊ := by
  classical
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set M := max (Real.log (Fintype.card V / p)) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hdec := decay_bound (Fintype.card V : ℝ) p (by positivity) hp'
  have hcol := sColorable_step p hp h ⌈(p : ℝ) * M⌉₊ Finset.univ
    (by simpa [Finset.card_univ] using hdec)
  refine (colorable_of_sColorable hcol).mono ?_
  apply Nat.le_floor
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (p : ℝ) * M by positivity)
  push_cast
  nlinarith

/-- **Small `K_t`-minor-free graphs** (Delcourt–Postle, Section 3, with Duchet–Meyniel): a graph
on `n` vertices with no `K_t` minor (`t ≥ 2`) is
`⌊(2 + max (log (n / (2t - 3))) 0) · (2t - 3)⌋`-colourable. -/
theorem colorable_of_not_isMinor [Fintype V] (t : ℕ) (ht : 2 ≤ t)
    (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G) :
    G.Colorable
      ⌊(2 + max (Real.log (Fintype.card V / ((2 * t - 3 : ℕ) : ℝ))) 0) * ((2 * t - 3 : ℕ) : ℝ)⌋₊ :=
  colorable_of_hallRatio (2 * t - 3) (by omega) (duchet_meyniel G t ht hG)

end DelcourtPostle
