/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Real-number estimates in the proof of Theorem 2.3 of Delcourt–Postle

Each lemma is one numerical step of the proof, isolated from the combinatorics.
-/

@[expose] public section

namespace DelcourtPostle

theorem log_ge_one_of_three {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    (le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) ht)

/-- Claim 2.3.1: `|Y| ≤ (log t) (t/k)² |X|`. -/
theorem claimY (C₁ t k ℓ d X Y E : ℝ) (hC₁ : 1 ≤ C₁) (ht : 3 ≤ t) (htk : t ≤ k) (hℓ : 1 ≤ ℓ)
    (hd : 60 * C₁ * k ≤ d) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hE1 : d / 20 * Y ≤ E)
    (hE2 : E ≤ C₁ * t * Real.sqrt ℓ * Real.sqrt (X * Y) + (t - 2) * (X + Y))
    (hlk : 1 ≤ ℓ * (t / k) ^ 2) : Y ≤ ℓ * (t / k) ^ 2 * X := by
  rcases le_or_gt Y X with hYX | hXY
  · nlinarith
  have hk : 0 < k := by linarith
  have h1 : (t - 2) * (X + Y) ≤ 2 * C₁ * k * Y := by
    have a1 : (t - 2) * (X + Y) ≤ (t - 2) * (2 * Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : (t - 2) * (2 * Y) ≤ k * (2 * Y) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a3 : 0 ≤ k * (2 * Y) := by positivity
    have a4 : k * (2 * Y) ≤ C₁ * (k * (2 * Y)) := le_mul_of_one_le_left a3 hC₁
    linarith
  have h2 : C₁ * k * Y ≤ C₁ * t * Real.sqrt ℓ * Real.sqrt (X * Y) := by nlinarith
  have h3 : k * Y ≤ t * Real.sqrt ℓ * Real.sqrt (X * Y) := by
    have := (mul_le_mul_iff_of_pos_left (show 0 < C₁ by linarith)).1
      (by linarith : C₁ * (k * Y) ≤ C₁ * (t * Real.sqrt ℓ * Real.sqrt (X * Y)))
    linarith
  have h4 : (k * Y) ^ 2 ≤ t ^ 2 * ℓ * (X * Y) := by
    have hkY : 0 ≤ k * Y := by positivity
    calc (k * Y) ^ 2 ≤ (t * Real.sqrt ℓ * Real.sqrt (X * Y)) ^ 2 := pow_le_pow_left₀ hkY h3 2
      _ = t ^ 2 * (Real.sqrt ℓ) ^ 2 * (Real.sqrt (X * Y)) ^ 2 := by ring
      _ = t ^ 2 * ℓ * (X * Y) := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
  have hYpos : 0 < Y := lt_of_le_of_lt hX0 hXY
  have h5 : k ^ 2 * Y ≤ t ^ 2 * ℓ * X := by
    have : (k ^ 2 * Y) * Y ≤ (t ^ 2 * ℓ * X) * Y := by nlinarith
    exact le_of_mul_le_mul_right this hYpos
  rw [div_pow, show ℓ * (t ^ 2 / k ^ 2) * X = t ^ 2 * ℓ * X / k ^ 2 by ring,
    le_div_iff₀ (by positivity)]
  linarith

/-- The bound `|T| ≤ (3/10) n / log t`. -/
theorem boundT (n L ℓ q X Y Z : ℝ) (hℓ : 1 ≤ ℓ) (hq : 1 ≤ ℓ * q) (hX0 : 0 ≤ X)
    (hL : 10 * ℓ ^ 2 * q ≤ L) (hXL : L * X ≤ n) (hY : Y ≤ ℓ * q * X)
    (hZ : Z * (20 * ℓ) ≤ 2 * n) : X + Y + Z ≤ 3 / 10 * n / ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hq0 : 0 < q := by
    by_contra h; push_neg at h; nlinarith
  have hX : X * (10 * ℓ ^ 2 * q) ≤ n := le_trans (by nlinarith) hXL
  have hXY : X + Y ≤ 2 * ℓ * q * X := by nlinarith
  have h1 : 2 * ℓ * q * X ≤ n / (5 * ℓ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : Z ≤ n / (10 * ℓ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e : 3 / 10 * n / ℓ = n / (5 * ℓ) + n / (10 * ℓ) := by field_simp; ring
  rw [e]; linarith

/-- The bipartite bound for `e(S, T)`: at most `2 C₁ t n`. -/
theorem boundST (C₁ t ℓ n s T E : ℝ) (hC₁ : 1 ≤ C₁) (ht : 3 ≤ t) (hℓ : 1 ≤ ℓ) (hs0 : 0 ≤ s)
    (hT0 : 0 ≤ T) (hs : s ≤ n) (hsT : s + T ≤ n) (hT : T ≤ 3 / 10 * n / ℓ)
    (hE : E ≤ C₁ * t * Real.sqrt ℓ * Real.sqrt (s * T) + (t - 2) * (s + T)) :
    E ≤ 2 * C₁ * t * n := by
  have hn0 : 0 ≤ n := le_trans hs0 hs
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : Real.sqrt ℓ * Real.sqrt (s * T) ≤ n := by
    rw [← Real.sqrt_mul hℓ0.le, Real.sqrt_le_left hn0]
    have : ℓ * T ≤ 3 / 10 * n := by
      rw [le_div_iff₀ hℓ0] at hT; linarith
    have : ℓ * (s * T) ≤ n * (3 / 10 * n) := by nlinarith
    nlinarith
  have h2 : C₁ * t * Real.sqrt ℓ * Real.sqrt (s * T) ≤ C₁ * t * n := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₁ * t by positivity)
    linarith
  have h3 : (t - 2) * (s + T) ≤ t * n := by
    have := mul_le_mul_of_nonneg_left hsT (show 0 ≤ t - 2 by linarith)
    nlinarith
  have h4 : t * n ≤ C₁ * t * n := by
    have : 0 ≤ t * n := by positivity
    nlinarith
  linarith

/-- `e(G'[T]) ≤ (3/10) C₀ t n`. -/
theorem boundTT (C₀ t ℓ n T I : ℝ) (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t) (hℓ : 1 ≤ ℓ) (hT0 : 0 ≤ T)
    (hT : T ≤ 3 / 10 * n / ℓ) (hI : I ≤ 2 * C₀ * t * Real.sqrt ℓ * T) :
    I ≤ 3 / 5 * C₀ * t * n := by
  have hℓ0 : 0 < ℓ := by linarith
  have hs : Real.sqrt ℓ ≤ ℓ := by rw [Real.sqrt_le_left hℓ0.le]; nlinarith
  have h1 : Real.sqrt ℓ * T ≤ 3 / 10 * n := by
    rw [le_div_iff₀ hℓ0] at hT
    calc Real.sqrt ℓ * T ≤ ℓ * T := mul_le_mul_of_nonneg_right hs hT0
      _ ≤ 3 / 10 * n := by linarith
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C₀ * t by positivity)
  nlinarith

/-- The size bound `|R| ≤ C² t log³ t`. -/
theorem boundR (C t k ℓ L h R : ℝ) (hC : 200 ≤ C) (ht : 1 ≤ t) (htk : t ≤ k) (hℓ : 0 ≤ ℓ)
    (hL : L - 1 ≤ 10 * ℓ ^ 2 * (t / k) ^ 2) (hh : h ≤ L - 1) (h0 : 0 ≤ h)
    (hR : R ≤ h * (20 * (C * k) * ℓ)) : R ≤ C ^ 2 * t * ℓ ^ 3 := by
  have hk : 0 < k := by linarith
  have h1 : h * (20 * (C * k) * ℓ) ≤ 10 * ℓ ^ 2 * (t / k) ^ 2 * (20 * (C * k) * ℓ) :=
    mul_le_mul_of_nonneg_right (le_trans hh hL) (by positivity)
  have h2 : 10 * ℓ ^ 2 * (t / k) ^ 2 * (20 * (C * k) * ℓ) = 200 * C * ℓ ^ 3 * t * (t / k) := by
    field_simp
    ring
  have h3 : t / k ≤ 1 := by rw [div_le_one hk]; exact htk
  have h4 : 200 * C * ℓ ^ 3 * t * (t / k) ≤ 200 * C * ℓ ^ 3 * t :=
    mul_le_of_le_one_right (by positivity) h3
  have h5 : 200 * C * ℓ ^ 3 * t ≤ C ^ 2 * t * ℓ ^ 3 := by
    have : 0 ≤ C * ℓ ^ 3 * t := by positivity
    nlinarith
  linarith

end DelcourtPostle
