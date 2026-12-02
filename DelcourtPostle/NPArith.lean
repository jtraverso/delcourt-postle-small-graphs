/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import DelcourtPostle.Arith

/-!
# Real inequalities for the Norin–Postle bipartite density theorem

* `npf C t a b = C t √(log t) √(ab) + (t - 2)(a + b)`, the bound of Theorem 3.2.
* `npf_sub1`, `npf_sub2`: the increments of `npf` used in the minimal counterexample (removing a
  vertex of `A`; removing a vertex of `A` and identifying two vertices of `B`).
* `final_arith`: the closing computation of the proof of Theorem 3.2 (the clique case is excluded,
  `n ≥ 9t`, and the hypothesis `6t(70q)^{l²} ≤ 1` of Lemma 3.1 holds for `q = e^{-2s/n}`).
-/

@[expose] public section

namespace DelcourtPostle

/-- The bound of the Norin–Postle bipartite density theorem. -/
noncomputable def npf (C t a b : ℝ) : ℝ :=
  C * t * Real.sqrt (Real.log t) * Real.sqrt (a * b) + (t - 2) * (a + b)

theorem npf_symm (C t a b : ℝ) : npf C t a b = npf C t b a := by
  unfold npf; rw [mul_comm a b, add_comm a b]

theorem npf_nonneg (C t a b : ℝ) (hK : 0 ≤ C * t * Real.sqrt (Real.log t)) (ht : 2 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ npf C t a b := by
  unfold npf
  have h1 := mul_nonneg hK (Real.sqrt_nonneg (a * b))
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ t - 2) (by linarith : (0 : ℝ) ≤ a + b)
  linarith

theorem sq_sub_div_le {x y : ℝ} (hx : 0 < x) (_hy : 0 ≤ y) (_hyx : y ≤ x) :
    (x ^ 2 - y ^ 2) / (2 * x) ≤ x - y := by
  rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - y)]

theorem npf_sub1 (C t a b : ℝ) (hK : 0 ≤ C * t * Real.sqrt (Real.log t)) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    C * t * Real.sqrt (Real.log t) * (b / (2 * Real.sqrt (a * b))) + (t - 2) ≤
      npf C t a b - npf C t (a - 1) b := by
  have hab : 0 < a * b := by positivity
  have hx : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 hab
  have hy : 0 ≤ Real.sqrt ((a - 1) * b) := Real.sqrt_nonneg _
  have hyx : Real.sqrt ((a - 1) * b) ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by nlinarith)
  have key := sq_sub_div_le hx hy hyx
  rw [Real.sq_sqrt hab.le, Real.sq_sqrt (by nlinarith),
    show a * b - (a - 1) * b = b by ring] at key
  have h := mul_le_mul_of_nonneg_left key hK
  have e : npf C t a b - npf C t (a - 1) b = C * t * Real.sqrt (Real.log t) *
      (Real.sqrt (a * b) - Real.sqrt ((a - 1) * b)) + (t - 2) := by
    unfold npf; ring
  linarith

theorem npf_sub2 (C t a b : ℝ) (hK : 0 ≤ C * t * Real.sqrt (Real.log t)) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    C * t * Real.sqrt (Real.log t) * (a / (2 * Real.sqrt (a * b))) + 2 * (t - 2) ≤
      npf C t a b - npf C t (a - 1) (b - 1) := by
  have hab : 0 < a * b := by positivity
  have hx : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 hab
  have hy : 0 ≤ Real.sqrt ((a - 1) * (b - 1)) := Real.sqrt_nonneg _
  have hyx : Real.sqrt ((a - 1) * (b - 1)) ≤ Real.sqrt (a * b) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have key := sq_sub_div_le hx hy hyx
  rw [Real.sq_sqrt hab.le, Real.sq_sqrt (by nlinarith)] at key
  have key' : a / (2 * Real.sqrt (a * b)) ≤ Real.sqrt (a * b) - Real.sqrt ((a - 1) * (b - 1)) := by
    refine le_trans ?_ key
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h := mul_le_mul_of_nonneg_left key' hK
  have e : npf C t a b - npf C t (a - 1) (b - 1) = C * t * Real.sqrt (Real.log t) *
      (Real.sqrt (a * b) - Real.sqrt ((a - 1) * (b - 1))) + 2 * (t - 2) := by
    unfold npf; ring
  linarith

/-- The closing computation of the proof of Theorem 3.2. -/
theorem final_arith (t n : ℕ) (ht : 3 ≤ t) (s C : ℝ) (hC : 100 ≤ C)
    (hsn : C ^ 2 / 8 * ((t : ℝ) ^ 2 * Real.log t) ≤ s * n) (hs75 : 75 * (n : ℝ) ≤ s)
    (h1 : 1 ≤ (n : ℝ) * (n - 1) * Real.exp (-2 * s / n)) :
    9 * t ≤ n ∧ 6 * (t : ℝ) * (70 * Real.exp (-2 * s / n)) ^ ((n / (9 * t)) ^ 2) ≤ 1 := by
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hlogt : 1 ≤ Real.log t := log_ge_one_of_three htR
  have hn1 : 1 ≤ n := by
    by_contra h
    push_neg at h
    interval_cases n
    norm_num at h1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hC2 : (10000 : ℝ) ≤ C ^ 2 := by nlinarith
  have hX : 0 ≤ (t : ℝ) ^ 2 * Real.log t := by positivity
  have hCX := mul_le_mul_of_nonneg_right hC2 hX
  -- `s ≤ n log n`
  have hslog : s ≤ n * Real.log n := by
    have hE : 1 ≤ (n : ℝ) ^ 2 * Real.exp (-2 * s / n) := by
      have h2 : (n : ℝ) * (n - 1) ≤ n ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2 * s / n)).le
      linarith
    have h2 : Real.exp (2 * s / n) ≤ (n : ℝ) ^ 2 := by
      have e : Real.exp (2 * s / n) * Real.exp (-2 * s / n) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
      calc Real.exp (2 * s / n) = Real.exp (2 * s / n) * 1 := (mul_one _).symm
        _ ≤ Real.exp (2 * s / n) * ((n : ℝ) ^ 2 * Real.exp (-2 * s / n)) :=
            mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
        _ = (n : ℝ) ^ 2 * (Real.exp (2 * s / n) * Real.exp (-2 * s / n)) := by ring
        _ = (n : ℝ) ^ 2 := by rw [e, mul_one]
    have h3 : 2 * s / n ≤ 2 * Real.log n := by
      have := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp, Real.log_pow] at this
      push_cast at this
      exact this
    rw [div_le_iff₀ hnpos] at h3
    linarith [mul_comm (Real.log (n : ℝ)) (n : ℝ)]
  -- `n ≥ 9t`
  have h9 : 9 * t ≤ n := by
    by_contra h
    push_neg at h
    have hnt : (n : ℝ) ≤ 9 * t := by exact_mod_cast h.le
    have hlogn : Real.log n ≤ Real.log (9 * t) := Real.log_le_log hnpos hnt
    have hlog9 : Real.log (9 * (t : ℝ)) ≤ 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have : Real.log 9 ≤ 2 * Real.log t := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
        push_cast
        have := Real.log_le_log (by norm_num) htR
        linarith
      linarith
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hnR
    have e1 : s * n ≤ n * Real.log n * n := mul_le_mul_of_nonneg_right hslog hnpos.le
    have e2 : (n : ℝ) * Real.log n * n ≤ 243 * ((t : ℝ) ^ 2 * Real.log t) := by
      have := hlogn.trans hlog9
      calc (n : ℝ) * Real.log n * n ≤ (9 * t) * (3 * Real.log t) * (9 * t) := by gcongr
        _ = 243 * ((t : ℝ) ^ 2 * Real.log t) := by ring
    have ht2 : 0 < (t : ℝ) ^ 2 * Real.log t := by positivity
    linarith
  refine ⟨h9, ?_⟩
  set l := n / (9 * t) with hl
  have hl1 : 1 ≤ l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hlR1 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlR : (n : ℝ) ≤ 18 * t * l := by
    have h2 := Nat.lt_mul_div_succ n (show 0 < 9 * t by omega)
    rw [← hl] at h2
    have h3 : (n : ℝ) < 9 * t * (l + 1) := by exact_mod_cast h2
    have h4 : (9 : ℝ) * t ≤ 9 * t * l := by nlinarith
    nlinarith
  set q := Real.exp (-2 * s / n) with hq
  have hsn75 : 75 ≤ s / n := by rw [le_div_iff₀ hnpos]; linarith
  have h70 : 70 * q ≤ Real.exp (-(s / n)) := by
    have e : Real.exp (-(s / n)) = Real.exp (s / n) * q := by
      rw [hq, ← Real.exp_add]; congr 1; ring
    have : 70 ≤ Real.exp (s / n) := by have := Real.add_one_le_exp (s / n); linarith
    rw [e]; exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hpow : (70 * q) ^ (l ^ 2) ≤ Real.exp (-(s / n) * ((l ^ 2 : ℕ) : ℝ)) := by
    calc (70 * q) ^ (l ^ 2) ≤ Real.exp (-(s / n)) ^ (l ^ 2) :=
          pow_le_pow_left₀ (by positivity) h70 _
      _ = Real.exp (((l ^ 2 : ℕ) : ℝ) * (-(s / n))) := (Real.exp_nat_mul _ _).symm
      _ = _ := by rw [mul_comm]
  have hexp : 3 * Real.log t ≤ s / n * ((l ^ 2 : ℕ) : ℝ) := by
    push_cast
    have hl' : (n : ℝ) / (18 * t) ≤ l := by rw [div_le_iff₀ (by positivity)]; linarith
    have hsn0 : 0 ≤ s / n := by linarith
    have h1' : s / n * ((n : ℝ) / (18 * t)) ^ 2 ≤ s / n * (l : ℝ) ^ 2 := by gcongr
    have h2' : s / n * ((n : ℝ) / (18 * t)) ^ 2 = s * n / (324 * t ^ 2) := by
      field_simp; ring
    have h3' : 3 * Real.log t ≤ s * n / (324 * t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have ht3 : 6 * (t : ℝ) ≤ Real.exp (3 * Real.log t) := by
    rw [show 3 * Real.log t = ((3 : ℕ) : ℝ) * Real.log t by norm_num, Real.exp_nat_mul,
      Real.exp_log (by positivity)]
    nlinarith
  have hb : Real.exp (3 * Real.log t) ≤ Real.exp (s / n * ((l ^ 2 : ℕ) : ℝ)) :=
    Real.exp_le_exp.2 hexp
  have e : Real.exp (-(s / n) * ((l ^ 2 : ℕ) : ℝ)) * Real.exp (s / n * ((l ^ 2 : ℕ) : ℝ)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  have hm := mul_le_mul_of_nonneg_right (ht3.trans hb)
    (Real.exp_pos (-(s / n) * ((l ^ 2 : ℕ) : ℝ))).le
  calc 6 * (t : ℝ) * (70 * q) ^ (l ^ 2)
      ≤ 6 * t * Real.exp (-(s / n) * ((l ^ 2 : ℕ) : ℝ)) := by gcongr
    _ ≤ 1 := by linarith

end DelcourtPostle
