/-
Copyright (c) 2026 Alfie Band. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfie Band
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
This file proves the irrationality of sqrt(2) using the standard contradiction argument.
It is standalone from the MVT proof chain
and is included here as an introductory artifact to the Lean mathlib library.
-/

open Nat

theorem odd_or_even (a : Nat) : (∃ m, a = 2*m + 1) ∨ (∃ n, a = 2*n) := by
  induction a with
  | zero =>
    right
    use 0
  | succ d hd =>
    rcases hd with ⟨m, hm⟩ | ⟨n, hn⟩
    · right
      rw[hm]
      use m+1
      rfl
    · left
      rw[hn]
      use n

theorem odd_or_even_int (a : Int) : (∃ m, a = 2*m + 1) ∨ (∃ n, a = 2*n) := by
  rcases odd_or_even a.natAbs with ⟨m, hm⟩ | ⟨n, hn⟩
  · left
    rcases Int.natAbs_eq a with h | h
    · exact ⟨m, by rw[h, hm]; push_cast; ring⟩
    · exact ⟨-m - 1, by rw[h, hm]; push_cast; ring⟩
  · right
    rcases Int.natAbs_eq a with h | h
    · exact ⟨n, by rw[h, hn]; push_cast; rfl⟩
    · exact ⟨-n, by rw[h, hn]; push_cast; ring⟩

theorem not_even_eq_odd (a : Int) : (∀ m, a ≠ 2*m) → (∃ n, a = 2*n + 1) := by
  intro h
  rcases odd_or_even_int a with ⟨m, hm⟩ | ⟨n, hn⟩
  · exact ⟨m, hm⟩
  · exact absurd hn (h n) -- a contradiction between the lemma and the assumption

theorem even_square (a : Int) : (∃ m, a*a = 2*m) → (∃ n, a = 2*n) := by
  intro h
  contrapose! h
  apply not_even_eq_odd at h
  obtain ⟨n, hn⟩ := h
  rw[hn, ← pow_two, add_sq]
  repeat rw[pow_two]
  repeat rw[mul_one]
  rw[mul_assoc, ← mul_add]
  omega

open Rat

theorem root_two_irrational : Irrational (√2) := by
  unfold Irrational
  intro ⟨q, hq⟩
  rw[← num_div_den q] at hq
  apply_fun (·^2) at hq
  rw[cast_div, div_pow, Real.sq_sqrt] at hq
  · rw[div_eq_iff (by positivity)] at hq
    have hq_int : q.num ^ 2 = 2 * (q.den : Int)^2 := by exact_mod_cast hq
    -- numerator even
    have ⟨s, hnum_even⟩ : ∃ s : Int, q.num = 2 * s :=
      even_square q.num ⟨(q.den : Int)^2, by simpa [pow_two] using hq_int⟩
    -- denominator even
    rw[hnum_even, mul_pow, pow_two, mul_assoc] at hq_int
    apply mul_left_cancel₀ (show (2 : Int) ≠ 0 by norm_num) at hq_int
    symm at hq_int
    have ⟨t, hden_even⟩ : ∃ t : Int, q.den = 2*t :=
      even_square q.den ⟨s^2, by simpa [pow_two] using hq_int⟩
    -- contradiction
    have hnum_dvd : 2 ∣ q.num.natAbs := by
      have h : (2 : Int) ∣ q.num := ⟨s, hnum_even⟩
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr h
    have hden_dvd : 2 ∣ q.den := by
      have h : (2 : Int) ∣ (q.den:ℤ) := ⟨t, hden_even⟩
      exact_mod_cast h
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have gcd : (2 : Nat) ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hnum_dvd hden_dvd
    rw [hcop] at gcd
    norm_num at gcd
  · norm_num
