import OMAStatements.S_oeis_a267058
import Mathlib

/-! # A267058: Rule 97 from one ON cell, read as a binary number

Every row has an explicit form, by the step mod 4: `1 0…0`, `000 1…1`, `101 0…0` and
`00100 1…1`. One induction on `k` (steps `4k` to `4k+3`) proves all four, and reading them as
binary numbers gives `a(4k) = 256^k`, `a(4k+1) = 256^k - 1`, `a(4k+2) = 20·256^k` and
`a(4k+3) = 20·256^k - 1`. Hence `a(n+4) = 256·a(n) + 255·(n mod 2)`, which yields the recurrence,
the generating function and both closed forms. -/

namespace A267058Proof
open OMA.S_oeis_a267058

theorem background_eq (n : ℕ) : background n = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show update (background n) (background n) (background n) = _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show (n + 1) % 2 = 1 by omega, h]
      decide
    · rw [show (n + 1) % 2 = 0 by omega, h]
      decide

theorem u000 : update false false false = true := by decide
theorem u001 : update false false true = false := by decide
theorem u010 : update false true false = false := by decide
theorem u011 : update false true true = false := by decide
theorem u100 : update true false false = false := by decide
theorem u101 : update true false true = true := by decide
theorem u110 : update true true false = true := by decide
theorem u111 : update true true true = false := by decide

theorem scan_rep (x : Bool) (m : ℕ) :
    scan x x (List.replicate m x) = List.replicate m (update x x x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, scan, ih]

theorem rep_app2 {α : Type} (x : α) (m : ℕ) :
    List.replicate m x ++ [x, x] = x :: x :: List.replicate m x := by
  rw [show [x, x] = List.replicate 2 x from rfl, List.replicate_append_replicate]
  rfl

theorem row_succ (n : ℕ) :
    row (n + 1) = scan (background n) (background n) (row n ++ [background n, background n]) :=
  rfl

theorem rows (k : ℕ) :
    row (4 * k) = true :: List.replicate (8 * k) false ∧
    row (4 * k + 1) = [false, false, false] ++ List.replicate (8 * k) true ∧
    row (4 * k + 2) = [true, false, true] ++ List.replicate (8 * k + 2) false ∧
    row (4 * k + 3) = [false, false, true, false, false] ++ List.replicate (8 * k + 2) true := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨-, -, -, h3⟩ := ih
    have r0 : row (4 * (k + 1)) = true :: List.replicate (8 * (k + 1)) false := by
      rw [show 4 * (k + 1) = (4 * k + 3) + 1 by ring, row_succ, background_eq, h3,
        show (4 * k + 3) % 2 = 1 by omega]
      simp only [decide_true, List.cons_append, List.nil_append, rep_app2,
        scan, u110, u100, u001, u010, u011, scan_rep, u111]
      rw [show 8 * (k + 1) = (8 * k + 2) + 6 by ring]
      rfl
    have r1 : row (4 * (k + 1) + 1) = [false, false, false] ++ List.replicate (8 * (k + 1)) true := by
      rw [row_succ, background_eq, r0, show (4 * (k + 1)) % 2 = 0 by omega]
      simp only [show ¬ (0 = 1) by omega, decide_false, List.cons_append, List.nil_append, rep_app2,
        scan, u001, u010, u100, scan_rep, u000]
    have r2 : row (4 * (k + 1) + 2) =
        [true, false, true] ++ List.replicate (8 * (k + 1) + 2) false := by
      rw [show 4 * (k + 1) + 2 = (4 * (k + 1) + 1) + 1 by ring, row_succ, background_eq, r1,
        show (4 * (k + 1) + 1) % 2 = 1 by omega]
      rw [show 8 * (k + 1) = (8 * k + 6) + 2 by ring]
      simp only [decide_true, List.cons_append, List.nil_append, rep_app2, List.replicate_succ,
        scan, u110, u100, u000, u001, u011, scan_rep, u111]
    have r3 : row (4 * (k + 1) + 3) =
        [false, false, true, false, false] ++ List.replicate (8 * (k + 1) + 2) true := by
      rw [show 4 * (k + 1) + 3 = (4 * (k + 1) + 2) + 1 by ring, row_succ, background_eq, r2,
        show (4 * (k + 1) + 2) % 2 = 0 by omega]
      rw [show 8 * (k + 1) + 2 = (8 * k + 8) + 2 by ring]
      simp only [show ¬ (0 = 1) by omega, decide_false, List.cons_append, List.nil_append, rep_app2,
        List.replicate_succ, scan, u001, u010, u101, u100, scan_rep, u000]
    exact ⟨r0, r1, r2, r3⟩

theorem od_rep0 (m : ℕ) : Nat.ofDigits 2 (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]

theorem od_rep1 (m : ℕ) : Nat.ofDigits 2 (List.replicate m 1) + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem v0 (k : ℕ) : a (4 * k) = 256 ^ k := by
  unfold a
  rw [(rows k).1]
  simp [List.map_replicate, List.reverse_replicate, Nat.ofDigits_append, Nat.ofDigits_cons,
    pow_mul]

theorem v1 (k : ℕ) : a (4 * k + 1) + 1 = 256 ^ k := by
  unfold a
  rw [(rows k).2.1]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_replicate,
    List.reverse_cons, List.reverse_replicate, List.nil_append, List.append_assoc,
    Nat.ofDigits_append, List.length_replicate, Bool.toNat_false, Bool.toNat_true]
  have h := od_rep1 (8 * k)
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil] at *
  rw [pow_mul] at h
  norm_num at h ⊢
  omega

theorem v2 (k : ℕ) : a (4 * k + 2) = 20 * 256 ^ k := by
  unfold a
  rw [(rows k).2.2.1]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_replicate,
    List.reverse_cons, List.reverse_replicate, List.append_assoc,
    Nat.ofDigits_append, List.length_replicate, Bool.toNat_false, Bool.toNat_true,
    od_rep0, Nat.ofDigits_cons, Nat.ofDigits_nil]
  rw [pow_add, pow_mul]
  norm_num
  ring

theorem v3 (k : ℕ) : a (4 * k + 3) + 1 = 20 * 256 ^ k := by
  unfold a
  rw [(rows k).2.2.2]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_replicate,
    List.reverse_cons, List.reverse_replicate, List.append_assoc,
    Nat.ofDigits_append, List.length_replicate, Bool.toNat_false, Bool.toNat_true,
    Nat.ofDigits_cons, Nat.ofDigits_nil]
  have h := od_rep1 (8 * k + 2)
  rw [pow_add, pow_mul] at h ⊢
  norm_num at h ⊢
  omega

theorem step4 (n : ℕ) : (a (n + 4) : ℤ) = 256 * a n + 255 * ((n % 2 : ℕ) : ℤ) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num),
    by omega⟩
  interval_cases r
  · rw [show 4 * k + 0 + 4 = 4 * (k + 1) by ring, show 4 * k + 0 = 4 * k by ring, v0, v0,
      show 4 * k % 2 = 0 by omega]
    push_cast; ring
  · have h1 := v1 k
    have h2 := v1 (k + 1)
    rw [show 4 * k + 1 + 4 = 4 * (k + 1) + 1 by ring, show (4 * k + 1) % 2 = 1 by omega]
    have e1 : ((a (4 * k + 1) : ℕ) : ℤ) = 256 ^ k - 1 := by
      have : ((a (4 * k + 1) + 1 : ℕ) : ℤ) = ((256 ^ k : ℕ) : ℤ) := by rw [h1]
      push_cast at this; linarith
    have e2 : ((a (4 * (k + 1) + 1) : ℕ) : ℤ) = 256 ^ (k + 1) - 1 := by
      have : ((a (4 * (k + 1) + 1) + 1 : ℕ) : ℤ) = ((256 ^ (k + 1) : ℕ) : ℤ) := by rw [h2]
      push_cast at this; linarith
    rw [e1, e2]; push_cast; ring
  · rw [show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by ring, v2, v2, show (4 * k + 2) % 2 = 0 by omega]
    push_cast; ring
  · have h1 := v3 k
    have h2 := v3 (k + 1)
    rw [show 4 * k + 3 + 4 = 4 * (k + 1) + 3 by ring, show (4 * k + 3) % 2 = 1 by omega]
    have e1 : ((a (4 * k + 3) : ℕ) : ℤ) = 20 * 256 ^ k - 1 := by
      have : ((a (4 * k + 3) + 1 : ℕ) : ℤ) = ((20 * 256 ^ k : ℕ) : ℤ) := by rw [h1]
      push_cast at this; linarith
    have e2 : ((a (4 * (k + 1) + 3) : ℕ) : ℤ) = 20 * 256 ^ (k + 1) - 1 := by
      have : ((a (4 * (k + 1) + 3) + 1 : ℕ) : ℤ) = ((20 * 256 ^ (k + 1) : ℕ) : ℤ) := by rw [h2]
      push_cast at this; linarith
    rw [e1, e2]; push_cast; ring

theorem rec (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = (a (n - 2) : ℤ) + 256 * (a (n - 4) : ℤ) - 256 * (a (n - 6) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega,
    show m + 6 = (m + 2) + 4 by ring, step4 (m + 2), step4 m, show (m + 2) % 2 = m % 2 by omega]
  ring

theorem vals : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 20 ∧ a 3 = 19 ∧ a 4 = 256 ∧ a 5 = 255 := by
  refine ⟨v0 0, ?_, v2 0, ?_, v0 1, ?_⟩
  · have := v1 0; simpa using this
  · have := v3 0; simp at this; omega
  · have := v1 1; simp at this; omega

theorem fl (n : ℕ) : (⌊((n : ℚ) / 4 : ℚ)⌋).toNat = n / 4 := by
  have h := Rat.floor_natCast_div_natCast n 4
  push_cast at h
  rw [h]
  omega

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 + 16 * X ^ 2) : PowerSeries ℚ) =
    1 + 19 * X ^ 2 + 19 * X ^ 3 - 20 * X ^ 4 + 236 * X ^ 5 := by
  set f := PowerSeries.mk (fun n => (a n : ℚ)) with hf
  have hL : f * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 + 16 * X ^ 2) : PowerSeries ℚ) =
      f - X ^ 2 * f - C (256 : ℚ) * (X ^ 4 * f) + C (256 : ℚ) * (X ^ 6 * f) := by
    rw [show (C (256 : ℚ) : PowerSeries ℚ) = 256 from map_ofNat C 256]
    ring
  have hR : (1 + 19 * X ^ 2 + 19 * X ^ 3 - 20 * X ^ 4 + 236 * X ^ 5 : PowerSeries ℚ) =
      1 + C (19 : ℚ) * X ^ 2 + C (19 : ℚ) * X ^ 3 - C (20 : ℚ) * X ^ 4 + C (236 : ℚ) * X ^ 5 := by
    simp only [map_ofNat]
  rw [hL, hR]
  ext n
  simp only [hf, map_sub, map_add, coeff_mk, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow,
    coeff_one]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := vals
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5] <;> norm_num
  · have hq : ((a n : ℤ) : ℚ) = (a (n - 2) : ℚ) + 256 * a (n - 4) - 256 * a (n - 6) := by
      exact_mod_cast rec n (by omega)
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega)]
    push_cast at hq ⊢
    linarith

theorem odd_form (n : ℕ) (hn : Odd n) :
    (a n : ℚ) = 256 ^ (⌊((n : ℚ) / 4 : ℚ)⌋).toNat * ((((n - 1) / 2 + 1) % 2 : ℕ) : ℚ) +
      20 * 256 ^ (⌊((n : ℚ) / 4 : ℚ)⌋).toNat * (((n - 1) / 2 % 2 : ℕ) : ℚ) - 1 := by
  rw [fl n]
  have ho := Nat.odd_iff.mp hn
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rw [show (4 * k + 1) / 4 = k by omega, show ((4 * k + 1 - 1) / 2 + 1) % 2 = 1 by omega,
      show (4 * k + 1 - 1) / 2 % 2 = 0 by omega]
    have := v1 k
    have e : ((a (4 * k + 1) + 1 : ℕ) : ℚ) = ((256 ^ k : ℕ) : ℚ) := by rw [this]
    push_cast at e ⊢
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rw [show (4 * k + 3) / 4 = k by omega, show ((4 * k + 3 - 1) / 2 + 1) % 2 = 0 by omega,
      show (4 * k + 3 - 1) / 2 % 2 = 1 by omega]
    have := v3 k
    have e : ((a (4 * k + 3) + 1 : ℕ) : ℚ) = ((20 * 256 ^ k : ℕ) : ℚ) := by rw [this]
    push_cast at e ⊢
    linarith

theorem even_form (n : ℕ) (hn : Even n) :
    (a n : ℚ) = 256 ^ (⌊((n : ℚ) / 4 : ℚ)⌋).toNat * (((n / 2 + 1) % 2 : ℕ) : ℚ) +
      20 * 256 ^ (⌊((n : ℚ) / 4 : ℚ)⌋).toNat * ((n / 2 % 2 : ℕ) : ℚ) := by
  rw [fl n]
  have he := Nat.even_iff.mp hn
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
    rw [show 4 * k / 4 = k by omega, show (4 * k / 2 + 1) % 2 = 1 by omega,
      show 4 * k / 2 % 2 = 0 by omega, v0]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    rw [show (4 * k + 2) / 4 = k by omega, show ((4 * k + 2) / 2 + 1) % 2 = 0 by omega,
      show (4 * k + 2) / 2 % 2 = 1 by omega, v2]
    push_cast
    ring

end A267058Proof

open OMA.S_oeis_a267058 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267058.main :=
  ⟨A267058Proof.rec, A267058Proof.gf, A267058Proof.odd_form, A267058Proof.even_form⟩
