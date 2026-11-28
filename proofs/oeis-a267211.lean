import OMAStatements.S_oeis_a267211
import Mathlib

/-! # A267211: Rule 109 from one ON cell

Closed form for every cell: with `d = |i|`, the cell at step `t` is the background colour (ON on odd
steps) outside the light cone `d > t`; ON at the edge `d = t` on even steps; ON at `d = t - 1` when
`4 ∣ t`; and otherwise follows the period-12 pattern `#####...#.#.` read at `(4t + 6 - d) mod 12`.
The closed form depends only on `t mod 12`, `d mod 12` and how far `d` is from the edge, so each
induction step is a finite check. Summing it gives `a(n + 12) = a(n) + 14` for `n ≥ 2`, which yields
both conjectured formulas. -/

namespace A267211Proof
open OMA.S_oeis_a267211

/-- The repeating pattern `#####...#.#.`. -/
def Pr (k : ℕ) : Bool := decide (k < 5 ∨ k = 8 ∨ k = 10)

/-- A cell from `a = t mod 12`, `b = d mod 12` and the class `c` of `d`: 0 outside the light cone,
1 on its edge, 2 just inside the edge, 3 deeper. -/
def G (a b c : ℕ) : Bool :=
  if c = 0 then decide (a % 2 = 1)
  else if c = 1 then decide (a % 2 = 0)
  else if c = 2 ∧ a % 4 = 0 then true
  else Pr ((4 * a + 18 - b) % 12)

/-- The class of distance `j` at step `t`. -/
def cls (t j : ℕ) : ℕ := if t < j then 0 else if t = j then 1 else if t = j + 1 then 2 else 3

/-- The closed form: the cell at distance `j` from the start, after `t` steps. -/
def F (t j : ℕ) : Bool := G (t % 12) (j % 12) (cls t j)

def c0 (e : ℕ) : ℕ := if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else 3
def c1 (e : ℕ) : ℕ := if e ≤ 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else 3
def c2 (e : ℕ) : ℕ := if e ≤ 2 then 0 else if e = 3 then 1 else if e = 4 then 2 else 3

theorem key (a : ℕ) (ha : a < 12) (b : ℕ) (hb : b < 12) (e : ℕ) (he : e < 6)
    (hc : e = 0 ∨ 5 ≤ e ∨ a = (b + e - 1) % 12) :
    ruleOut 109 (G a b (c0 e)) (G a ((b + 1) % 12) (c1 e)) (G a ((b + 2) % 12) (c2 e)) =
      G ((a + 1) % 12) ((b + 1) % 12) (c0 e) := by
  revert hc
  revert e
  revert b
  revert a
  decide

theorem stepPos (t n : ℕ) :
    ruleOut 109 (F t n) (F t (n + 1)) (F t (n + 2)) = F (t + 1) (n + 1) := by
  unfold F
  have hb1 : (n + 1) % 12 = (n % 12 + 1) % 12 := by omega
  have hb2 : (n + 2) % 12 = (n % 12 + 2) % 12 := by omega
  have ha1 : (t + 1) % 12 = (t % 12 + 1) % 12 := by omega
  have hT : cls (t + 1) (n + 1) = cls t n := by unfold cls; split_ifs <;> omega
  rw [hb1, hb2, ha1, hT]
  have h0 : cls t n = c0 (if t < n then 0 else if t ≤ n + 3 then t - n + 1 else 5) := by
    unfold cls c0; split_ifs <;> omega
  have h1 : cls t (n + 1) = c1 (if t < n then 0 else if t ≤ n + 3 then t - n + 1 else 5) := by
    unfold cls c1; split_ifs <;> omega
  have h2 : cls t (n + 2) = c2 (if t < n then 0 else if t ≤ n + 3 then t - n + 1 else 5) := by
    unfold cls c2; split_ifs <;> omega
  rw [h0, h1, h2]
  apply key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem key3 (a : ℕ) (ha : a < 12) :
    ruleOut 109 (G a 1 3) (G a 0 3) (G a 1 3) = G ((a + 1) % 12) 0 3 := by
  revert a
  decide

theorem step0 (t : ℕ) : ruleOut 109 (F t 1) (F t 0) (F t 1) = F (t + 1) 0 := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · unfold F
    have ha1 : (t + 1) % 12 = (t % 12 + 1) % 12 := by omega
    have e1 : cls t 1 = 3 := by
      rw [cls, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e0 : cls t 0 = 3 := by
      rw [cls, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have eT : cls (t + 1) 0 = 3 := by
      rw [cls, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [ha1, e1, e0, eT]
    exact key3 _ (Nat.mod_lt _ (by norm_num))

theorem rule_symm (l c r : Bool) : ruleOut 109 l c r = ruleOut 109 r c l := by
  cases l <;> cases c <;> cases r <;> decide

theorem cell_eq (t : ℕ) (i : ℤ) : cell 109 t i = F t i.natAbs := by
  induction t generalizing i with
  | zero =>
    rcases eq_or_ne i 0 with rfl | h
    · decide
    · have hp : 0 < i.natAbs := Int.natAbs_pos.mpr h
      simp [cell, F, G, cls, h, hp]
  | succ t ih =>
    show ruleOut 109 (cell 109 t (i - 1)) (cell 109 t i) (cell 109 t (i + 1)) = _
    rw [ih, ih, ih]
    rcases lt_trichotomy i 0 with h | rfl | h
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) := ⟨(-i - 1).toNat, by omega⟩
      have e1 : (i - 1).natAbs = n + 2 := by omega
      have e2 : i.natAbs = n + 1 := by omega
      have e3 : (i + 1).natAbs = n := by omega
      rw [e1, e2, e3, rule_symm]
      exact stepPos t n
    · simpa using step0 t
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = (n : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
      have e1 : (i - 1).natAbs = n := by omega
      have e2 : i.natAbs = n + 1 := by omega
      have e3 : (i + 1).natAbs = n + 2 := by omega
      rw [e1, e2, e3]
      exact stepPos t n

/-- 1 for ON, 0 for OFF. -/
def ind (b : Bool) : ℕ := if b then 1 else 0

/-- ON cells on one side of the start, after `t` steps. -/
def S (t : ℕ) : ℕ := ∑ k ∈ Finset.range t, ind (F t (k + 1))

theorem onCount_eq (t : ℕ) : onCount 109 t = ind (F t 0) + 2 * S t := by
  unfold onCount S
  have hc : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 109 t ((j : ℤ) - t) then 1 else 0) = ind (F t ((j : ℤ) - t).natAbs) := by
    intro j _
    rw [cell_eq]
    rfl
  rw [Finset.sum_congr rfl hc, show 2 * t + 1 = t + (t + 1) by ring, Finset.sum_range_add,
    Finset.sum_range_succ']
  have h1 : ∑ j ∈ Finset.range t, ind (F t ((j : ℤ) - t).natAbs) =
      ∑ k ∈ Finset.range t, ind (F t (k + 1)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have : (((t - 1 - j : ℕ) : ℤ) - t).natAbs = j + 1 := by omega
    rw [this]
  have h2 : ∀ k ∈ Finset.range t,
      ind (F t (((t + (k + 1) : ℕ) : ℤ) - t).natAbs) = ind (F t (k + 1)) := by
    intro k _
    have : (((t + (k + 1) : ℕ) : ℤ) - t).natAbs = k + 1 := by omega
    rw [this]
  have h3 : (((t + 0 : ℕ) : ℤ) - t).natAbs = 0 := by omega
  rw [h1, Finset.sum_congr rfl h2, h3]
  ring

theorem F_shift (t j : ℕ) (h : j + 2 ≤ t) : F (t + 12) j = F t j := by
  unfold F
  have h1 : (t + 12) % 12 = t % 12 := by omega
  have h2 : cls (t + 12) j = cls t j := by
    rw [cls, cls, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  rw [h1, h2]

def blk (x : ℕ) : ℕ := if x ≤ 11 then 3 else if x = 12 then 2 else 1
def blk2 (x : ℕ) : ℕ := if x = 0 then 2 else 1

theorem block (a : ℕ) (ha : a < 12) :
    ∑ x ∈ Finset.range 14, ind (G a ((a + 11 + x) % 12) (blk x)) =
      7 + ∑ x ∈ Finset.range 2, ind (G a ((a + 11 + x) % 12) (blk2 x)) := by
  revert a
  decide

theorem S_shift (t : ℕ) (ht : 2 ≤ t) : S (t + 12) = S t + 7 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  unfold S
  rw [show m + 2 + 12 = m + 14 by ring, Finset.sum_range_add, Finset.sum_range_add]
  have hA : ∀ k ∈ Finset.range m, ind (F (m + 14) (k + 1)) = ind (F (m + 2) (k + 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show m + 14 = (m + 2) + 12 by ring, F_shift _ _ (by omega)]
  have hB : ∀ x ∈ Finset.range 14, ind (F (m + 14) (m + x + 1)) =
      ind (G ((m + 2) % 12) (((m + 2) % 12 + 11 + x) % 12) (blk x)) := by
    intro x hx
    rw [Finset.mem_range] at hx
    unfold F
    have e1 : (m + 14) % 12 = (m + 2) % 12 := by omega
    have e2 : (m + x + 1) % 12 = ((m + 2) % 12 + 11 + x) % 12 := by omega
    have e3 : cls (m + 14) (m + x + 1) = blk x := by
      unfold cls blk
      split_ifs <;> omega
    rw [e1, e2, e3]
  have hC : ∀ x ∈ Finset.range 2, ind (F (m + 2) (m + x + 1)) =
      ind (G ((m + 2) % 12) (((m + 2) % 12 + 11 + x) % 12) (blk2 x)) := by
    intro x hx
    rw [Finset.mem_range] at hx
    unfold F
    have e2 : (m + x + 1) % 12 = ((m + 2) % 12 + 11 + x) % 12 := by omega
    have e3 : cls (m + 2) (m + x + 1) = blk2 x := by
      unfold cls blk2
      split_ifs <;> omega
    rw [e2, e3]
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, Finset.sum_congr rfl hC,
    block _ (Nat.mod_lt _ (by norm_num))]
  ring

theorem count_shift (t : ℕ) (ht : 2 ≤ t) : onCount 109 (t + 12) = onCount 109 t + 14 := by
  rw [onCount_eq, onCount_eq, S_shift t ht, F_shift t 0 (by omega)]
  ring

/-- The first 21 terms. -/
def L : List ℕ := [1, 1, 5, 2, 7, 7, 10, 5, 13, 12, 13, 11, 18, 15, 19, 16, 21, 21, 24, 19, 27]

theorem base (t : ℕ) (ht : t < 14) : ind (F t 0) + 2 * S t = L.getD t 0 := by
  revert t
  decide

theorem a_shift (t : ℕ) (ht : 2 ≤ t) : a (t + 12) = a t + 14 := by
  unfold a
  rw [count_shift t ht]
  push_cast
  ring

theorem aval (t : ℕ) (ht : t ≤ 20) : a t = ((L.getD t 0 : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge t 14 with h | h
  · unfold a
    rw [onCount_eq, base t h]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 12 := ⟨t - 12, by omega⟩
    rw [a_shift s (by omega)]
    have hs1 : 2 ≤ s := by omega
    have hs2 : s ≤ 8 := by omega
    unfold a
    rw [onCount_eq, base s (by omega)]
    interval_cases s <;> decide

theorem rec (n : ℕ) (hn : 8 ≤ n) : a n = a (n - 3) + a (n - 4) - a (n - 7) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 20
    · rw [aval n h, aval (n - 3) (by omega), aval (n - 4) (by omega), aval (n - 7) (by omega)]
      interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      rw [show m + 12 - 3 = (m - 3) + 12 by omega, show m + 12 - 4 = (m - 4) + 12 by omega,
        show m + 12 - 7 = (m - 7) + 12 by omega, a_shift m (by omega), a_shift (m - 3) (by omega),
        a_shift (m - 4) (by omega), a_shift (m - 7) (by omega)]
      have := ih m (by omega) (by omega)
      linarith

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℚ) =
    1 + X + 5 * X ^ 2 + X ^ 3 + 5 * X ^ 4 + X ^ 5 + 3 * X ^ 6 - 3 * X ^ 7 := by
  have hD : ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℚ) =
      1 - X ^ 3 - X ^ 4 + X ^ 7 := by ring
  have h5 : (5 : PowerSeries ℚ) = C (5 : ℚ) := (map_ofNat C 5).symm
  have h3 : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat C 3).symm
  rw [hD, h5, h3]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mk, coeff_mul_X_pow', coeff_X_pow,
    coeff_X, coeff_one, coeff_C]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [aval, L] <;> norm_num
  · have hq : ((a n : ℤ) : ℚ) = (a (n - 3) : ℚ) + a (n - 4) - a (n - 7) := by
      exact_mod_cast rec n h
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n - 2 ≠ 0 by omega),
      if_neg (show n - 4 ≠ 0 by omega), if_neg (show n - 6 ≠ 0 by omega),
      if_neg (show n - 7 ≠ 0 by omega)]
    linarith

end A267211Proof

open OMA.S_oeis_a267211 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267211.main := by
  refine ⟨fun n hn => ?_, A267211Proof.gf⟩
  exact_mod_cast A267211Proof.rec n hn
