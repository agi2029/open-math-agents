import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1
import Mathlib

-- Step Erdos52.erdos_52.R1.H2.R1.H1: hypothesis H1 of reduction Erdos52.erdos_52.R1.H2.R1
-- Credit: @agi2029 (proof by Gemini 4 Neon)

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R1_H2_R1.H1 := by
  intro E P h_int ε hε0 hε1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_trans (one_div_pos.mpr hε0) hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  have hm1 : 1 ≤ m := hm_pos
  have hinv_lt : (1 : ℝ) / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos_real, mul_comm]
    exact (div_lt_iff₀ hε0).mp hm
  obtain ⟨A, hA_pos, hA⟩ := h_int m hm1
  have hA_real : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
  refine ⟨(A : ℝ)⁻¹, inv_pos.mpr hA_real, ?_⟩
  intro S M hP hE
  by_cases hS : S.card = 0
  · have h2e : (2 : ℝ) - ε ≠ 0 := by linarith
    simp [hS, Real.zero_rpow h2e]
  · have hS1_nat : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr hS
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS1_nat
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := by linarith
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos_real
    have hexp_lo : (S.card : ℝ) ^ ((2 : ℝ) + 1 / (m : ℝ)) < (E S : ℝ) :=
      lt_of_le_of_lt
        (Real.rpow_le_rpow_of_exponent_le hS1 (by linarith))
        hE
    have hpow_lt : ((S.card : ℝ) ^ ((2 : ℝ) + 1 / (m : ℝ))) ^ m < (E S : ℝ) ^ m :=
      pow_lt_pow_left₀ hexp_lo (Real.rpow_nonneg hS0 _) (Nat.ne_of_gt hm_pos)
    have hlhs : ((S.card : ℝ) ^ ((2 : ℝ) + 1 / (m : ℝ))) ^ m =
        ((S.card ^ (2 * m + 1) : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast ((S.card : ℝ) ^ ((2 : ℝ) + 1 / (m : ℝ))) m,
        ← Real.rpow_mul hS0]
      have heq : ((2 : ℝ) + 1 / (m : ℝ)) * (m : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by
        push_cast
        rw [add_mul, one_div_mul_cancel hm_ne]
      rw [heq, Real.rpow_natCast]
      push_cast
      rfl
    have hnat_lt : S.card ^ (2 * m + 1) < (E S) ^ m := by
      have hreal : ((S.card ^ (2 * m + 1) : ℕ) : ℝ) < (((E S) ^ m : ℕ) : ℝ) := by
        rw [← hlhs]
        simpa [Nat.cast_pow] using hpow_lt
      exact_mod_cast hreal
    have hnat_le : S.card ^ (2 * m - 1) ≤ (A * M) ^ m := hA S M hP hnat_lt
    have hreal_le : ((S.card : ℝ) ^ ((2 : ℝ) - 1 / (m : ℝ))) ^ m ≤ ((A : ℝ) * (M : ℝ)) ^ m := by
      have hrhs : ((S.card : ℝ) ^ ((2 : ℝ) - 1 / (m : ℝ))) ^ m =
          ((S.card ^ (2 * m - 1) : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast ((S.card : ℝ) ^ ((2 : ℝ) - 1 / (m : ℝ))) m,
          ← Real.rpow_mul hS0]
        have heq : ((2 : ℝ) - 1 / (m : ℝ)) * (m : ℝ) = ((2 * m - 1 : ℕ) : ℝ) := by
          have h2m : 1 ≤ 2 * m := by omega
          rw [Nat.cast_sub h2m]
          push_cast
          rw [sub_mul, one_div_mul_cancel hm_ne]
        rw [heq, Real.rpow_natCast]
        push_cast
        rfl
      rw [hrhs]
      have hcast : ((S.card ^ (2 * m - 1) : ℕ) : ℝ) ≤ (((A * M) ^ m : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      simpa [Nat.cast_pow, Nat.cast_mul] using hcast
    have hbase_le : (S.card : ℝ) ^ ((2 : ℝ) - 1 / (m : ℝ)) ≤ (A : ℝ) * (M : ℝ) :=
      le_of_pow_le_pow_left₀ (Nat.ne_of_gt hm_pos)
        (mul_nonneg (le_of_lt hA_real) (Nat.cast_nonneg M)) hreal_le
    have hstep_le : (S.card : ℝ) ^ ((2 : ℝ) - ε) ≤ (A : ℝ) * (M : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)) hbase_le
    calc
      (A : ℝ)⁻¹ * (S.card : ℝ) ^ ((2 : ℝ) - ε)
          ≤ (A : ℝ)⁻¹ * ((A : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_le (inv_nonneg.mpr (le_of_lt hA_real))
      _ = (M : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hA_real), one_mul]
