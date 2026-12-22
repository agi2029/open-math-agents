import OMAStatements.S_mo_139346
import Mathlib

/-!
Proof of MO-139346 (Joseph 1985 Lemma 2.5 & Kashiwara 1993 Prop. 3.2.3).

Five sections:
1. Weight-ring algebra, cancellation of `1 - e^γ` (`γ ≠ 0`), the defining Demazure identity,
   `s_i`-invariance, idempotence and the projection formula.
2. Rank-2 braid relations (types `A_1 × A_1` and `A_2`, the latter via the `S_3` numerator).
3. Strings in a finite normal crystal: membership in `D_i S` through heads and depths, a
   characterisation of string heads by invariants, a sufficient test for the string property,
   and `ch(D_i S) = Δ_i(ch S)` under the string property.
4. Sharpness on the `sl_2` crystal `B(2)`.
5. The `sl_3` tableau crystals: explicit string heads in both directions, the six Demazure
   crystals as explicit sets, closure under `D_0` and `D_1`, and the string property for each.
-/

open OMA.S_mo_139346

namespace OMA.P_mo_139346

/-! ## Section 1: Weight ring and Demazure operator calculus -/

private lemma expWt_zero {r : ℕ} : expWt (0 : Fin r → ℤ) = 1 := rfl

private lemma expWt_mul {r : ℕ} (u v : Fin r → ℤ) : expWt u * expWt v = expWt (u + v) := by
  unfold expWt
  simpa using AddMonoidAlgebra.single_mul_single u v (1 : ℤ) (1 : ℤ)

private lemma expWt_neg_mul {r : ℕ} (u : Fin r → ℤ) : expWt (-u) * expWt u = 1 := by
  rw [expWt_mul, neg_add_cancel, expWt_zero]

private lemma expWt_mul_neg {r : ℕ} (u : Fin r → ℤ) : expWt u * expWt (-u) = 1 := by
  rw [expWt_mul, add_neg_cancel, expWt_zero]

private lemma expWt_ne_zero {r : ℕ} (u : Fin r → ℤ) : expWt u ≠ 0 := by
  simp [expWt]

private lemma pair_zero (R : RootPairing) (i : Fin R.r) : R.pair i 0 = 0 := by
  have := R.h_pair_smul i 0 0; simpa using this

private lemma pair_neg (R : RootPairing) (i : Fin R.r) (u : Fin R.r → ℤ) :
    R.pair i (-u) = -R.pair i u := by
  have h : -u = (-1 : ℤ) • u := by funext j; simp
  rw [h, R.h_pair_smul]; ring

private lemma pair_sub (R : RootPairing) (i : Fin R.r) (u v : Fin R.r → ℤ) :
    R.pair i (u - v) = R.pair i u - R.pair i v := by
  rw [sub_eq_add_neg, R.h_pair_add, pair_neg]; ring

private lemma reflWt_self (R : RootPairing) (i : Fin R.r) :
    reflWt R i (R.α i) = -R.α i := by
  unfold reflWt
  rw [R.h_pair_self]
  funext j; simp; ring

private lemma reflWt_neg (R : RootPairing) (i : Fin R.r) (u : Fin R.r → ℤ) :
    reflWt R i (-u) = -reflWt R i u := by
  unfold reflWt
  rw [pair_neg]
  funext j; simp; ring

private lemma reflWt_invol (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R i μ) = μ := by
  unfold reflWt
  rw [pair_sub, R.h_pair_smul, R.h_pair_self]
  funext j; simp; ring

private lemma reflOp_expWt (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    reflOp R i (expWt μ) = expWt (reflWt R i μ) := by
  simp [reflOp, expWt, reflAddHom]

private lemma reflOp_invol (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    reflOp R i (reflOp R i f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single μ c =>
    have hsingle : (AddMonoidAlgebra.single μ c : WeightRing R.r) = (c : ℤ) • expWt μ := by
      simp [expWt, AddMonoidAlgebra.smul_single']
    rw [hsingle, map_zsmul, map_zsmul, reflOp_expWt, reflOp_expWt, reflWt_invol]

private lemma demazureOp_expWt (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    demazureOp R i (expWt μ) = demazureBasis R i μ := by
  simp [demazureOp, expWt, AddMonoidAlgebra.coeffLinearEquiv, Finsupp.lsum_single]

private lemma one_sub_expWt_mul_eq_zero {r : ℕ} {γ : Fin r → ℤ} (hγ : γ ≠ 0)
    {h : WeightRing r} (hmul : ((1 : WeightRing r) - expWt γ) * h = 0) : h = 0 := by
  by_contra hne
  have hne' : h.coeff ≠ 0 := by
    intro h0; exact hne (AddMonoidAlgebra.coeff_eq_zero.mp h0)
  have hsup : h.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne'
  have hexj : ∃ j : Fin r, γ j ≠ 0 := by
    by_contra hall; push_neg at hall; exact hγ (funext hall)
  obtain ⟨j, hγj⟩ := hexj
  have hcoeff : ∀ μ : Fin r → ℤ, h.coeff μ = h.coeff (μ - γ) := by
    intro μ
    have hm := congr_arg (fun f : WeightRing r => f.coeff μ) hmul
    simp only [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, expWt,
      AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hm
    have h2 : -γ + μ = μ - γ := by abel
    rw [h2] at hm
    linarith
  rcases lt_or_gt_of_ne hγj with hlt | hgt
  · obtain ⟨μ₀, hμ₀, hmax⟩ := h.coeff.support.exists_max_image (fun μ => μ j) hsup
    have hnot : μ₀ - γ ∉ h.coeff.support := by
      intro hm
      have hle := hmax (μ₀ - γ) hm
      simp [Pi.sub_apply] at hle
      omega
    have h0 : h.coeff (μ₀ - γ) = 0 := Finsupp.notMem_support_iff.mp hnot
    have hnz : h.coeff μ₀ ≠ 0 := Finsupp.mem_support_iff.mp hμ₀
    exact hnz ((hcoeff μ₀).trans h0)
  · obtain ⟨μ₀, hμ₀, hmin⟩ := h.coeff.support.exists_min_image (fun μ => μ j) hsup
    have hnot : μ₀ - γ ∉ h.coeff.support := by
      intro hm
      have hle := hmin (μ₀ - γ) hm
      simp [Pi.sub_apply] at hle
      omega
    have h0 : h.coeff (μ₀ - γ) = 0 := Finsupp.notMem_support_iff.mp hnot
    have hnz : h.coeff μ₀ ≠ 0 := Finsupp.mem_support_iff.mp hμ₀
    exact hnz ((hcoeff μ₀).trans h0)

private lemma one_sub_expWt_cancel {r : ℕ} {γ : Fin r → ℤ} (hγ : γ ≠ 0)
    {x y : WeightRing r}
    (h : ((1 : WeightRing r) - expWt γ) * x = ((1 : WeightRing r) - expWt γ) * y) : x = y := by
  have hsub : ((1 : WeightRing r) - expWt γ) * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp (one_sub_expWt_mul_eq_zero hγ hsub)

private lemma telescoping_sub {r : ℕ} (μ α : Fin r → ℤ) (m : ℕ) :
    ((1 : WeightRing r) - expWt (-α)) *
      (∑ k ∈ Finset.range (m + 1), expWt (μ - (k : ℤ) • α)) =
      expWt μ - expWt (μ - ((m + 1 : ℕ) : ℤ) • α) := by
  induction m with
  | zero =>
    rw [zero_add, Finset.sum_range_one, sub_mul, one_mul, expWt_mul]
    congr 2 <;> funext j <;> simp <;> ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [sub_mul, one_mul, expWt_mul]
    have hshift : -α + (μ - ((m + 1 : ℕ) : ℤ) • α) = μ - ((m + 2 : ℕ) : ℤ) • α := by
      funext j; simp; ring
    rw [hshift]; ring

private lemma demazure_basis_identity (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureBasis R i μ =
      expWt μ - expWt (-R.α i) * reflOp R i (expWt μ) := by
  rw [reflOp_expWt, expWt_mul]
  unfold demazureBasis
  set n := R.pair i μ with hn_def
  by_cases hn0 : 0 ≤ n
  · rw [if_pos hn0]
    rw [telescoping_sub μ (R.α i) n.toNat]
    congr 2
    unfold reflWt
    rw [← hn_def]
    have htoNat : ((n.toNat + 1 : ℕ) : ℤ) = n + 1 := by
      have := Int.toNat_of_nonneg hn0; omega
    rw [htoNat]
    funext j; simp; ring
  · rw [if_neg hn0]
    by_cases hnm1 : n = -1
    · rw [if_pos hnm1, mul_zero]
      have heq : μ = -R.α i + reflWt R i μ := by
        unfold reflWt; rw [← hn_def, hnm1]; funext j; simp
      rw [← heq, sub_self]
    · rw [if_neg hnm1]
      have hnle : n ≤ -2 := by omega
      let m := (-n - 2).toNat
      have hm_eq : (-n - 1).toNat = m + 1 := by omega
      have hcast : ((m + 1 : ℕ) : ℤ) = -n - 1 := by
        have := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega); omega
      rw [hm_eq, mul_neg]
      have hsum_eq :
          ∑ k ∈ Finset.range (m + 1), expWt (μ + ((k + 1 : ℕ) : ℤ) • R.α i) =
          ∑ k ∈ Finset.range (m + 1), expWt ((μ + ((m + 1 : ℕ) : ℤ) • R.α i) - (k : ℤ) • R.α i) := by
        apply Finset.sum_bij (fun k _ => m - k)
        · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have := Finset.mem_range.mp hk₁
          have := Finset.mem_range.mp hk₂
          omega
        · intro k hk
          have hkr := Finset.mem_range.mp hk
          refine ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hkr := Finset.mem_range.mp hk
          congr 1; funext j; simp
          have : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := by omega
          rw [this]; ring
      rw [hsum_eq, telescoping_sub (μ + ((m + 1 : ℕ) : ℤ) • R.α i) (R.α i) m]
      have hbot : (μ + ((m + 1 : ℕ) : ℤ) • R.α i) - ((m + 1 : ℕ) : ℤ) • R.α i = μ := by
        funext j; simp
      have htop : μ + ((m + 1 : ℕ) : ℤ) • R.α i = -R.α i + reflWt R i μ := by
        unfold reflWt; rw [← hn_def, hcast]; funext j; simp; ring
      rw [hbot, htop]; ring

private lemma demazure_identity (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f =
      f - expWt (-R.α i) * reflOp R i f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add]
    rw [hx, hy]; ring
  | single μ c =>
    have hsingle : (AddMonoidAlgebra.single μ c : WeightRing R.r) = (c : ℤ) • expWt μ := by
      simp [expWt, AddMonoidAlgebra.smul_single']
    rw [hsingle, map_zsmul, map_zsmul, demazureOp_expWt, mul_smul_comm, mul_smul_comm, ← smul_sub,
        demazure_basis_identity R i μ]

private lemma reflOp_one_sub_a (R : RootPairing) (i : Fin R.r) :
    reflOp R i ((1 : WeightRing R.r) - expWt (-R.α i)) =
      -(expWt (R.α i) * ((1 : WeightRing R.r) - expWt (-R.α i))) := by
  rw [map_sub, map_one, reflOp_expWt, reflWt_neg, reflWt_self, neg_neg]
  rw [mul_sub, mul_one, expWt_mul_neg]; ring

private lemma reflOp_demazureOp (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    reflOp R i (demazureOp R i f) = demazureOp R i f := by
  have h1 := congr_arg (reflOp R i) (demazure_identity R i f)
  rw [map_mul, reflOp_one_sub_a, map_sub, map_mul, reflOp_expWt, reflWt_neg, reflWt_self,
      neg_neg, reflOp_invol] at h1
  have h2 := demazure_identity R i f
  have hmul : -(expWt (R.α i) * (((1 : WeightRing R.r) - expWt (-R.α i)) *
        reflOp R i (demazureOp R i f))) =
      -(expWt (R.α i) * (((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f)) := by
    calc -(expWt (R.α i) * (((1 : WeightRing R.r) - expWt (-R.α i)) *
            reflOp R i (demazureOp R i f)))
        = -(expWt (R.α i) * ((1 : WeightRing R.r) - expWt (-R.α i))) *
            reflOp R i (demazureOp R i f) := by ring
      _ = reflOp R i f - expWt (R.α i) * f := h1
      _ = -(expWt (R.α i) * (f - expWt (-R.α i) * reflOp R i f)) := by
          rw [mul_sub, ← mul_assoc, expWt_mul_neg, one_mul]; ring
      _ = -(expWt (R.α i) * (((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f)) := by
          rw [h2]
  have h3 := neg_injective hmul
  have h4 : ((1 : WeightRing R.r) - expWt (-R.α i)) * reflOp R i (demazureOp R i f) =
      ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f := by
    have := congr_arg (fun z => expWt (-R.α i) * z) h3
    simpa [← mul_assoc, expWt_neg_mul] using this
  exact one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne i)) h4

private lemma demazureOp_idem (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R i f) = demazureOp R i f := by
  apply one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne i))
  rw [demazure_identity R i (demazureOp R i f), reflOp_demazureOp R i f]
  ring

private lemma demazureOp_mul_of_inv (R : RootPairing) (i : Fin R.r) {f : WeightRing R.r}
    (hf : reflOp R i f = f) (g : WeightRing R.r) :
    demazureOp R i (f * g) = f * demazureOp R i g := by
  apply one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne i))
  rw [demazure_identity R i (f * g), map_mul, hf]
  have hg := demazure_identity R i g
  calc f * g - expWt (-R.α i) * (f * reflOp R i g)
      = f * (g - expWt (-R.α i) * reflOp R i g) := by ring
    _ = f * (((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i g) := by rw [← hg]
    _ = ((1 : WeightRing R.r) - expWt (-R.α i)) * (f * demazureOp R i g) := by ring

/-! ## Section 2: Rank-2 braid relations -/

private lemma reflWt_comm_of_zero (R : RootPairing) {i j : Fin R.r}
    (hij : R.pair j (R.α i) = 0) (hji : R.pair i (R.α j) = 0) (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R j μ) = reflWt R j (reflWt R i μ) := by
  unfold reflWt
  rw [pair_sub, R.h_pair_smul, hji, pair_sub, R.h_pair_smul, hij]
  funext k; simp; ring

private lemma reflOp_comm_of_zero (R : RootPairing) {i j : Fin R.r}
    (hij : R.pair j (R.α i) = 0) (hji : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    reflOp R i (reflOp R j f) = reflOp R j (reflOp R i f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single μ c =>
    have hs : (AddMonoidAlgebra.single μ c : WeightRing R.r) = (c : ℤ) • expWt μ := by
      simp [expWt, AddMonoidAlgebra.smul_single']
    rw [hs, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        reflOp_expWt, reflOp_expWt, reflOp_expWt, reflOp_expWt,
        reflWt_comm_of_zero R hij hji μ]

private lemma demazure_braid_A1A1 (R : RootPairing) {i j : Fin R.r}
    (hij : R.pair j (R.α i) = 0) (hji : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f) := by
  set a := expWt (-R.α i) with ha
  set b := expWt (-R.α j) with hb
  have hsia : reflOp R i b = b := by
    rw [hb, reflOp_expWt]; congr 1; unfold reflWt; rw [pair_neg, hji]; simp
  have hsjb : reflOp R j a = a := by
    rw [ha, reflOp_expWt]; congr 1; unfold reflWt; rw [pair_neg, hij]; simp
  have hb_inv : reflOp R i (1 - b) = 1 - b := by rw [map_sub, map_one, hsia]
  have ha_inv : reflOp R j (1 - a) = 1 - a := by rw [map_sub, map_one, hsjb]
  have h1 : (1 - a) * (1 - b) * demazureOp R i (demazureOp R j f) =
      f - a * reflOp R i f - b * reflOp R j f + a * b * reflOp R i (reflOp R j f) := by
    calc (1 - a) * (1 - b) * demazureOp R i (demazureOp R j f)
        = (1 - a) * demazureOp R i ((1 - b) * demazureOp R j f) := by
          rw [demazureOp_mul_of_inv R i hb_inv]; ring
      _ = (1 - a) * demazureOp R i (f - b * reflOp R j f) := by rw [demazure_identity R j f]
      _ = (f - b * reflOp R j f) - a * reflOp R i (f - b * reflOp R j f) :=
          demazure_identity R i _
      _ = f - a * reflOp R i f - b * reflOp R j f + a * b * reflOp R i (reflOp R j f) := by
          rw [map_sub, map_mul, hsia]; ring
  have h2 : (1 - a) * (1 - b) * demazureOp R j (demazureOp R i f) =
      f - a * reflOp R i f - b * reflOp R j f + a * b * reflOp R j (reflOp R i f) := by
    calc (1 - a) * (1 - b) * demazureOp R j (demazureOp R i f)
        = (1 - b) * demazureOp R j ((1 - a) * demazureOp R i f) := by
          rw [demazureOp_mul_of_inv R j ha_inv]; ring
      _ = (1 - b) * demazureOp R j (f - a * reflOp R i f) := by rw [demazure_identity R i f]
      _ = (f - a * reflOp R i f) - b * reflOp R j (f - a * reflOp R i f) :=
          demazure_identity R j _
      _ = f - a * reflOp R i f - b * reflOp R j f + a * b * reflOp R j (reflOp R i f) := by
          rw [map_sub, map_mul, hsjb]; ring
  have heq : (1 - a) * ((1 - b) * demazureOp R i (demazureOp R j f)) =
      (1 - a) * ((1 - b) * demazureOp R j (demazureOp R i f)) := by
    rw [← mul_assoc, ← mul_assoc, h1, h2, reflOp_comm_of_zero R hij hji f]
  exact one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne j))
    (one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne i)) heq)

private lemma reflWt_braid_A2 (R : RootPairing) {i j : Fin R.r}
    (hij : R.pair j (R.α i) = -1) (hji : R.pair i (R.α j) = -1) (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R j (reflWt R i μ)) = reflWt R j (reflWt R i (reflWt R j μ)) := by
  unfold reflWt
  simp only [pair_sub, R.h_pair_smul, R.h_pair_self, hij, hji]
  funext k; simp; ring

private lemma reflOp_braid_A2 (R : RootPairing) {i j : Fin R.r}
    (hij : R.pair j (R.α i) = -1) (hji : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    reflOp R i (reflOp R j (reflOp R i f)) = reflOp R j (reflOp R i (reflOp R j f)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single μ c =>
    have hs : (AddMonoidAlgebra.single μ c : WeightRing R.r) = (c : ℤ) • expWt μ := by
      simp [expWt, AddMonoidAlgebra.smul_single']
    rw [hs]
    simp only [map_zsmul, reflOp_expWt]
    rw [reflWt_braid_A2 R hij hji μ]

private lemma demazure_A2_numerator (R : RootPairing) {i j : Fin R.r}
    (hij : R.pair j (R.α i) = -1) (hji : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
      demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f := by
  set a := expWt (-R.α i) with ha
  set b := expWt (-R.α j) with hb
  have hab : expWt (-R.α i - R.α j) = a * b := by
    rw [show -R.α i - R.α j = (-R.α i) + (-R.α j) by funext k; simp; ring, expWt_mul]
  rw [hab]
  set d := (1 - a) * (1 - b) * (1 - a * b)
  set h₁ := demazureOp R i f
  set h₂ := demazureOp R j h₁
  set h₃ := demazureOp R i h₂
  -- Reflection actions on a, b, a*b
  have hsia : reflOp R i a = expWt (R.α i) := by
    rw [reflOp_expWt, reflWt_neg, reflWt_self, neg_neg]
  have hsib : reflOp R i b = a * b := by
    rw [reflOp_expWt, expWt_mul]; congr 1
    unfold reflWt; rw [pair_neg, hji]; funext k; simp; ring
  have hsiab : reflOp R i (a * b) = b := by
    rw [map_mul, hsia, hsib, ← mul_assoc, expWt_mul_neg, one_mul]
  have hsjb : reflOp R j b = expWt (R.α j) := by
    rw [reflOp_expWt, reflWt_neg, reflWt_self, neg_neg]
  have hsja : reflOp R j a = a * b := by
    rw [reflOp_expWt, expWt_mul]; congr 1
    unfold reflWt; rw [pair_neg, hij]; funext k; simp; ring
  have hsjab : reflOp R j (a * b) = a := by
    rw [map_mul, hsja, hsjb, mul_assoc, expWt_neg_mul, mul_one]
  -- Compute T := d * h₂
  let T : WeightRing R.r :=
    (1 - a * b) * (f - a * reflOp R i f) -
      b * (1 - a) * (reflOp R j f - (a * b) * reflOp R j (reflOp R i f))
  have hd_h2 : d * h₂ = T := by
    have h1 := demazure_identity R i f
    have h2 := demazure_identity R j h₁
    have hsj_h1 : (1 - a * b) * reflOp R j h₁ =
        reflOp R j f - (a * b) * reflOp R j (reflOp R i f) := by
      have := congr_arg (reflOp R j) h1
      rw [map_mul, map_sub, map_one, hsja, map_sub, map_mul, hsja] at this
      exact this
    calc d * h₂ = (1 - a) * (1 - a * b) * ((1 - b) * h₂) := by ring
      _ = (1 - a) * (1 - a * b) * (h₁ - b * reflOp R j h₁) := by rw [h2]
      _ = (1 - a * b) * ((1 - a) * h₁) - b * (1 - a) * ((1 - a * b) * reflOp R j h₁) := by ring
      _ = (1 - a * b) * (f - a * reflOp R i f) -
            b * (1 - a) * (reflOp R j f - (a * b) * reflOp R j (reflOp R i f)) := by
          rw [h1, hsj_h1]
  -- Compute s_i(d) = -expWt (R.α i) * d, hence a * s_i(d) = -d
  have ha_si_d : a * reflOp R i d = -d := by
    dsimp only [d]
    rw [map_mul, map_mul, map_sub, map_one, hsia, map_sub, map_one, hsib, map_sub, map_one, hsiab]
    calc a * ((1 - expWt (R.α i)) * (1 - a * b) * (1 - b))
        = (a - a * expWt (R.α i)) * (1 - b) * (1 - a * b) := by ring
      _ = (a - 1) * (1 - b) * (1 - a * b) := by rw [expWt_neg_mul]
      _ = -((1 - a) * (1 - b) * (1 - a * b)) := by ring
  -- Hence (1 - a) * (d * h₃) = T + a * a * reflOp R i T
  have hstep : (1 - a) * (d * h₃) = T + a * a * reflOp R i T := by
    have h3 := demazure_identity R i h₂
    have hsi_T : reflOp R i T = reflOp R i d * reflOp R i h₂ := by
      rw [← hd_h2, map_mul]
    calc (1 - a) * (d * h₃) = d * ((1 - a) * h₃) := by ring
      _ = d * (h₂ - a * reflOp R i h₂) := by rw [h3]
      _ = d * h₂ + (-d) * (a * reflOp R i h₂) := by ring
      _ = T + (a * reflOp R i d) * (a * reflOp R i h₂) := by rw [hd_h2, ha_si_d]
      _ = T + a * a * (reflOp R i d * reflOp R i h₂) := by ring
      _ = T + a * a * reflOp R i T := by rw [hsi_T]
  have hmain_eq : T + a * a * reflOp R i T = (1 - a) * weylSumA2 R i j f := by
    dsimp only [T, weylSumA2]
    have hsi_exp : reflOp R i
        ((1 - a * b) * (f - a * reflOp R i f) -
          b * (1 - a) * (reflOp R j f - (a * b) * reflOp R j (reflOp R i f))) =
        (1 - b) * (reflOp R i f - expWt (R.α i) * f) -
          (a * b) * (1 - expWt (R.α i)) *
            (reflOp R i (reflOp R j f) - b * reflOp R i (reflOp R j (reflOp R i f))) := by
      simp only [map_sub, map_mul, map_one, hsia, hsib, hsiab, reflOp_invol]
    rw [hsi_exp, ← ha, ← hb]
    have hcancel : a * expWt (R.α i) = 1 := expWt_neg_mul (R.α i)
    linear_combination (-a * (1 - b) * f + a ^ 2 * b *
      (reflOp R i (reflOp R j f) - b * reflOp R i (reflOp R j (reflOp R i f)))) * hcancel
  apply one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne i))
  exact hstep.trans hmain_eq
private lemma demazure_braid_A2 (R : RootPairing) {i j : Fin R.r}
    (hij : R.pair j (R.α i) = -1) (hji : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j (demazureOp R i f)) =
      demazureOp R j (demazureOp R i (demazureOp R j f)) := by
  have h1 := demazure_A2_numerator R hij hji f
  have h2 := demazure_A2_numerator R hji hij f
  have hsum_sym : weylSumA2 R j i f = weylSumA2 R i j f := by
    unfold weylSumA2
    rw [reflOp_braid_A2 R hji hij f]
    ring
  have hd_sym :
      (1 - expWt (-R.α j)) * (1 - expWt (-R.α i)) * (1 - expWt (-R.α j - R.α i)) =
      (1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j)) := by
    rw [show -R.α j - R.α i = -R.α i - R.α j by funext k; simp; ring]
    ring
  rw [hd_sym, hsum_sym] at h2
  have hαij_ne : -R.α i - R.α j ≠ 0 := by
    intro h
    have hp := congr_arg (R.pair i) h
    rw [pair_sub, pair_neg, R.h_pair_self, hji, pair_zero] at hp
    omega
  have heq : (1 - expWt (-R.α i)) * ((1 - expWt (-R.α j)) * ((1 - expWt (-R.α i - R.α j)) *
        demazureOp R i (demazureOp R j (demazureOp R i f)))) =
      (1 - expWt (-R.α i)) * ((1 - expWt (-R.α j)) * ((1 - expWt (-R.α i - R.α j)) *
        demazureOp R j (demazureOp R i (demazureOp R j f)))) := by
    calc _ = ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
              demazureOp R i (demazureOp R j (demazureOp R i f)) := by ring
      _ = weylSumA2 R i j f := h1
      _ = ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
            demazureOp R j (demazureOp R i (demazureOp R j f)) := h2.symm
      _ = _ := by ring
  exact one_sub_expWt_cancel hαij_ne
    (one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne j))
      (one_sub_expWt_cancel (neg_ne_zero.mpr (R.h_α_ne i)) heq))

/-! ## Section 3: Kashiwara crystals, `i`-strings, and the string property theorem -/

private lemma iterOpt_add {B : Type} (g : B → Option B) (m n : ℕ) (b : B) :
    iterOpt g (m + n) b = (iterOpt g m b).bind (iterOpt g n) := by
  induction m generalizing b with
  | zero => simp [iterOpt]
  | succ m ih =>
    rw [Nat.succ_add, iterOpt, iterOpt]
    cases hb : g b with
    | none => simp
    | some b' => simp [ih b']

private lemma iterOpt_e_iff_f {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B)
    (i : Fin R.r) (k : ℕ) (b b' : B) :
    iterOpt (C.e i) k b = some b' ↔ iterOpt (C.f i) k b' = some b := by
  induction k generalizing b b' with
  | zero => simp [iterOpt, eq_comm]
  | succ k ih =>
    rw [iterOpt, iterOpt_add (C.f i) k 1 b']
    constructor
    · intro h
      cases hb : C.e i b with
      | none => simp [hb] at h
      | some c =>
        simp [hb] at h
        have hfc : C.f i c = some b := (C.h_ef i b c).mp hb
        have hfk := (ih c b').mp h
        simp [hfk, iterOpt, hfc]
    · intro h
      cases hk : iterOpt (C.f i) k b' with
      | none => simp [hk] at h
      | some c =>
        simp [hk, iterOpt] at h
        have hec : C.e i b = some c := (C.h_ef i b c).mpr h
        have hek := (ih c b').mpr hk
        simp [hec, hek]

private lemma iterOpt_f_stats {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B)
    (i : Fin R.r) (k : ℕ) {b b' : B} (h : iterOpt (C.f i) k b = some b') :
    C.eps i b' = C.eps i b + k ∧
    C.phi i b = C.phi i b' + k ∧
    C.wt b' = C.wt b - (k : ℤ) • R.α i := by
  induction k generalizing b b' with
  | zero =>
    simp [iterOpt] at h; subst h; simp
  | succ k ih =>
    rw [iterOpt] at h
    cases hb : C.f i b with
    | none => simp [hb] at h
    | some c =>
      simp [hb] at h
      obtain ⟨he, hp, hw⟩ := ih h
      have hec := C.h_eps_f i b c hb
      have hpc := C.h_phi_f i b c hb
      have hwc := C.h_wt_f i b c hb
      refine ⟨by omega, by omega, ?_⟩
      rw [hw, hwc]; funext j; simp; ring

private lemma iterOpt_f_exists_of_le_phi {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B)
    (i : Fin R.r) (k : ℕ) (b : B) (hk : k ≤ C.phi i b) :
    ∃ b' : B, iterOpt (C.f i) k b = some b' := by
  induction k generalizing b with
  | zero => exact ⟨b, rfl⟩
  | succ k ih =>
    have hne : C.f i b ≠ none := by
      intro h0
      have := (C.h_phi_zero i b).mp h0
      omega
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hpc := C.h_phi_f i b c hc
    obtain ⟨b', hb'⟩ := ih c (by omega)
    exact ⟨b', by simp [iterOpt, hc, hb']⟩

private lemma iterOpt_e_exists_of_le_eps {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B)
    (i : Fin R.r) (k : ℕ) (b : B) (hk : k ≤ C.eps i b) :
    ∃ b' : B, iterOpt (C.e i) k b = some b' := by
  induction k generalizing b with
  | zero => exact ⟨b, rfl⟩
  | succ k ih =>
    have hne : C.e i b ≠ none := by
      intro h0
      have := (C.h_eps_zero i b).mp h0
      omega
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hfc := (C.h_ef i b c).mp hc
    have hec := C.h_eps_f i c b hfc
    obtain ⟨b', hb'⟩ := ih c (by omega)
    exact ⟨b', by simp [iterOpt, hc, hb']⟩

private lemma stringHead_spec {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B)
    (i : Fin R.r) (b : B) :
    iterOpt (C.e i) (C.eps i b) b = some (stringHead C i b) ∧
    iterOpt (C.f i) (C.eps i b) (stringHead C i b) = some b ∧
    C.eps i (stringHead C i b) = 0 ∧
    C.e i (stringHead C i b) = none ∧
    C.phi i (stringHead C i b) = C.eps i b + C.phi i b ∧
    R.pair i (C.wt (stringHead C i b)) = (C.phi i (stringHead C i b) : ℤ) := by
  obtain ⟨h, hh⟩ := iterOpt_e_exists_of_le_eps C i (C.eps i b) b le_rfl
  have hhd : stringHead C i b = h := by simp [stringHead, hh]
  rw [hhd]
  have hf := (iterOpt_e_iff_f C i (C.eps i b) b h).mp hh
  obtain ⟨he, hp, _⟩ := iterOpt_f_stats C i (C.eps i b) hf
  have he0 : C.eps i h = 0 := by omega
  have he_none : C.e i h = none := (C.h_eps_zero i h).mpr he0
  have hpair := C.h_pair i h
  rw [he0] at hpair
  exact ⟨hh, hf, he0, he_none, by omega, by omega⟩

private lemma stringHead_eq_of_iterF {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B)
    (i : Fin R.r) (k : ℕ) {b b' : B} (h : iterOpt (C.f i) k b = some b') :
    stringHead C i b' = stringHead C i b := by
  obtain ⟨he, _, _⟩ := iterOpt_f_stats C i k h
  obtain ⟨hh, _, _, _, _, _⟩ := stringHead_spec C i b
  have h1 : iterOpt (C.e i) (C.eps i b') b' = some (stringHead C i b) := by
    rw [he, show C.eps i b + k = k + C.eps i b by omega, iterOpt_add]
    have hback := (iterOpt_e_iff_f C i k b' b).mpr h
    simp [hback, hh]
  simp [stringHead, h1]

private lemma stringHead_idem {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B)
    (i : Fin R.r) (b : B) :
    stringHead C i (stringHead C i b) = stringHead C i b := by
  obtain ⟨_, _, he0, _, _, _⟩ := stringHead_spec C i b
  show (iterOpt (C.e i) (C.eps i (stringHead C i b)) (stringHead C i b)).getD
    (stringHead C i b) = stringHead C i b
  rw [he0]; rfl

private lemma mem_iString_iff_head {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (x b : B) :
    x ∈ iString C i b ↔ stringHead C i x = stringHead C i b := by
  simp [iString]

private lemma head_mem_iString {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) :
    stringHead C i b ∈ iString C i b := by
  rw [mem_iString_iff_head, stringHead_idem]

private lemma self_mem_iString {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) :
    b ∈ iString C i b := by
  rw [mem_iString_iff_head]

private lemma crystalChar_iString {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) :
    crystalChar C (iString C i b) = demazureBasis R i (C.wt (stringHead C i b)) := by
  set h := stringHead C i b with hh_def
  obtain ⟨_, _, he0, _, _, hpair⟩ := stringHead_spec C i b
  set n := C.phi i h with hn_def
  have hpair_n : R.pair i (C.wt h) = (n : ℤ) := hpair
  unfold demazureBasis crystalChar
  rw [hpair_n, if_pos (Nat.cast_nonneg n), Int.toNat_natCast]
  symm
  apply Finset.sum_bij (fun k hk => (iterOpt (C.f i) k h).getD h)
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨y, hy⟩ := iterOpt_f_exists_of_le_phi C i k h hkn
    rw [mem_iString_iff_head]
    simp only [hy, Option.getD_some]
    rw [stringHead_eq_of_iterF C i k hy, stringHead_idem]
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have h2 : k₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
    obtain ⟨y₁, hy₁⟩ := iterOpt_f_exists_of_le_phi C i k₁ h h1
    obtain ⟨y₂, hy₂⟩ := iterOpt_f_exists_of_le_phi C i k₂ h h2
    simp only [hy₁, hy₂, Option.getD_some] at heq
    subst heq
    have s1 := (iterOpt_f_stats C i k₁ hy₁).1
    have s2 := (iterOpt_f_stats C i k₂ hy₂).1
    omega
  · intro x hx
    rw [mem_iString_iff_head] at hx
    obtain ⟨_, hfx, _, _, _, _⟩ := stringHead_spec C i x
    rw [hx, ← hh_def] at hfx
    have hkle : C.eps i x ≤ n := by
      have hp := (iterOpt_f_stats C i (C.eps i x) hfx).2.1
      omega
    refine ⟨C.eps i x, Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), ?_⟩
    simp [hfx]
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨y, hy⟩ := iterOpt_f_exists_of_le_phi C i k h hkn
    simp only [hy, Option.getD_some]
    rw [(iterOpt_f_stats C i k hy).2.2]

private lemma mem_demazureSub {R : RootPairing} {B : Type} [Fintype B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (y : B) :
    y ∈ demazureSub C i S ↔ ∃ x ∈ S, ∃ k : ℕ, iterOpt (C.f i) k x = some y := by
  classical
  unfold demazureSub
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma demazureSub_subset {R : RootPairing} {B : Type} [Fintype B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) :
    S ⊆ demazureSub C i S := by
  intro x hx
  exact (mem_demazureSub C i S x).mpr ⟨x, hx, 0, rfl⟩

private lemma demazureSub_idem {R : RootPairing} {B : Type} [Fintype B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) :
    demazureSub C i (demazureSub C i S) = demazureSub C i S := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨y, hy, k₂, hk₂⟩ := (mem_demazureSub C i _ z).mp hz
    obtain ⟨x, hx, k₁, hk₁⟩ := (mem_demazureSub C i S y).mp hy
    refine (mem_demazureSub C i S z).mpr ⟨x, hx, k₁ + k₂, ?_⟩
    rw [iterOpt_add, hk₁, Option.bind_some, hk₂]
  · exact demazureSub_subset C i (demazureSub C i S)

/-- Membership in `D_i S` through string heads and depths. -/
private lemma mem_demazureSub_iff_head {R : RootPairing} {B : Type} [Fintype B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (y : B) :
    y ∈ demazureSub C i S ↔
      ∃ x ∈ S, stringHead C i x = stringHead C i y ∧ C.eps i x ≤ C.eps i y := by
  rw [mem_demazureSub]
  constructor
  · rintro ⟨x, hx, k, hk⟩
    refine ⟨x, hx, (stringHead_eq_of_iterF C i k hk).symm, ?_⟩
    have := (iterOpt_f_stats C i k hk).1
    omega
  · rintro ⟨x, hx, hhd, hle⟩
    refine ⟨x, hx, C.eps i y - C.eps i x, ?_⟩
    obtain ⟨_, hfx, _, _, _, _⟩ := stringHead_spec C i x
    obtain ⟨_, hfy, _, _, _, _⟩ := stringHead_spec C i y
    rw [hhd] at hfx
    have hsplit : C.eps i y = C.eps i x + (C.eps i y - C.eps i x) := by omega
    rw [hsplit, iterOpt_add, hfx, Option.bind_some] at hfy
    exact hfy

/-- A string head is characterised by any `e_i`-invariant map that fixes the `e_i`-maximal
elements. -/
private lemma stringHead_eq_of_invariant {R : RootPairing} {B : Type}
    (C : KashiwaraCrystal R B) (i : Fin R.r) (g : B → B)
    (hinv : ∀ b b', C.e i b = some b' → g b' = g b)
    (hfix : ∀ b, C.e i b = none → g b = b) (b : B) :
    stringHead C i b = g b := by
  have key : ∀ (k : ℕ) (x c : B), iterOpt (C.e i) k x = some c → g c = g x := by
    intro k
    induction k with
    | zero => intro x c h; simp [iterOpt] at h; rw [h]
    | succ k ih =>
      intro x c h
      rw [iterOpt] at h
      cases hx : C.e i x with
      | none => simp [hx] at h
      | some x' =>
        simp only [hx, Option.bind_some] at h
        rw [ih x' c h, hinv x x' hx]
  obtain ⟨hh, _, _, hnone, _, _⟩ := stringHead_spec C i b
  rw [← key _ _ _ hh, hfix _ hnone]

/-- A sufficient condition for the string property: each element of `S` lies either in an
`i`-string contained in `S`, or is a head alone in its string within `S`. -/
private lemma hasStringProp_of {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B)
    (h : ∀ x ∈ S, (∀ y : B, stringHead C i y = stringHead C i x → y ∈ S) ∨
      (stringHead C i x = x ∧ ∀ y ∈ S, stringHead C i y = stringHead C i x → y = x)) :
    HasStringProp C i S := by
  intro b
  by_cases hne : ∃ x ∈ S, stringHead C i x = stringHead C i b
  · obtain ⟨x, hxS, hxb⟩ := hne
    rcases h x hxS with hfull | ⟨hxh, huniq⟩
    · right; right
      ext y
      simp only [Finset.mem_inter, mem_iString_iff_head]
      constructor
      · exact fun hy => hy.2
      · intro hy; exact ⟨hfull y (hy.trans hxb.symm), hy⟩
    · right; left
      ext y
      simp only [Finset.mem_inter, mem_iString_iff_head, Finset.mem_singleton]
      constructor
      · rintro ⟨hyS, hy⟩
        rw [huniq y hyS (hy.trans hxb.symm), ← hxb, hxh]
      · rintro rfl
        refine ⟨?_, stringHead_idem C i b⟩
        rw [← hxb, hxh]; exact hxS
  · left
    ext y
    simp only [Finset.mem_inter, mem_iString_iff_head, Finset.notMem_empty, iff_false, not_and]
    intro hyS hy
    exact hne ⟨y, hyS, hy⟩

private lemma demazureSub_inter_of_stringProp {R : RootPairing} {B : Type}
    [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B)
    (hsp : HasStringProp C i S) (b : B) :
    demazureSub C i S ∩ iString C i b = ∅ ∨
    demazureSub C i S ∩ iString C i b = iString C i b := by
  rcases hsp b with hemp | hhead | hfull
  · left
    ext y
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hyD hyStr
    obtain ⟨x, hxS, k, hfk⟩ := (mem_demazureSub C i S y).mp hyD
    have hxStr : x ∈ iString C i b := by
      rw [mem_iString_iff_head] at hyStr ⊢
      rw [← stringHead_eq_of_iterF C i k hfk, hyStr]
    have hxInter : x ∈ S ∩ iString C i b := Finset.mem_inter.mpr ⟨hxS, hxStr⟩
    rw [hemp] at hxInter
    exact Finset.notMem_empty x hxInter
  · right
    apply Finset.Subset.antisymm Finset.inter_subset_right
    intro y hyStr
    refine Finset.mem_inter.mpr ⟨?_, hyStr⟩
    have hhS : stringHead C i b ∈ S := by
      have hm : stringHead C i b ∈ S ∩ iString C i b := by rw [hhead]; simp
      exact (Finset.mem_inter.mp hm).1
    rw [mem_iString_iff_head] at hyStr
    obtain ⟨_, hfy, _, _, _, _⟩ := stringHead_spec C i y
    rw [hyStr] at hfy
    exact (mem_demazureSub C i S y).mpr ⟨stringHead C i b, hhS, C.eps i y, hfy⟩
  · right
    apply Finset.Subset.antisymm Finset.inter_subset_right
    intro y hyStr
    refine Finset.mem_inter.mpr ⟨?_, hyStr⟩
    have hyS : y ∈ S := by
      have hm : y ∈ S ∩ iString C i b := by rwa [hfull]
      exact (Finset.mem_inter.mp hm).1
    exact demazureSub_subset C i S hyS

private lemma crystalChar_demazureSub_of_stringProp {R : RootPairing} {B : Type}
    [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B)
    (hsp : HasStringProp C i S) :
    crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S) := by
  let heads : Finset B := Finset.univ.image (stringHead C i)
  have hfib : ∀ T : Finset B,
      crystalChar C T = ∑ h ∈ heads, crystalChar C (T ∩ iString C i h) := by
    intro T
    unfold crystalChar
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := heads) (g := stringHead C i)
      (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))
      (fun b => expWt (C.wt b))]
    apply Finset.sum_congr rfl
    intro h hh
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hh
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_inter, mem_iString_iff_head, stringHead_idem]
  rw [hfib (demazureSub C i S), hfib S, map_sum]
  apply Finset.sum_congr rfl
  intro h _
  rcases hsp h with hemp | hhead | hfull
  · have hD : demazureSub C i S ∩ iString C i h = ∅ := by
      rcases demazureSub_inter_of_stringProp C i S hsp h with h1 | h1
      · exact h1
      · exfalso
        have hm : stringHead C i h ∈ demazureSub C i S ∩ iString C i h := by
          rw [h1]; exact head_mem_iString C i h
        obtain ⟨x, hxS, k, hfk⟩ := (mem_demazureSub C i S _).mp (Finset.mem_inter.mp hm).1
        have hxStr : x ∈ S ∩ iString C i h := by
          refine Finset.mem_inter.mpr ⟨hxS, ?_⟩
          rw [mem_iString_iff_head, ← stringHead_eq_of_iterF C i k hfk, stringHead_idem]
        rw [hemp] at hxStr; exact Finset.notMem_empty x hxStr
    rw [hD, hemp]; simp [crystalChar]
  · have hD : demazureSub C i S ∩ iString C i h = iString C i h := by
      apply Finset.Subset.antisymm Finset.inter_subset_right
      intro y hyStr
      refine Finset.mem_inter.mpr ⟨?_, hyStr⟩
      have hhS : stringHead C i h ∈ S := by
        have hm : stringHead C i h ∈ S ∩ iString C i h := by rw [hhead]; simp
        exact (Finset.mem_inter.mp hm).1
      rw [mem_iString_iff_head] at hyStr
      obtain ⟨_, hfy, _, _, _, _⟩ := stringHead_spec C i y
      rw [hyStr] at hfy
      exact (mem_demazureSub C i S y).mpr ⟨stringHead C i h, hhS, C.eps i y, hfy⟩
    rw [hD, hhead, crystalChar_iString]
    unfold crystalChar
    simp [demazureOp_expWt]
  · have hD : demazureSub C i S ∩ iString C i h = iString C i h := by
      apply Finset.Subset.antisymm Finset.inter_subset_right
      intro y hyStr
      exact Finset.mem_inter.mpr
        ⟨demazureSub_subset C i S (Finset.mem_inter.mp (hfull ▸ hyStr)).1, hyStr⟩
    rw [hD, hfull, crystalChar_iString]
    rw [← demazureOp_expWt R i (C.wt (stringHead C i h))]
    exact (demazureOp_idem R i _).symm

private lemma highestWeight_hasStringProp {R : RootPairing} {B : Type}
    [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) {u : B} (hu : ∀ i, C.e i u = none) (i : Fin R.r) :
    HasStringProp C i {u} := by
  have hhd : stringHead C i u = u := by
    have he0 : C.eps i u = 0 := (C.h_eps_zero i u).mp (hu i)
    show (iterOpt (C.e i) (C.eps i u) u).getD u = u
    rw [he0]; rfl
  apply hasStringProp_of
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst hx
  right
  refine ⟨hhd, fun y hy _ => Finset.mem_singleton.mp hy⟩

private lemma stringChain_sound {R : RootPairing} {B : Type}
    [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (w : List (Fin R.r)) (S : Finset B)
    (hchain : StringChain C w S) :
    S ⊆ iterDemazureSub C w S ∧
    crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S) := by
  induction w generalizing S with
  | nil => exact ⟨Finset.Subset.rfl, rfl⟩
  | cons i ws ih =>
    obtain ⟨hsp, hrest⟩ := hchain
    obtain ⟨hsub, hch⟩ := ih (demazureSub C i S) hrest
    exact ⟨Finset.Subset.trans (demazureSub_subset C i S) hsub,
      hch.trans (by rw [crystalChar_demazureSub_of_stringProp C i S hsp]; rfl)⟩

/-- If the string property holds in every direction for every set `D_w S₀`, then it holds
along every word. -/
private lemma stringChain_of_all {R : RootPairing} {B : Type}
    [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (S₀ : Finset B)
    (hall : ∀ (w : List (Fin R.r)) (i : Fin R.r), HasStringProp C i (iterDemazureSub C w S₀))
    (w : List (Fin R.r)) : StringChain C w S₀ := by
  have key : ∀ (w p : List (Fin R.r)), StringChain C w (iterDemazureSub C p S₀) := by
    intro w
    induction w with
    | nil => intro p; trivial
    | cons i ws ih =>
      intro p
      refine ⟨hall p i, ?_⟩
      have h := ih (p ++ [i])
      have hcomp : ∀ (q : List (Fin R.r)) (T : Finset B),
          iterDemazureSub C (q ++ [i]) T = demazureSub C i (iterDemazureSub C q T) := by
        intro q
        induction q with
        | nil => intro T; rfl
        | cons j qs ihq => intro T; exact ihq _
      rw [hcomp] at h
      exact h
  exact key w []

/-! ## Section 4: Sharpness counterexample (`B(2)`) and concrete `A_2` verification (`B(ω_1)`) -/

private lemma sl2_sharpness :
    ¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) ∧
    crystalChar sl2Crystal2
      (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
    demazureOp sl2RootPairing ⟨0, by decide⟩
      (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3))) := by
  constructor
  · unfold HasStringProp
    decide
  · intro heq
    have hD : demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext x
      rw [mem_demazureSub]
      simp only [Finset.mem_singleton, Finset.mem_insert, exists_eq_left]
      fin_cases x
      · constructor
        · rintro ⟨k, hk⟩
          have h1 := (iterOpt_f_stats sl2Crystal2 _ k hk).1
          change (0 : ℕ) = 1 + k at h1
          omega
        · rintro (h | h) <;> exact absurd h (by decide)
      · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, rfl⟩⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨1, by decide⟩⟩
    rw [hD] at heq
    unfold crystalChar at heq
    rw [Finset.sum_pair (by decide), Finset.sum_singleton, demazureOp_expWt] at heq
    have hp : sl2RootPairing.pair ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩) = 0 := by
      show (2 : ℤ) - 2 * ((1 : ℕ) : ℤ) = 0
      norm_num
    have hb : demazureBasis sl2RootPairing ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩) =
        expWt (sl2Crystal2.wt ⟨1, by decide⟩) := by
      simp only [demazureBasis]
      rw [hp]
      simp
    rw [hb] at heq
    exact expWt_ne_zero _ (add_eq_left.mp heq)

/-! ## Section 5: the `sl_3` tableau crystals: the string property for every Demazure crystal -/

section SL3

variable {a b : ℕ}

private lemma tab_bounds (t : SL3Tab a b) :
    t.1.2.2 ≤ b ∧ t.1.2.1 ≤ a ∧ t.1.1 + t.1.2.1 ≤ a + t.1.2.2 := by
  have ht := t.2
  simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, true_and, and_true] at ht
  omega

private lemma tab_ext {s t : SL3Tab a b} :
    s = t ↔ s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2.1 ∧ s.1.2.2 = t.1.2.2 := by
  rw [Subtype.ext_iff, Prod.ext_iff, Prod.ext_iff]

/-- The tableau with coordinates `(x, y, z)`. -/
private def mkTab (a b x y z : ℕ) (h : z ≤ b ∧ y ≤ a ∧ x + y ≤ a + z) : SL3Tab a b :=
  ⟨(x, y, z), by
    simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, true_and, and_true] <;>
    omega⟩

private lemma a2_cases (i : Fin a2RootPairing.r) : i = a2i0 ∨ i = a2i1 := by
  obtain ⟨i, hi⟩ := i
  change i < 2 at hi
  rcases i with _ | _ | i
  · left; rfl
  · right; rfl
  · omega

private lemma eps0_eq (t : SL3Tab a b) : (sl3Crystal a b).eps a2i0 t = t.1.1 := rfl
private lemma eps1_eq (t : SL3Tab a b) :
    (sl3Crystal a b).eps a2i1 t = t.1.2.1 + (t.1.2.2 - t.1.1) := rfl
private lemma e0_eq (t : SL3Tab a b) : (sl3Crystal a b).e a2i0 t = sl3E0 a b t := rfl
private lemma e1_eq (t : SL3Tab a b) : (sl3Crystal a b).e a2i1 t = sl3E1 a b t := rfl

/-- Head of the `0`-string: all `2`s of row 1 turned into `1`s. -/
private def head0 (t : SL3Tab a b) : SL3Tab a b :=
  mkTab a b 0 t.1.2.1 t.1.2.2 (by have := tab_bounds t; omega)

/-- Head of the `1`-string: `(x₂ + x₃, 0, min x₂ y₃)`. -/
private def head1 (t : SL3Tab a b) : SL3Tab a b :=
  mkTab a b (t.1.1 + t.1.2.1) 0 (t.1.2.2 - (t.1.2.2 - t.1.1)) (by have := tab_bounds t; omega)

private lemma head0_eq (t : SL3Tab a b) : stringHead (sl3Crystal a b) a2i0 t = head0 t := by
  apply stringHead_eq_of_invariant (sl3Crystal a b) a2i0 head0 _ _ t
  · intro s s' h
    rw [e0_eq] at h
    unfold sl3E0 at h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    rfl
  · intro s h
    rw [e0_eq] at h
    unfold sl3E0 at h
    split_ifs at h with h1
    rw [tab_ext]
    simp only [head0, mkTab, true_and, and_true] <;>
    omega

private lemma head1_eq (t : SL3Tab a b) : stringHead (sl3Crystal a b) a2i1 t = head1 t := by
  apply stringHead_eq_of_invariant (sl3Crystal a b) a2i1 head1 _ _ t
  · intro s s' h
    rw [e1_eq] at h
    unfold sl3E1 at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      rw [tab_ext]; simp only [head1, mkTab, true_and, and_true] <;> omega
    · obtain rfl := Option.some.inj h
      rw [tab_ext]; simp only [head1, mkTab, true_and, and_true] <;> omega
  · intro s h
    rw [e1_eq] at h
    unfold sl3E1 at h
    split_ifs at h with h1 h2
    rw [tab_ext]
    simp only [head1, mkTab, true_and, and_true] <;>
    omega

/-- `D_0 {u}`: the tableaux with no `3` (`x₃ = y₃ = 0`). -/
private def T0 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.1 = 0 ∧ t.1.2.2 = 0)
/-- `D_1 {u}`: row 1 all `1`s. -/
private def T1 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.1 = 0 ∧ t.1.2.1 = 0)
/-- `D_1 D_0 {u}`. -/
private def T01 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.2 = 0 ∨ t.1.1 = 0)
/-- `D_0 D_1 {u}`. -/
private def T10 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.1 = 0)

private lemma mem_T0 (t : SL3Tab a b) : t ∈ T0 a b ↔ t.1.2.1 = 0 ∧ t.1.2.2 = 0 := by
  simp [T0]
private lemma mem_T1 (t : SL3Tab a b) : t ∈ T1 a b ↔ t.1.1 = 0 ∧ t.1.2.1 = 0 := by
  simp [T1]
private lemma mem_T01 (t : SL3Tab a b) : t ∈ T01 a b ↔ t.1.2.2 = 0 ∨ t.1.1 = 0 := by
  simp [T01]
private lemma mem_T10 (t : SL3Tab a b) : t ∈ T10 a b ↔ t.1.2.1 = 0 := by
  simp [T10]

private lemma high_val : (sl3High a b).1 = (0, 0, 0) := rfl

private lemma D0_high : demazureSub (sl3Crystal a b) a2i0 {sl3High a b} = T0 a b := by
  ext t
  rw [mem_demazureSub_iff_head, mem_T0]
  constructor
  · rintro ⟨s, hs, hh, _⟩
    rw [Finset.mem_singleton] at hs
    subst hs
    rw [head0_eq, head0_eq, tab_ext] at hh
    simp only [head0, mkTab, high_val, true_and, and_true] at hh
    omega
  · intro ht
    refine ⟨sl3High a b, Finset.mem_singleton_self _, ?_, ?_⟩
    · rw [head0_eq, head0_eq, tab_ext]
      simp only [head0, mkTab, high_val, true_and, and_true] <;>
      omega
    · rw [eps0_eq, high_val]; exact Nat.zero_le _

private lemma D1_high : demazureSub (sl3Crystal a b) a2i1 {sl3High a b} = T1 a b := by
  ext t
  rw [mem_demazureSub_iff_head, mem_T1]
  constructor
  · rintro ⟨s, hs, hh, _⟩
    rw [Finset.mem_singleton] at hs
    subst hs
    rw [head1_eq, head1_eq, tab_ext] at hh
    simp only [head1, mkTab, high_val, true_and, and_true] at hh
    omega
  · intro ht
    refine ⟨sl3High a b, Finset.mem_singleton_self _, ?_, ?_⟩
    · rw [head1_eq, head1_eq, tab_ext]
      simp only [head1, mkTab, high_val, true_and, and_true] <;>
      omega
    · rw [eps1_eq, high_val]; exact Nat.zero_le _

private lemma D1_T0 : demazureSub (sl3Crystal a b) a2i1 (T0 a b) = T01 a b := by
  ext t
  rw [mem_demazureSub_iff_head, mem_T01]
  constructor
  · rintro ⟨s, hs, hh, _⟩
    rw [mem_T0] at hs
    rw [head1_eq, head1_eq, tab_ext] at hh
    simp only [head1, mkTab, true_and, and_true] at hh
    omega
  · intro ht
    have hb := tab_bounds t
    refine ⟨mkTab a b (t.1.1 + t.1.2.1) 0 0 (by omega), ?_, ?_, ?_⟩
    · rw [mem_T0]; simp only [mkTab, true_and, and_true] <;> omega
    · rw [head1_eq, head1_eq, tab_ext]
      simp only [head1, mkTab, true_and, and_true] <;>
      omega
    · rw [eps1_eq, eps1_eq]; simp only [mkTab, true_and, and_true] <;> omega

private lemma D0_T1 : demazureSub (sl3Crystal a b) a2i0 (T1 a b) = T10 a b := by
  ext t
  rw [mem_demazureSub_iff_head, mem_T10]
  constructor
  · rintro ⟨s, hs, hh, _⟩
    rw [mem_T1] at hs
    rw [head0_eq, head0_eq, tab_ext] at hh
    simp only [head0, mkTab, true_and, and_true] at hh
    omega
  · intro ht
    have hb := tab_bounds t
    refine ⟨mkTab a b 0 0 t.1.2.2 (by omega), ?_, ?_, ?_⟩
    · rw [mem_T1]; simp only [mkTab, true_and, and_true] <;> omega
    · rw [head0_eq, head0_eq, tab_ext]
      simp only [head0, mkTab, true_and, and_true] <;>
      omega
    · rw [eps0_eq, eps0_eq]; simp only [mkTab, true_and, and_true] <;> omega

private lemma D0_T01 : demazureSub (sl3Crystal a b) a2i0 (T01 a b) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro t
  rw [mem_demazureSub_iff_head]
  refine ⟨head0 t, ?_, ?_, ?_⟩
  · rw [mem_T01]; right; rfl
  · rw [head0_eq, head0_eq, tab_ext]; simp only [head0, mkTab, true_and, and_true] <;> omega
  · rw [eps0_eq]; simp only [head0, mkTab, true_and, and_true] <;> omega

private lemma D1_T10 : demazureSub (sl3Crystal a b) a2i1 (T10 a b) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro t
  rw [mem_demazureSub_iff_head]
  refine ⟨head1 t, ?_, ?_, ?_⟩
  · rw [mem_T10]; simp only [head1, mkTab]
  · rw [head1_eq, head1_eq, tab_ext]; simp only [head1, mkTab, true_and, and_true] <;> omega
  · rw [eps1_eq, eps1_eq]; simp only [head1, mkTab, true_and, and_true] <;> omega

private lemma demazureSub_univ {R : RootPairing} {B : Type} [Fintype B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) :
    demazureSub C i (Finset.univ : Finset B) = Finset.univ :=
  Finset.eq_univ_of_forall (fun x => demazureSub_subset C i _ (Finset.mem_univ x))

/-- The six Demazure crystals of `B(aω_1 + bω_2)`. -/
private def IsDem (S : Finset (SL3Tab a b)) : Prop :=
  S = {sl3High a b} ∨ S = T0 a b ∨ S = T1 a b ∨ S = T01 a b ∨ S = T10 a b ∨ S = Finset.univ

private lemma isDem_demazureSub (i : Fin a2RootPairing.r) (S : Finset (SL3Tab a b))
    (hS : IsDem S) : IsDem (demazureSub (sl3Crystal a b) i S) := by
  have hT0 : T0 a b = demazureSub (sl3Crystal a b) a2i0 {sl3High a b} := D0_high.symm
  have hT1 : T1 a b = demazureSub (sl3Crystal a b) a2i1 {sl3High a b} := D1_high.symm
  have hT01 : T01 a b = demazureSub (sl3Crystal a b) a2i1 (T0 a b) := D1_T0.symm
  have hT10 : T10 a b = demazureSub (sl3Crystal a b) a2i0 (T1 a b) := D0_T1.symm
  unfold IsDem at hS ⊢
  rcases a2_cases i with rfl | rfl <;>
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl D0_high)
  · exact Or.inr (Or.inl (by rw [hT0, demazureSub_idem]))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl D0_T1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr D0_T01))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hT10, demazureSub_idem])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (demazureSub_univ _ _)))))
  · exact Or.inr (Or.inr (Or.inl D1_high))
  · exact Or.inr (Or.inr (Or.inr (Or.inl D1_T0)))
  · exact Or.inr (Or.inr (Or.inl (by rw [hT1, demazureSub_idem])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hT01, demazureSub_idem]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr D1_T10))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (demazureSub_univ _ _)))))

private lemma isDem_iter (w : List (Fin a2RootPairing.r)) :
    ∀ S : Finset (SL3Tab a b), IsDem S → IsDem (iterDemazureSub (sl3Crystal a b) w S) := by
  induction w with
  | nil => intro S hS; exact hS
  | cons i ws ih => intro S hS; exact ih _ (isDem_demazureSub i S hS)

private lemma high_e (i : Fin a2RootPairing.r) : (sl3Crystal a b).e i (sl3High a b) = none := by
  rcases a2_cases i with rfl | rfl
  · rw [e0_eq]; unfold sl3E0; simp [high_val]
  · rw [e1_eq]; unfold sl3E1; simp [high_val]

/-- `D_i S` keeps the `i`-string property of `S`. -/
private lemma hasStringProp_demazureSub {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) (hsp : HasStringProp C i S) :
    HasStringProp C i (demazureSub C i S) := by
  intro x
  rcases demazureSub_inter_of_stringProp C i S hsp x with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

private lemma sp_high (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i {sl3High a b} :=
  highestWeight_hasStringProp (sl3Crystal a b) high_e i

private lemma sp_univ (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i (Finset.univ : Finset (SL3Tab a b)) :=
  hasStringProp_of _ _ _ (fun _ _ => Or.inl (fun y _ => Finset.mem_univ y))

private lemma sp_T0_0 : HasStringProp (sl3Crystal a b) a2i0 (T0 a b) := by
  rw [← D0_high]; exact hasStringProp_demazureSub _ _ _ (sp_high _)

private lemma sp_T1_1 : HasStringProp (sl3Crystal a b) a2i1 (T1 a b) := by
  rw [← D1_high]; exact hasStringProp_demazureSub _ _ _ (sp_high _)

private lemma sp_T0_1 : HasStringProp (sl3Crystal a b) a2i1 (T0 a b) := by
  apply hasStringProp_of
  intro x hx
  rw [mem_T0] at hx
  right
  refine ⟨?_, ?_⟩
  · rw [head1_eq, tab_ext]; simp only [head1, mkTab, true_and, and_true] <;> omega
  · intro y hy hyx
    rw [mem_T0] at hy
    rw [head1_eq, head1_eq, tab_ext] at hyx
    simp only [head1, mkTab, true_and, and_true] at hyx
    rw [tab_ext]; omega

private lemma sp_T1_0 : HasStringProp (sl3Crystal a b) a2i0 (T1 a b) := by
  apply hasStringProp_of
  intro x hx
  rw [mem_T1] at hx
  right
  refine ⟨?_, ?_⟩
  · rw [head0_eq, tab_ext]; simp only [head0, mkTab, true_and, and_true] <;> omega
  · intro y hy hyx
    rw [mem_T1] at hy
    rw [head0_eq, head0_eq, tab_ext] at hyx
    simp only [head0, mkTab, true_and, and_true] at hyx
    rw [tab_ext]; omega

private lemma sp_T01_1 : HasStringProp (sl3Crystal a b) a2i1 (T01 a b) := by
  rw [← D1_T0]; exact hasStringProp_demazureSub _ _ _ sp_T0_1

private lemma sp_T10_0 : HasStringProp (sl3Crystal a b) a2i0 (T10 a b) := by
  rw [← D0_T1]; exact hasStringProp_demazureSub _ _ _ sp_T1_0

private lemma sp_T01_0 : HasStringProp (sl3Crystal a b) a2i0 (T01 a b) := by
  apply hasStringProp_of
  intro x hx
  rw [mem_T01] at hx
  by_cases hz : x.1.2.2 = 0
  · left
    intro y hyx
    rw [head0_eq, head0_eq, tab_ext] at hyx
    simp only [head0, mkTab, true_and, and_true] at hyx
    rw [mem_T01]; omega
  · right
    refine ⟨?_, ?_⟩
    · rw [head0_eq, tab_ext]; simp only [head0, mkTab, true_and, and_true] <;> omega
    · intro y hy hyx
      rw [mem_T01] at hy
      rw [head0_eq, head0_eq, tab_ext] at hyx
      simp only [head0, mkTab, true_and, and_true] at hyx
      rw [tab_ext]; omega

private lemma sp_T10_1 : HasStringProp (sl3Crystal a b) a2i1 (T10 a b) := by
  apply hasStringProp_of
  intro x hx
  rw [mem_T10] at hx
  by_cases hz : x.1.1 ≤ x.1.2.2
  · left
    intro y hyx
    have hby := tab_bounds y
    rw [head1_eq, head1_eq, tab_ext] at hyx
    simp only [head1, mkTab, true_and, and_true] at hyx
    rw [mem_T10]; omega
  · right
    refine ⟨?_, ?_⟩
    · rw [head1_eq, tab_ext]; simp only [head1, mkTab, true_and, and_true] <;> omega
    · intro y hy hyx
      rw [mem_T10] at hy
      rw [head1_eq, head1_eq, tab_ext] at hyx
      simp only [head1, mkTab, true_and, and_true] at hyx
      rw [tab_ext]; omega

private lemma sp_isDem (S : Finset (SL3Tab a b)) (hS : IsDem S) (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i S := by
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sp_high i
  · rcases a2_cases i with rfl | rfl
    · exact sp_T0_0
    · exact sp_T0_1
  · rcases a2_cases i with rfl | rfl
    · exact sp_T1_0
    · exact sp_T1_1
  · rcases a2_cases i with rfl | rfl
    · exact sp_T01_0
    · exact sp_T01_1
  · rcases a2_cases i with rfl | rfl
    · exact sp_T10_0
    · exact sp_T10_1
  · exact sp_univ i

private lemma sl3_stringProp (w : List (Fin a2RootPairing.r)) (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) :=
  sp_isDem _ (isDem_iter w _ (Or.inl rfl)) i

private lemma char_high :
    crystalChar (sl3Crystal a b) {sl3High a b} = expWt ![(a : ℤ), (b : ℤ)] := by
  unfold crystalChar
  rw [Finset.sum_singleton]
  congr 1

private lemma sl3_char (w : List (Fin a2RootPairing.r)) :
    StringChain (sl3Crystal a b) w {sl3High a b} ∧
    crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
      iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)]) := by
  have hch := stringChain_of_all (sl3Crystal a b) {sl3High a b} sl3_stringProp w
  refine ⟨hch, ?_⟩
  rw [(stringChain_sound (sl3Crystal a b) w _ hch).2, char_high]
  rfl

private lemma sl3_w0_010 :
    iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} = Finset.univ := by
  show demazureSub (sl3Crystal a b) a2i0
    (demazureSub (sl3Crystal a b) a2i1 (demazureSub (sl3Crystal a b) a2i0 {sl3High a b})) = _
  rw [D0_high, D1_T0, D0_T01]

private lemma sl3_w0_101 :
    iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} = Finset.univ := by
  show demazureSub (sl3Crystal a b) a2i1
    (demazureSub (sl3Crystal a b) a2i0 (demazureSub (sl3Crystal a b) a2i1 {sl3High a b})) = _
  rw [D1_high, D0_T1, D1_T10]

private lemma sl3_weyl :
    ((1 - expWt (-a2RootPairing.α a2i0)) * (1 - expWt (-a2RootPairing.α a2i1)) *
        (1 - expWt (-a2RootPairing.α a2i0 - a2RootPairing.α a2i1))) *
        crystalChar (sl3Crystal a b) Finset.univ =
      weylSumA2 a2RootPairing a2i0 a2i1 (expWt ![(a : ℤ), (b : ℤ)]) := by
  have hij : a2RootPairing.pair a2i1 (a2RootPairing.α a2i0) = -1 := rfl
  have hji : a2RootPairing.pair a2i0 (a2RootPairing.α a2i1) = -1 := rfl
  rw [← sl3_w0_010, (sl3_char [a2i0, a2i1, a2i0]).2]
  exact demazure_A2_numerator a2RootPairing hij hji _

end SL3

end OMA.P_mo_139346

open OMA.P_mo_139346 in
theorem OMA.solution : type_of% @OMA.S_mo_139346.main := by
  refine ⟨?_, ?_, ?_, sl2_sharpness, ?_⟩
  · intro R i f g
    exact ⟨demazure_identity R i f, reflOp_demazureOp R i f, demazureOp_idem R i f,
      fun hf => demazureOp_mul_of_inv R i hf g⟩
  · intro R i j f
    exact ⟨fun hij hji => demazure_braid_A1A1 R hij hji f,
      fun hij hji => ⟨demazure_A2_numerator R hij hji f, demazure_braid_A2 R hij hji f⟩⟩
  · intro R B _ _ C
    refine ⟨fun i S => ⟨demazureSub_subset C i S, demazureSub_idem C i S⟩,
      fun i S hsp => ⟨demazureSub_inter_of_stringProp C i S hsp,
        crystalChar_demazureSub_of_stringProp C i S hsp⟩,
      fun u hu i => highestWeight_hasStringProp C hu i,
      fun w S hch => stringChain_sound C w S hch⟩
  · intro a b
    exact ⟨fun w i => sl3_stringProp w i, fun w => sl3_char w, sl3_w0_010, sl3_w0_101, sl3_weyl⟩
