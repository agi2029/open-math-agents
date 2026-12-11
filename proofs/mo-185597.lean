import OMAStatements.S_mo_185597

open Module OMA.S_mo_185597

private lemma fixed_of_two_pow {k V : Type} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [Nontrivial V] (A : Module.End k V)
    (a : ℕ) (hA : A ^ (2 ^ a) = 1) : ∃ v : V, v ≠ 0 ∧ A v = v := by
  have : CharP (Module.End k V) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k V)).injective 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : (A - 1) ^ (2 ^ a) = 0 := by
    rw [sub_pow_char_pow_of_commute 2 a (Commute.one_right A), hA, one_pow, sub_self]
  by_contra! h
  have hi : Function.Injective (A - 1 : Module.End k V) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    exact h x hne (sub_eq_zero.mp hx)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpow : Function.Injective (((A - 1) ^ (2 ^ a) : Module.End k V) : V → V) := by
    have help : ∀ b : ℕ, Function.Injective (((A - 1) ^ b : Module.End k V) : V → V) := by
      intro b
      induction b with
      | zero =>
          rw [pow_zero]
          exact fun _ _ hxy => hxy
      | succ b ih =>
          rw [pow_succ]
          exact ih.comp hi
    exact help _
  rw [hn] at hpow
  exact hv (hpow rfl)

private lemma common_fixed {k V G : Type} [Field k] [CharP k 2] [Group G]
    [AddCommGroup V] [Module k V] [Nontrivial V] (ρ : Representation k G V)
    (r s : G) (e : ℕ) (hr : r ^ 4 = 1) (hs : s ^ 2 = r ^ e)
    (hrs : r * s = s * r ^ 3)
    (hgen : ∀ g : G, ∃ i : ℕ, g = r ^ i ∨ g = s * r ^ i) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let A := ρ r
  let B := ρ s
  have hA : A ^ 4 = 1 := by rw [← map_pow, hr, map_one]
  have hB : B ^ 2 = A ^ e := by rw [← map_pow, ← map_pow, hs]
  have hAB : A * B = B * A ^ 3 := by rw [← map_pow, ← map_mul, ← map_mul, hrs]
  let W := LinearMap.ker (A - 1)
  have hmem {v : V} : v ∈ W ↔ A v = v := by
    change A v - v = 0 ↔ _
    exact sub_eq_zero
  have hApow (v : V) (hv : A v = v) (i : ℕ) : (A ^ i) v = v := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, Module.End.mul_apply, hv, ih]
  obtain ⟨v, hv, hvA⟩ := fixed_of_two_pow A 2 hA
  have : Nontrivial W := ⟨⟨⟨v, hmem.mpr hvA⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  let BW : Module.End k W := B.restrict fun x hx => hmem.mpr <| by
    have he := congrArg (fun F : Module.End k V => F x) hAB
    simpa only [Module.End.mul_apply, hApow x (hmem.mp hx) 3] using he
  have hBW : BW ^ (2 ^ 1) = 1 := by
    ext x
    have he := congrArg (fun F : Module.End k V => F (x : V)) hB
    rw [hApow _ (hmem.mp x.property) e] at he
    change B (B (x : V)) = (x : V)
    simpa only [sq, Module.End.mul_apply] using he
  obtain ⟨w, hw, hwB⟩ := fixed_of_two_pow BW 1 hBW
  have hwA : A (w : V) = w := hmem.mp w.property
  have hwB' : B (w : V) = w := congrArg Subtype.val hwB
  refine ⟨w, fun h => hw (Subtype.ext h), ?_⟩
  intro g
  obtain ⟨i, rfl | rfl⟩ := hgen g
  · rw [map_pow]
    exact hApow _ hwA i
  · rw [map_mul, map_pow, Module.End.mul_apply]
    rw [hApow _ hwA i]
    exact hwB'

private lemma triangular_aux {k G : Type} [Field k] [CharP k 2] [Group G]
    (r s : G) (e : ℕ) (hr : r ^ 4 = 1) (hs : s ^ 2 = r ^ e) (hrs : r * s = s * r ^ 3)
    (hgen : ∀ g : G, ∃ i : ℕ, g = r ^ i ∨ g = s * r ^ i) (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank k V = n → ∀ ρ : Representation k G V,
        ∃ b : Basis (Fin n) k V, ∀ g i j, j ≤ i →
          b.repr (ρ g (b j)) i = if i = j then 1 else 0 := by
  induction n with
  | zero =>
      intro V _ _ _ hd ρ
      exact ⟨Module.finBasisOfFinrankEq k V hd, fun _ i => i.elim0⟩
  | succ n ih =>
      intro V _ _ _ hd ρ
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank k V)
      obtain ⟨v, hv, hfv⟩ := common_fixed ρ r s e hr hs hrs hgen
      let W : Submodule k V := k ∙ v
      have hW (g : G) : W ≤ W.comap (ρ g) := by
        intro x hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        change ρ g (a • v) ∈ W
        rw [map_smul, hfv]
        exact W.smul_mem a (Submodule.mem_span_singleton_self v)
      have hdW : finrank k (V ⧸ W) = n := by
        have h := W.finrank_quotient_add_finrank
        rw [show finrank k W = 1 from finrank_span_singleton hv, hd] at h
        omega
      obtain ⟨bQ, hbQ⟩ := ih (V ⧸ W) hdW (ρ.quotient W hW)
      let bW : Basis (Fin 1) k W :=
        (Basis.singleton (Fin 1) k).map (LinearEquiv.toSpanNonzeroSingleton k V v hv)
      let bSum := bW.sumQuot bQ
      let en : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
        finSumFinEquiv.trans (finCongr (Nat.one_add n))
      let b := bSum.reindex en
      have hen₀ : en (Sum.inl 0) = 0 := rfl
      have henₛ (i : Fin n) : en (Sum.inr i) = i.succ := by
        apply Fin.ext
        simp [en]
      have hrev₀ : en.symm 0 = Sum.inl 0 := by rw [← hen₀, Equiv.symm_apply_apply]
      have hrevₛ (i : Fin n) : en.symm i.succ = Sum.inr i := by
        rw [← henₛ, Equiv.symm_apply_apply]
      have hb₀ : b 0 = v := by
        simp only [b, Basis.reindex_apply, hrev₀, bSum, Basis.sumQuot_inl, bW,
          Basis.map_apply, Basis.singleton_apply]
        rw [LinearEquiv.toSpanNonzeroSingleton_one]
      refine ⟨b, ?_⟩
      intro g i j hij
      refine Fin.cases ?_ (fun j => ?_) j hij
      · intro _
        rw [hb₀, hfv, ← hb₀]
        simp [Finsupp.single_apply, eq_comm]
      · intro h
        refine Fin.cases ?_ (fun i => ?_) i h
        · intro h
          exact (Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos j) h)).elim
        · intro h
          have h' : j ≤ i := by simpa using h
          have hquot : W.mkQ (ρ g (b j.succ)) = ρ.quotient W hW g (bQ j) := by
            have hq : W.mkQ (b j.succ) = bQ j := by simp [b, bSum, hrevₛ]
            rw [← hq]
            rfl
          change b.repr (ρ g (b j.succ)) i.succ = _
          rw [show b.repr (ρ g (b j.succ)) i.succ =
              bQ.repr (W.mkQ (ρ g (b j.succ))) i by
            simp [b, bSum, hrevₛ]]
          rw [hquot, hbQ g i j h']
          simp

private abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

private def Relations {k : Type} [Field k] {n : ℕ} (e : ℕ) (A B : Mat k n) : Prop :=
  A ^ 4 = 1 ∧ B ^ 2 = A ^ e ∧ A * B = B * A ^ 3

private def cyclicPower {M : Type} [Monoid M] (A : M) (i : ZMod 4) : M :=
  A ^ i.val

private lemma cyclicPower_add {M : Type} [Monoid M] {A : M} (hA : A ^ 4 = 1)
    (i j : ZMod 4) : cyclicPower A (i + j) = cyclicPower A i * cyclicPower A j := by
  simp only [cyclicPower, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ hA).symm

private lemma cyclicPower_swap {M : Type} [Monoid M] {A B : M}
    (hA : A ^ 4 = 1) (hAB : A * B = B * A ^ 3) (i : ZMod 4) :
    cyclicPower A i * B = B * cyclicPower A (-i) := by
  have move (n : ℕ) : A ^ n * B = B * A ^ (3 * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, mul_assoc, hAB, ← mul_assoc, ih, mul_assoc, ← pow_add, Nat.mul_succ]
  unfold cyclicPower
  rw [move, pow_eq_pow_mod (3 * i.val) hA, ← ZMod.val_natCast]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val, show (3 : ZMod 4) = -1 by decide, neg_one_mul]

private lemma cyclicPower_coset_mul {M : Type} [Monoid M] {A B : M} {e : ℕ}
    (hA : A ^ 4 = 1) (hB : B ^ 2 = A ^ e) (hAB : A * B = B * A ^ 3) (i j : ZMod 4) :
    (B * cyclicPower A i) * (B * cyclicPower A j) = cyclicPower A (↑e + j - i) := by
  calc
    _ = B * (cyclicPower A i * B) * cyclicPower A j := by simp only [mul_assoc]
    _ = B ^ 2 * (cyclicPower A (-i) * cyclicPower A j) := by
      rw [cyclicPower_swap hA hAB, sq]
      simp only [mul_assoc]
    _ = cyclicPower A (↑e + j - i) := by
      rw [hB, show A ^ e = cyclicPower A (e : ZMod 4) by
        exact (pow_eq_pow_mod e hA).trans (congrArg (A ^ ·) (ZMod.val_natCast 4 e).symm),
        ← cyclicPower_add hA, ← cyclicPower_add hA]
      congr 1
      abel

private def dihedralMatrices {k : Type} [Field k] {n : ℕ}
    (A B : Mat k n) (h : Relations 0 A B) : DihedralGroup 4 →* Mat k n where
  toFun
    | .r i => cyclicPower A i
    | .sr i => B * cyclicPower A i
  map_one' := by change A ^ (0 : ZMod 4).val = 1; simp
  map_mul' := by
    rintro (i | i) (j | j)
    · exact cyclicPower_add h.1 i j
    · change B * cyclicPower A (j - i) = cyclicPower A i * (B * cyclicPower A j)
      rw [← mul_assoc, cyclicPower_swap h.1 h.2.2, mul_assoc, ← cyclicPower_add h.1]
      congr 2
      abel
    · change B * cyclicPower A (i + j) = (B * cyclicPower A i) * cyclicPower A j
      rw [cyclicPower_add h.1, mul_assoc]
    · change cyclicPower A (j - i) = (B * cyclicPower A i) * (B * cyclicPower A j)
      simpa using (cyclicPower_coset_mul h.1 h.2.1 h.2.2 i j).symm

private def quaternionMatrices {k : Type} [Field k] {n : ℕ}
    (A B : Mat k n) (h : Relations 2 A B) : QuaternionGroup 2 →* Mat k n where
  toFun
    | .a i => cyclicPower A i
    | .xa i => B * cyclicPower A i
  map_one' := by change A ^ (0 : ZMod 4).val = 1; simp
  map_mul' := by
    rintro (i | i) (j | j)
    · exact cyclicPower_add h.1 i j
    · change B * cyclicPower A (j - i) = cyclicPower A i * (B * cyclicPower A j)
      rw [← mul_assoc, cyclicPower_swap h.1 h.2.2, mul_assoc, ← cyclicPower_add h.1]
      congr 2
      abel
    · change B * cyclicPower A (i + j) = (B * cyclicPower A i) * cyclicPower A j
      rw [cyclicPower_add h.1, mul_assoc]
    · exact (cyclicPower_coset_mul h.1 h.2.1 h.2.2 i j).symm

private lemma dihedral_generators (g : DihedralGroup 4) :
    ∃ i : ℕ, g = (DihedralGroup.r 1) ^ i ∨ g = DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ i := by
  rcases g with i | i
  · exact ⟨i.val, Or.inl (by simp)⟩
  · exact ⟨i.val, Or.inr (by simp)⟩

private lemma quaternion_generators (g : QuaternionGroup 2) :
    ∃ i : ℕ, g = (QuaternionGroup.a 1) ^ i ∨ g = QuaternionGroup.xa 0 * (QuaternionGroup.a 1) ^ i := by
  rcases g with i | i
  · exact ⟨i.val, Or.inl (by simp [QuaternionGroup.a_one_pow])⟩
  · exact ⟨i.val, Or.inr (by simp [QuaternionGroup.a_one_pow])⟩

private lemma shear_zero {k : Type} [Zero k] [One k] : shear (0 : k) = 1 :=
  Matrix.one_fin_two.symm

private lemma shear_mul {k : Type} [Field k] (a b : k) :
    shear a * shear b = shear (a + b) := by
  simp [shear, add_comm]

private lemma shear_square {k : Type} [Field k] [CharP k 2] (a : k) :
    shear a ^ 2 = 1 := by
  rw [sq, shear_mul, ← two_mul, show (2 : k) = 0 from CharP.cast_eq_zero k 2, zero_mul,
    shear_zero]

private lemma unitriangular_fin_two {k : Type} [Field k] {A : Mat k 2}
    (h : Unitriangular A) : A = shear (A 0 1) := by
  conv_lhs => rw [Matrix.eta_fin_two A]
  rw [h.1 0, h.1 1, h.2 1 0 (by decide)]
  rfl

private lemma extend_intertwiner {G M : Type} [Group G] [Monoid M] {r s : G}
    (hgen : ∀ g : G, ∃ i : ℕ, g = r ^ i ∨ g = s * r ^ i)
    (ρ σ : G →* M) (P : M)
    (hr : P * ρ r = σ r * P) (hs : P * ρ s = σ s * P) :
    ∀ g, P * ρ g = σ g * P := by
  have hp (i : ℕ) : P * (ρ r) ^ i = (σ r) ^ i * P := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hr, pow_succ, mul_assoc]
  intro g
  obtain ⟨i, rfl | rfl⟩ := hgen g
  · simpa only [map_pow] using hp i
  · rw [map_mul, map_mul, map_pow, map_pow, ← mul_assoc, hs, mul_assoc, hp, mul_assoc]

private lemma isomorphic_iff_matrix {k G : Type} [Field k] [Group G] {r s : G}
    (hgen : ∀ g : G, ∃ i : ℕ, g = r ^ i ∨ g = s * r ^ i)
    (ρ σ : Representation k G (Fin 2 → k)) :
    Isomorphic ρ σ ↔ ∃ P : Mat k 2, P.det ≠ 0 ∧
      P * LinearMap.toMatrix' (ρ r) = LinearMap.toMatrix' (σ r) * P ∧
      P * LinearMap.toMatrix' (ρ s) = LinearMap.toMatrix' (σ s) * P := by
  let T : Module.End k (Fin 2 → k) ≃ₐ[k] Mat k 2 := LinearMap.toMatrixAlgEquiv'
  have mapEquiv (L : Module.End k (Fin 2 → k)) (g : G) :
      T L * LinearMap.toMatrix' (ρ g) = LinearMap.toMatrix' (σ g) * T L ↔
        L * ρ g = σ g * L := by
    change T L * T (ρ g) = T (σ g) * T L ↔ _
    rw [← map_mul, ← map_mul, T.injective.eq_iff]
  have invertibleEquiv (L : Module.End k (Fin 2 → k)) :
      (T L).det ≠ 0 ↔ Function.Injective L := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact ⟨fun h => LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot L).mp
      (by simpa using h.map T.symm.toMonoidHom)),
      fun h => ((LinearMap.isUnit_iff_ker_eq_bot L).mpr (LinearMap.ker_eq_bot.mpr h)).map
        T.toMonoidHom⟩
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨T f.toLinearMap, (invertibleEquiv _).mpr f.injective,
      (mapEquiv _ r).mpr (LinearMap.ext (hf r)),
      (mapEquiv _ s).mpr (LinearMap.ext (hf s))⟩
  · rintro ⟨P, hP, h₁, h₂⟩
    let L := T.symm P
    have hTL : T L = P := T.apply_symm_apply P
    have hL : Function.Injective L := (invertibleEquiv L).mp (by rwa [hTL])
    have hR : L * ρ r = σ r * L := (mapEquiv L r).mp (by rwa [hTL])
    have hS : L * ρ s = σ s * L := (mapEquiv L s).mp (by rwa [hTL])
    exact ⟨LinearEquiv.ofBijective L ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩,
      fun g v => LinearMap.congr_fun (extend_intertwiner hgen ρ σ L hR hS g) v⟩

private lemma shear_intertwiner {k : Type} [Field k] (P : Mat k 2) (a a' : k) :
    P * shear a = shear a' * P ↔
      a * P 1 0 = 0 ∧ a' * P 1 0 = 0 ∧ P 0 0 * a = a' * P 1 1 := by
  constructor
  · intro h
    have h₀₀ := congrArg (fun M : Mat k 2 => M 0 0) h
    have h₀₁ := congrArg (fun M : Mat k 2 => M 0 1) h
    have h₁₁ := congrArg (fun M : Mat k 2 => M 1 1) h
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two] at h₀₀ h₀₁ h₁₁
    exact ⟨mul_eq_zero.mpr h₁₁.symm, mul_eq_zero.mpr h₀₀,
      by linear_combination h₀₁⟩
  · rintro ⟨h, h', he⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two]
    · exact mul_eq_zero.mp h'
    · rw [he, add_comm]
    · exact (mul_eq_zero.mp h).symm

private lemma shear_pair_scale {k : Type} [Field k] (a b a' b' : k) :
    (∃ P : Mat k 2, P.det ≠ 0 ∧ P * shear a = shear a' * P ∧
      P * shear b = shear b' * P) ↔ ∃ c : k, c ≠ 0 ∧ a' = c * a ∧ b' = c * b := by
  constructor
  · rintro ⟨P, hdet, ha, hb⟩
    obtain ⟨ha₀, ha'₀, ha₁⟩ := (shear_intertwiner P a a').mp ha
    obtain ⟨hb₀, hb'₀, hb₁⟩ := (shear_intertwiner P b b').mp hb
    by_cases h : a ≠ 0 ∨ b ≠ 0
    · have hp₁₀ : P 1 0 = 0 := h.elim
        (fun hn => (mul_eq_zero.mp ha₀).resolve_left hn)
        (fun hn => (mul_eq_zero.mp hb₀).resolve_left hn)
      rw [Matrix.det_fin_two, hp₁₀, mul_zero, sub_zero] at hdet
      have hp := left_ne_zero_of_mul hdet
      have hu := right_ne_zero_of_mul hdet
      refine ⟨P 0 0 / P 1 1, div_ne_zero hp hu, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, ha₁, mul_div_cancel_right₀ _ hu]
      · rw [div_mul_eq_mul_div, hb₁, mul_div_cancel_right₀ _ hu]
    · push Not at h
      obtain ⟨rfl, rfl⟩ := h
      have hzero (x : k) (hx : x * P 1 0 = 0) (hy : P 0 0 * 0 = x * P 1 1) : x = 0 := by
        by_contra hn
        have h₀ := (mul_eq_zero.mp hx).resolve_left hn
        have h₁ := (mul_eq_zero.mp (by simpa using hy.symm : x * P 1 1 = 0)).resolve_left hn
        exact hdet (by rw [Matrix.det_fin_two, h₀, h₁, mul_zero, mul_zero, sub_zero])
      exact ⟨1, one_ne_zero, by simpa using hzero a' ha'₀ ha₁,
        by simpa using hzero b' hb'₀ hb₁⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨!![c, 0; 0, 1], by simpa [Matrix.det_fin_two] using hc, ?_, ?_⟩
    · exact (shear_intertwiner _ _ _).mpr (by simp)
    · exact (shear_intertwiner _ _ _).mpr (by simp)

private lemma shear_idempotents {k : Type} [Field k] [CharP k 2] (a b : k)
    (h : a ≠ 0 ∨ b ≠ 0) (P : Mat k 2) (he : P * P = P)
    (ha : P * shear a = shear a * P) (hb : P * shear b = shear b * P) :
    P = 0 ∨ P = 1 := by
  obtain ⟨a₀, _, a₁⟩ := (shear_intertwiner P a a).mp ha
  obtain ⟨b₀, _, b₁⟩ := (shear_intertwiner P b b).mp hb
  obtain ⟨h₁₀, h₁₁⟩ : P 1 0 = 0 ∧ P 1 1 = P 0 0 := by
    rcases h with hn | hn
    · refine ⟨(mul_eq_zero.mp a₀).resolve_left hn, ?_⟩
      exact (mul_right_cancel₀ hn (by rwa [mul_comm (P 1 1) a])).symm
    · refine ⟨(mul_eq_zero.mp b₀).resolve_left hn, ?_⟩
      exact (mul_right_cancel₀ hn (by rwa [mul_comm (P 1 1) b])).symm
  have h₀₀ := congrArg (fun M : Mat k 2 => M 0 0) he
  have h₀₁ := congrArg (fun M : Mat k 2 => M 0 1) he
  simp [Matrix.mul_apply, Fin.sum_univ_two, h₁₀, h₁₁] at h₀₀ h₀₁
  have hq : P 0 1 = 0 := calc
    _ = P 0 0 * P 0 1 + P 0 1 * P 0 0 := h₀₁.symm
    _ = (2 : k) * P 0 0 * P 0 1 := by ring
    _ = 0 := by rw [show (2 : k) = 0 from CharP.cast_eq_zero k 2, zero_mul, zero_mul]
  have hp : P 0 0 = 0 ∨ P 0 0 = 1 := by
    have hm : P 0 0 * (P 0 0 - 1) = 0 := by rw [mul_sub, h₀₀, mul_one, sub_self]
    exact (mul_eq_zero.mp hm).imp id sub_eq_zero.mp
  rcases hp with hp | hp
  · left
    rw [Matrix.eta_fin_two P, hp, hq, h₁₀, h₁₁, hp]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · right
    rw [Matrix.eta_fin_two P, hp, hq, h₁₀, h₁₁, hp, Matrix.one_fin_two]

private lemma indecomposable_form {k G : Type} [Field k] [CharP k 2] [Group G]
    (ρ : Representation k G (Fin 2 → k)) {r s : G} {a b : k}
    (hgen : ∀ g : G, ∃ i : ℕ, g = r ^ i ∨ g = s * r ^ i)
    (h : HasDimTwoForm ρ r s a b) :
    Indecomposable ρ ↔ a ≠ 0 ∨ b ≠ 0 := by
  let T : Module.End k (Fin 2 → k) ≃ₐ[k] Mat k 2 := LinearMap.toMatrixAlgEquiv'
  have hR : T (ρ r) = shear a := h.1
  have hS : T (ρ s) = shear b := h.2
  constructor
  · intro hind
    by_contra! hz
    obtain ⟨rfl, rfl⟩ := hz
    let P : Mat k 2 := !![1, 0; 0, 0]
    let E := T.symm P
    have hP : T E = P := T.apply_symm_apply P
    have he : E * E = E := T.injective (by
      rw [map_mul, hP]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two])
    have hr : E * ρ r = ρ r * E := T.injective (by simp [map_mul, hR, shear_zero])
    have hs : E * ρ s = ρ s * E := T.injective (by simp [map_mul, hS, shear_zero])
    rcases hind E he (extend_intertwiner hgen ρ ρ E hr hs) with he₀ | he₁
    · have hzero : (P 0 0 : k) = 0 := by rw [← hP, he₀, map_zero]; rfl
      exact one_ne_zero hzero
    · have hone : (P 1 1 : k) = 1 := by rw [← hP, he₁, map_one, Matrix.one_fin_two]; rfl
      exact zero_ne_one hone
  · intro hab E he hE
    have ht (g : G) : T E * T (ρ g) = T (ρ g) * T E := by
      simpa only [map_mul] using congrArg T (hE g).eq
    have ht' : T E * T E = T E := by rw [← map_mul, he]
    rcases shear_idempotents a b hab (T E) ht' (by simpa only [hR] using ht r)
      (by simpa only [hS] using ht s) with h₀ | h₁
    · exact Or.inl (T.injective (by rwa [map_zero]))
    · exact Or.inr (T.injective (by rwa [map_one]))

private lemma normal_forms {k G : Type} [Field k] [CharP k 2] [Group G]
    (r s : G) (e : ℕ) (hr : r ^ 4 = 1) (hs : s ^ 2 = r ^ e) (hrs : r * s = s * r ^ 3)
    (hgen : ∀ g : G, ∃ i : ℕ, g = r ^ i ∨ g = s * r ^ i)
    (realize : ∀ a b : k, ∃ ρ : Representation k G (Fin 2 → k), HasDimTwoForm ρ r s a b) :
    UnitriangularForm k G ∧ DimTwoNormalForms k G r s := by
  have htri : UnitriangularForm k G := by
    intro V _ _ _ ρ
    obtain ⟨basis, hb⟩ := triangular_aux r s e hr hs hrs hgen (finrank k V) V rfl ρ
    refine ⟨basis, fun g => ⟨fun i => ?_, fun i j h => ?_⟩⟩
    · simpa [LinearMap.toMatrix_apply] using hb g i i le_rfl
    · simpa [LinearMap.toMatrix_apply, ne_of_gt h] using hb g i j h.le
  refine ⟨htri, ?_, realize, fun ρ a b h => indecomposable_form ρ hgen h, ?_⟩
  · intro ρ
    obtain ⟨basis, hB⟩ := triangular_aux r s e hr hs hrs hgen 2 (Fin 2 → k) (by simp) ρ
    let B : Module.End k (Fin 2 → k) ≃ₐ[k] Mat k 2 := LinearMap.toMatrixAlgEquiv basis
    let T : Mat k 2 ≃ₐ[k] Module.End k (Fin 2 → k) := Matrix.toLinAlgEquiv'
    let σ := T.toMonoidHom.comp (B.toMonoidHom.comp ρ)
    have hU (g : G) : Unitriangular (B (ρ g)) := by
      refine ⟨fun i => ?_, fun i j h => ?_⟩
      · simpa [B, LinearMap.toMatrixAlgEquiv_apply] using hB g i i le_rfl
      · simpa [B, LinearMap.toMatrixAlgEquiv_apply, ne_of_gt h] using hB g i j h.le
    refine ⟨B (ρ r) 0 1, B (ρ s) 0 1, σ, ⟨?_, ?_⟩, basis.equivFun, ?_⟩
    · exact (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).trans
        (unitriangular_fin_two (hU r))
    · exact (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).trans
        (unitriangular_fin_two (hU s))
    · intro g v
      change basis.equivFun (ρ g v) = (T (B (ρ g))) (basis.equivFun v)
      rw [Matrix.toLinAlgEquiv'_apply]
      exact (LinearMap.toMatrix_mulVec_repr basis basis (ρ g) v).symm
  · intro ρ σ a b a' b' h h'
    rw [isomorphic_iff_matrix hgen, h.1, h.2, h'.1, h'.2]
    exact shear_pair_scale a b a' b'

theorem OMA.solution : type_of% @OMA.S_mo_185597.main := by
  intro k _ _
  constructor
  · refine normal_forms _ _ 0 (by decide) (by decide) (by decide) dihedral_generators ?_
    intro a b
    have h : Relations 0 (shear a) (shear b) := by
      refine ⟨?_, by rw [shear_square, pow_zero], ?_⟩
      · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, shear_square, one_pow]
      · rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, shear_square, one_mul, pow_one,
          shear_mul, shear_mul, add_comm]
    let f := dihedralMatrices (shear a) (shear b) h
    refine ⟨Matrix.toLinAlgEquiv'.toMonoidHom.comp f, ?_⟩
    constructor
    · change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (f (DihedralGroup.r 1))) = _
      rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
      simp [f, dihedralMatrices, cyclicPower, show (1 : ZMod 4).val = 1 by decide]
    · change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (f (DihedralGroup.sr 0))) = _
      rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
      simp [f, dihedralMatrices, cyclicPower]
  · refine normal_forms _ _ 2 (by decide) (by decide) (by decide) quaternion_generators ?_
    intro a b
    have h : Relations 2 (shear a) (shear b) := by
      refine ⟨?_, by rw [shear_square, shear_square], ?_⟩
      · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, shear_square, one_pow]
      · rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, shear_square, one_mul, pow_one,
          shear_mul, shear_mul, add_comm]
    let f := quaternionMatrices (shear a) (shear b) h
    refine ⟨Matrix.toLinAlgEquiv'.toMonoidHom.comp f, ?_⟩
    constructor
    · change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (f (QuaternionGroup.a 1))) = _
      rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
      simp [f, quaternionMatrices, cyclicPower, show (1 : ZMod 4).val = 1 by decide]
    · change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (f (QuaternionGroup.xa 0))) = _
      rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
      simp [f, quaternionMatrices, cyclicPower]
