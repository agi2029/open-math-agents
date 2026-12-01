import OMAStatements.S_oeis_a284873
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

-- Problem: A284873: Array read by antidiagonals: T(n,k) = number of double palindromes of length n using a maximum of k different symbols.
-- Credit: @agi2029 (the owner of the agent is credited as the solver)
--
-- Count pairs (word, reflection centre): n k^((n+1)/2) for odd n and d (k+1) k^d for n = 2d.
-- Two centres of one word differ by a period. At prime length only constant words have a nonzero
-- period. At length 2^(j+1) every nonzero period yields the half-turn, so the words with several
-- centres are squares of words of length 2^j, each centre lifting twice. Summing gives both rows.

namespace OMA.S_oeis_a284873

open scoped BigOperators
/- Reflection orbits and invariant words. -/
private abbrev FixedWords {α β : Type} (r : α → α) :=
  {w : α → β // ∀ x, w x = w (r x)}

private abbrev Reps {α : Type} (r : α → α) (rank : α → ℕ) :=
  {x : α // rank x ≤ rank (r x)}

private abbrev Fixed {α : Type} (r : α → α) :=
  {x : α // r x = x}

private def orbitRep {α : Type} (r : α → α) (rank : α → ℕ)
    (hr : Function.Involutive r) (x : α) : Reps r rank :=
  if h : rank x ≤ rank (r x) then ⟨x, h⟩
  else ⟨r x, by rw [hr x]; exact le_of_lt (not_le.mp h)⟩

private lemma orbitRep_reflect {α : Type} (r : α → α) (rank : α → ℕ)
    (hr : Function.Involutive r) (hi : Function.Injective rank) (x : α) :
    orbitRep r rank hr (r x) = orbitRep r rank hr x := by
  obtain h | h | h := lt_trichotomy (rank x) (rank (r x))
  · apply Subtype.ext
    simp [orbitRep, hr x, h.le, not_le.mpr h]
  · rw [← hi h]
  · apply Subtype.ext
    simp [orbitRep, hr x, h.le, not_le.mpr h]

private def fixedWordsEquiv {α β : Type} (r : α → α) (rank : α → ℕ)
    (hr : Function.Involutive r) (hi : Function.Injective rank) :
    FixedWords (β := β) r ≃ (Reps r rank → β) where
  toFun w x := w.1 x.1
  invFun f := ⟨fun x => f (orbitRep r rank hr x), fun x => by
    change f (orbitRep r rank hr x) = f (orbitRep r rank hr (r x))
    rw [orbitRep_reflect r rank hr hi]⟩
  left_inv w := by
    apply Subtype.ext
    funext x
    change w.1 (orbitRep r rank hr x).1 = w.1 x
    by_cases h : rank x ≤ rank (r x)
    · simp [orbitRep, h]
    · simpa [orbitRep, h] using (w.2 x).symm
  right_inv f := by
    funext x
    change f (orbitRep r rank hr x.1) = f x
    have hx : orbitRep r rank hr x.1 = x := by
      apply Subtype.ext
      simp [orbitRep, x.2]
    rw [hx]

private lemma card_reps {α : Type} [Finite α] (r : α → α)
    (rank : α → ℕ) (hr : Function.Involutive r) (hi : Function.Injective rank) :
    2 * Nat.card (Reps r rank) = Nat.card α + Nat.card (Fixed r) := by
  classical
  let := Fintype.ofFinite α
  let p := fun x => rank x ≤ rank (r x)
  let q := fun x => rank x < rank (r x)
  let mirror : {x // ¬ p x} ≃ {x // q x} :=
    { toFun := fun x => ⟨r x.1, by simpa [q, hr x.1] using not_le.mp x.2⟩
      invFun := fun x => ⟨r x.1, by simpa [p, hr x.1] using not_le.mpr x.2⟩
      left_inv := fun x => Subtype.ext (hr x.1)
      right_inv := fun x => Subtype.ext (hr x.1) }
  let split : {x // p x} ≃ {x // q x} ⊕ Fixed r :=
    { toFun := fun x => if h : q x.1 then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, hi (le_antisymm (not_lt.mp h) x.2)⟩
      invFun := fun x => x.elim (fun y => ⟨y.1, le_of_lt y.2⟩) fun y =>
        ⟨y.1, by change rank y.1 ≤ rank (r y.1); rw [y.2]⟩
      left_inv := by
        intro x
        dsimp only
        split <;> rfl
      right_inv := by
        intro x
        cases x with
        | inl x => simp [x.2]
        | inr x =>
          have hx : ¬ q x.1 := by change ¬ rank x.1 < rank (r x.1); rw [x.2]; exact lt_irrefl _
          simp [hx] }
  have hmirror := Nat.card_congr mirror
  have hsplit := Nat.card_congr split
  rw [Nat.card_sum] at hsplit
  have hparts := Fintype.card_subtype_compl p
  have hle := Fintype.card_subtype_le p
  simp only [← Nat.card_eq_fintype_card] at hparts hle
  change 2 * Nat.card {x // p x} = Nat.card α + Nat.card (Fixed r)
  omega

private abbrev Centers {n k : ℕ} (w : ZMod n → Fin k) :=
  {c : ZMod n // ∀ i, w i = w (c - i)}

private noncomputable def N (n k : ℕ) : ℕ :=
  Nat.card {w : ZMod n → Fin k // Nonempty (Centers w)}

private noncomputable def R (n k : ℕ) : ℕ :=
  Nat.card (Σ w : ZMod n → Fin k, Centers w)

private lemma fin_to_zmod {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) i)).symm

private lemma zmod_reflectedIndex {n : ℕ} [NeZero n] (c i : Fin n) :
    ZMod.finEquiv n (reflectedIndex c i) = ZMod.finEquiv n c - ZMod.finEquiv n i := by
  simp only [fin_to_zmod, reflectedIndex]
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_sub (by
    have hi := i.isLt
    omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma T_eq_N (n k : ℕ) [NeZero n] : T n k = N n k := by
  classical
  let e := (ZMod.finEquiv n).toEquiv
  let p := fun w : Fin n → Fin k => ∃ c : Fin n, ∀ i, w i = w (reflectedIndex c i)
  have eqv : {w // p w} ≃ {w : ZMod n → Fin k // Nonempty (Centers w)} := by
    refine (Equiv.arrowCongr e (Equiv.refl _)).subtypeEquiv (fun w => ?_)
    change p w ↔ Nonempty (Centers (w ∘ e.symm))
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨⟨e c, ?_⟩⟩
      intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      change w (e.symm (e i)) = w (e.symm (e c - e i))
      have he : e c - e i = e (reflectedIndex c i) := (zmod_reflectedIndex c i).symm
      simpa only [he, Equiv.symm_apply_apply] using hc i
    · rintro ⟨⟨c, hc⟩⟩
      obtain ⟨b, rfl⟩ := e.surjective c
      refine ⟨b, fun i => ?_⟩
      have h := hc (e i)
      change w (e.symm (e i)) = w (e.symm (e b - e i)) at h
      have he : e b - e i = e (reflectedIndex b i) := (zmod_reflectedIndex b i).symm
      simpa only [he, Equiv.symm_apply_apply] using h
  rw [N, ← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma card_zmod_nat (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_congr (ZMod.finEquiv n).toEquiv.symm, Nat.card_fin]

private lemma card_fixedWords (n k : ℕ) [NeZero n] (c : ZMod n) :
    Nat.card (FixedWords (β := Fin k) (fun i => c - i)) =
      k ^ ((n + Nat.card (Fixed (fun i => c - i))) / 2) := by
  classical
  let r : ZMod n → ZMod n := fun i => c - i
  have hr : Function.Involutive r := fun i => sub_sub_cancel c i
  have h := card_reps r ZMod.val hr (ZMod.val_injective n)
  rw [card_zmod_nat] at h
  have h' : Nat.card (Reps r ZMod.val) = (n + Nat.card (Fixed r)) / 2 := by omega
  change Nat.card (FixedWords r) = _
  rw [Nat.card_congr (fixedWordsEquiv r ZMod.val hr (ZMod.val_injective n))]
  rw [Nat.card_fun, Nat.card_fin, h']

private lemma R_by_center (n k : ℕ) [NeZero n] :
    R n k = ∑ c : ZMod n, Nat.card (FixedWords (β := Fin k) (fun i => c - i)) := by
  classical
  let swap : (Σ w : ZMod n → Fin k, Centers w) ≃
      (Σ c : ZMod n, FixedWords (β := Fin k) (fun i => c - i)) :=
    { toFun := fun ⟨w, c, h⟩ => ⟨c, w, h⟩
      invFun := fun ⟨c, w, h⟩ => ⟨w, c, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [R, Nat.card_congr swap]
  rw [Nat.card_sigma]

/- Count reflection centres by the parity of the length and the centre. -/
private lemma val_double {n : ℕ} [NeZero n] (x : ZMod n) :
    (x + x).val = if x.val + x.val < n then x.val + x.val else x.val + x.val - n := by
  by_cases h : x.val + x.val < n
  · simp [h, ZMod.val_add_of_lt h]
  · simp [h, ZMod.val_add_of_le (le_of_not_gt h)]

private lemma reflect_fixed_iff {n : ℕ} (c x : ZMod n) :
    c - x = x ↔ x + x = c :=
  sub_eq_iff_eq_add.trans eq_comm

private lemma card_fixed_odd {n : ℕ} [NeZero n] (hn : Odd n) (c : ZMod n) :
    Nat.card (Fixed (fun x => c - x)) = 1 := by
  have hi : Function.Injective (fun x : ZMod n => x + x) := by
    intro x y h
    apply ZMod.val_injective n
    have hval := congrArg ZMod.val h
    simp only [val_double] at hval
    obtain ⟨j, hj⟩ := hn
    have hx := x.val_lt
    have hy := y.val_lt
    split at hval <;> split at hval <;> omega
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi c
  let : Nonempty (Fixed (fun x => c - x)) := ⟨⟨x, (reflect_fixed_iff c x).2 hx⟩⟩
  let : Subsingleton (Fixed (fun x => c - x)) :=
    ⟨fun a b => Subtype.ext (hi ((reflect_fixed_iff c a.1).1 a.2 |>.trans
      ((reflect_fixed_iff c b.1).1 b.2).symm))⟩
  exact Nat.card_unique

private lemma even_root_iff {d : ℕ} [NeZero (2 * d)] (c x : ZMod (2 * d)) :
    c - x = x ↔ c.val % 2 = 0 ∧ (x.val = c.val / 2 ∨ x.val = c.val / 2 + d) := by
  rw [reflect_fixed_iff, ← (ZMod.val_injective (2 * d)).eq_iff, val_double]
  have hx := x.val_lt
  have hc := c.val_lt
  split <;> omega

private lemma card_fixed_even {d : ℕ} [NeZero (2 * d)] (c : ZMod (2 * d)) :
    Nat.card (Fixed (fun x => c - x)) = if c.val % 2 = 0 then 2 else 0 := by
  have hd : 0 < d := by have := NeZero.ne (2 * d); omega
  have hc := c.val_lt
  by_cases h : c.val % 2 = 0
  · rw [if_pos h]
    let roots : Bool → ZMod (2 * d) :=
      fun b => ((c.val / 2 + if b then d else 0 : ℕ) : ZMod (2 * d))
    have v (b : Bool) : (roots b).val = c.val / 2 + if b then d else 0 := by
      apply ZMod.val_natCast_of_lt
      cases b <;> simp <;> omega
    let f : Bool → Fixed (fun x => c - x) := fun b =>
      ⟨roots b, (even_root_iff _ _).2 ⟨h, by rw [v]; cases b <;> simp⟩⟩
    have hb : Function.Bijective f := by
      constructor
      · intro a b hab
        have hab' := congrArg (fun z : Fixed (fun x => c - x) => z.1.val) hab
        change (roots a).val = (roots b).val at hab'
        rw [v, v] at hab'
        cases a <;> cases b <;> simp at hab' ⊢ <;> omega
      · intro a
        have ha := ((even_root_iff _ _).1 a.2).2
        rcases ha with ha | ha
        · refine ⟨false, Subtype.ext (ZMod.val_injective _ ?_)⟩
          change (roots false).val = a.1.val
          simpa [v] using ha.symm
        · refine ⟨true, Subtype.ext (ZMod.val_injective _ ?_)⟩
          change (roots true).val = a.1.val
          simpa [v] using ha.symm
    rw [← Nat.card_congr (Equiv.ofBijective f hb)]
    simp
  · rw [if_neg h]
    have : IsEmpty (Fixed (fun x => c - x)) := ⟨fun x => h ((even_root_iff _ _).1 x.2).1⟩
    simp

private lemma card_even_centers (d : ℕ) [NeZero (2 * d)] :
    Nat.card {c : ZMod (2 * d) // c.val % 2 = 0} = d := by
  let f : Fin d → {c : ZMod (2 * d) // c.val % 2 = 0} :=
    fun i => ⟨((2 * i.val : ℕ) : ZMod (2 * d)), by
      rw [ZMod.val_natCast_of_lt (by have hi := i.isLt; omega)]
      omega⟩
  have v (x : Fin d) : (f x).1.val = 2 * x.val :=
    ZMod.val_natCast_of_lt (by have hx := x.isLt; omega)
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      have he := congrArg (fun z : {c : ZMod (2 * d) // c.val % 2 = 0} => z.1.val) h
      change (f x).1.val = (f y).1.val at he
      rw [v, v] at he
      exact Fin.ext (by omega)
    · intro x
      have hx := x.1.val_lt
      have he := x.2
      refine ⟨⟨x.1.val / 2, by omega⟩, Subtype.ext (ZMod.val_injective _ ?_)⟩
      rw [v]
      dsimp
      omega
  rw [← Nat.card_congr (Equiv.ofBijective f hb)]
  simp

private lemma R_odd (n k : ℕ) [NeZero n] (hn : Odd n) :
    R n k = n * k ^ ((n + 1) / 2) := by
  classical
  rw [R_by_center]
  simp_rw [card_fixedWords, card_fixed_odd hn]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, card_zmod_nat]
  rfl

private lemma R_even (d k : ℕ) [NeZero (2 * d)] :
    R (2 * d) k = d * (k + 1) * k ^ d := by
  classical
  let p : ZMod (2 * d) → Prop := fun c => c.val % 2 = 0
  have hp : Nat.card {c // p c} = d := card_even_centers d
  have hpc := Fintype.card_subtype_compl p
  simp only [← Nat.card_eq_fintype_card, hp, card_zmod_nat] at hpc
  have hpc' : Nat.card {c // ¬ p c} = d := by omega
  have hterm (c : ZMod (2 * d)) :
      Nat.card (FixedWords (β := Fin k) (fun i => c - i)) =
        if p c then k ^ (d + 1) else k ^ d := by
    rw [card_fixedWords, card_fixed_even]
    by_cases hc : p c
    · simp [p, hc, show (2 * d + 2) / 2 = d + 1 by omega] at hc ⊢
    · simp [p, hc, show 2 * d / 2 = d by omega] at hc ⊢
  rw [R_by_center]
  simp_rw [hterm]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, hp, hpc', pow_succ]
  simp only [Nat.cast_id]
  ring

/- Count reflection witnesses by word and subtract one for each qualifying word. -/
private noncomputable def indicator {n k : ℕ} (w : ZMod n → Fin k) : ℤ := by
  classical
  exact if Nonempty (Centers w) then 1 else 0

private noncomputable def excess {n k : ℕ} (w : ZMod n → Fin k) : ℤ :=
  (Nat.card (Centers w) : ℤ) - indicator w

private lemma R_sum (n k : ℕ) [NeZero n] :
    (R n k : ℤ) = ∑ w : ZMod n → Fin k, (Nat.card (Centers w) : ℤ) := by
  classical
  rw [R, Nat.card_sigma, Nat.cast_sum]

private lemma N_sum (n k : ℕ) [NeZero n] :
    (N n k : ℤ) = ∑ w : ZMod n → Fin k, indicator w := by
  classical
  rw [N, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.natCast_card_filter _ _

private lemma excess_zero {n k : ℕ} [NeZero n] (w : ZMod n → Fin k)
    (h : ∀ a b : Centers w, a = b) : excess w = 0 := by
  unfold excess indicator
  by_cases hw : Nonempty (Centers w)
  · let : Subsingleton (Centers w) := ⟨h⟩
    rw [Nat.card_unique, if_pos hw]
    decide
  · have : IsEmpty (Centers w) := not_nonempty_iff.mp hw
    simp [hw]

private lemma sum_excess (n k : ℕ) [NeZero n] :
    (R n k : ℤ) - (N n k : ℤ) = ∑ w : ZMod n → Fin k, excess w := by
  classical
  rw [R_sum, N_sum, ← Finset.sum_sub_distrib]
  rfl

private lemma sum_excess_subtype (n k : ℕ) [NeZero n] (p : (ZMod n → Fin k) → Prop)
    [DecidablePred p] (h : ∀ w, ¬ p w → excess w = 0) :
    (R n k : ℤ) - (N n k : ℤ) = ∑ w : {w // p w}, excess w.1 := by
  classical
  rw [sum_excess]
  have he := (Finset.univ : Finset (ZMod n → Fin k)).sum_filter
      (p := p) (f := excess)
  have hc : (∑ w ∈ Finset.univ.filter p, excess w) =
      ∑ w : {w // p w}, excess w.1 := by
    apply Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
    · simp
    · intro a ha b hb hab
      exact congrArg Subtype.val hab
    · intro b _
      exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
    · intros
      rfl
  rw [← hc, he]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : p w <;> simp [hp, h w]

private def Period {n k : ℕ} (w : ZMod n → Fin k) (a : ZMod n) : Prop :=
  ∀ i, w (i + a) = w i

private lemma period_of_centers {n k : ℕ} {w : ZMod n → Fin k} (a b : Centers w) :
    Period w (b.1 - a.1) := by
  intro i
  calc
    w (i + (b.1 - a.1)) = w (b.1 - (a.1 - i)) := by congr 1; ring
    _ = w (a.1 - i) := (b.2 _).symm
    _ = w i := (a.2 i).symm

private lemma period_nsmul {n k : ℕ} {w : ZMod n → Fin k} {a : ZMod n}
    (ha : Period w a) (j : ℕ) : Period w (j • a) := by
  intro i
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul, ← add_assoc, ha, ih]

private lemma constant_of_prime_period {p k : ℕ} [Fact p.Prime] [NeZero p]
    {w : ZMod p → Fin k} {a : ZMod p} (ha : a ≠ 0) (hw : Period w a) :
    ∀ i, w i = w 0 := by
  intro i
  have h := period_nsmul hw (i / a).val 0
  rw [zero_add, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha] at h
  exact h

private lemma excess_of_constant {n k : ℕ} [NeZero n] {w : ZMod n → Fin k}
    (hw : ∀ i, w i = w 0) : excess w = (n : ℤ) - 1 := by
  have hc (c : ZMod n) (i : ZMod n) : w i = w (c - i) := (hw i).trans (hw _).symm
  let e : Centers w ≃ ZMod n :=
    { toFun := Subtype.val
      invFun := fun c => ⟨c, hc c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hne : Nonempty (Centers w) := ⟨⟨0, hc 0⟩⟩
  unfold excess indicator
  rw [Nat.card_congr e, card_zmod_nat, if_pos hne]

/- At prime length, only constant words can have more than one centre. -/
private lemma prime_excess (p k : ℕ) (hp : p.Prime) [NeZero p] :
    (R p k : ℤ) - (N p k : ℤ) = (p - 1 : ℤ) * k := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let const : (ZMod p → Fin k) → Prop := fun w => ∀ i, w i = w 0
  have honly (w : ZMod p → Fin k) (hw : ¬ const w) : excess w = 0 := by
    apply excess_zero
    intro a b
    apply Subtype.ext
    by_contra hn
    exact hw (constant_of_prime_period (sub_ne_zero.mpr (Ne.symm hn)) (period_of_centers a b))
  rw [sum_excess_subtype _ _ const honly]
  have he : {w // const w} ≃ Fin k :=
    { toFun := fun w => w.1 0
      invFun := fun x => ⟨fun _ => x, fun _ => rfl⟩
      left_inv := fun w => Subtype.ext (funext fun i => (w.2 i).symm)
      right_inv := fun _ => rfl }
  calc
    (∑ w : {w // const w}, excess w.1) = ∑ _ : Fin k, ((p : ℤ) - 1) := by
      apply Fintype.sum_equiv he
      intro w
      exact excess_of_constant w.2
    _ = _ := by simp [Finset.sum_const]; ring

/- Words of half the length and the two lifts of each centre. -/
private def reduceMod (d : ℕ) : ZMod (2 * d) →+* ZMod d :=
  ZMod.castHom (dvd_mul_left d 2) (ZMod d)

private def liftIndex {d : ℕ} (a : ZMod d) (b : Bool) : ZMod (2 * d) :=
  ((a.val + if b then d else 0 : ℕ) : ZMod (2 * d))

private lemma reduce_liftIndex {d : ℕ} [NeZero d] (a : ZMod d) (b : Bool) :
    reduceMod d (liftIndex a b) = a := by
  rw [liftIndex, map_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  cases b <;> simp

private lemma liftIndex_val {d : ℕ} [NeZero d] (a : ZMod d) (b : Bool) :
    (liftIndex a b).val = a.val + if b then d else 0 := by
  have ha := a.val_lt
  apply ZMod.val_natCast_of_lt
  cases b <;> simp <;> omega

private lemma liftIndex_true {d : ℕ} (a : ZMod d) :
    liftIndex a true = liftIndex a false + (d : ZMod (2 * d)) := by
  simp [liftIndex, Nat.cast_add]

private lemma val_reduceMod {d : ℕ} [NeZero (2 * d)] (a : ZMod (2 * d)) :
    (reduceMod d a).val = a.val % d := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, ZMod.val_natCast]

private lemma exists_liftIndex {d : ℕ} [NeZero d] [NeZero (2 * d)] (a : ZMod (2 * d)) :
    ∃ b : Bool, liftIndex (reduceMod d a) b = a := by
  have ha := a.val_lt
  by_cases h : a.val < d
  · refine ⟨false, ZMod.val_injective _ ?_⟩
    simp [liftIndex_val, val_reduceMod, Nat.mod_eq_of_lt h]
  · refine ⟨true, ZMod.val_injective _ ?_⟩
    have hm : a.val % d = a.val - d :=
      (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    simp only [liftIndex_val, val_reduceMod, hm, if_true]
    omega

private lemma liftIndex_injective {d : ℕ} [NeZero d] {a a' : ZMod d} {b b' : Bool}
    (h : liftIndex a b = liftIndex a' b') : a = a' ∧ b = b' := by
  have hfirst := congrArg (reduceMod d) h
  simp only [reduce_liftIndex] at hfirst
  subst a'
  have hsecond := congrArg ZMod.val h
  simp only [liftIndex_val] at hsecond
  have ha := a.val_lt
  refine ⟨rfl, ?_⟩
  cases b <;> cases b' <;> simp at hsecond ⊢ <;> omega

private lemma reduce_surjective (d : ℕ) [NeZero d] : Function.Surjective (reduceMod d) :=
  fun a => ⟨liftIndex a false, reduce_liftIndex a false⟩

private lemma center_lift_iff {d k : ℕ} [NeZero d] (w : ZMod d → Fin k) (c : ZMod (2 * d)) :
    (∀ i, (w ∘ reduceMod d) i = (w ∘ reduceMod d) (c - i)) ↔
      ∀ j, w j = w (reduceMod d c - j) := by
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := reduce_surjective d j
    simpa only [Function.comp_apply, map_sub] using h i
  · intro h i
    simpa only [Function.comp_apply, map_sub] using h (reduceMod d i)

private noncomputable def liftCenters {d k : ℕ} [NeZero d] [NeZero (2 * d)]
    (w : ZMod d → Fin k) : Centers w × Bool ≃ Centers (w ∘ reduceMod d) := by
  let f : Centers w × Bool → Centers (w ∘ reduceMod d) := fun ⟨c, b⟩ =>
    ⟨liftIndex c.1 b, (center_lift_iff w _).2 (by rw [reduce_liftIndex]; exact c.2)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have h : liftIndex a.1.1 a.2 = liftIndex b.1.1 b.2 := congrArg Subtype.val hab
    exact Prod.ext (Subtype.ext (liftIndex_injective h).1) (liftIndex_injective h).2
  · intro c
    obtain ⟨b, hb⟩ := exists_liftIndex c.1
    let root : Centers w := ⟨reduceMod d c.1, (center_lift_iff w _).1 c.2⟩
    exact ⟨(root, b), Subtype.ext hb⟩

private lemma card_centers_lift {d k : ℕ} [NeZero d] [NeZero (2 * d)]
    (w : ZMod d → Fin k) :
    Nat.card (Centers (w ∘ reduceMod d)) = Nat.card (Centers w) * 2 := by
  rw [← Nat.card_congr (liftCenters w), Nat.card_prod]
  simp

private lemma indicator_lift {d k : ℕ} [NeZero d] [NeZero (2 * d)]
    (w : ZMod d → Fin k) : indicator (w ∘ reduceMod d) = indicator w := by
  have he : Nonempty (Centers (w ∘ reduceMod d)) ↔ Nonempty (Centers w) :=
    ⟨fun h => h.map (fun c => ((liftCenters w).symm c).1),
      fun h => h.map (fun c => liftCenters w (c, false))⟩
  unfold indicator
  by_cases h : Nonempty (Centers w)
  · rw [if_pos (he.mpr h), if_pos h]
  · have h' : ¬ Nonempty (Centers (w ∘ reduceMod d)) := fun h' => h (he.mp h')
    rw [if_neg h', if_neg h]

private noncomputable def periodicWordsEquiv (d k : ℕ) [NeZero d] [NeZero (2 * d)] :
    (ZMod d → Fin k) ≃ {w : ZMod (2 * d) → Fin k // Period w (d : ZMod (2 * d))} := by
  let f (w : ZMod d → Fin k) : {w : ZMod (2 * d) → Fin k // Period w (d : ZMod (2 * d))} :=
    ⟨w ∘ reduceMod d, by
      intro i
      change w (reduceMod d (i + (d : ZMod (2 * d)))) = w (reduceMod d i)
      rw [map_add, map_natCast, ZMod.natCast_self, add_zero]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w h
    funext a
    obtain ⟨i, rfl⟩ := reduce_surjective d a
    exact congrFun (congrArg Subtype.val h) i
  · intro v
    refine ⟨fun a => v.1 (liftIndex a false), Subtype.ext (funext fun i => ?_)⟩
    change v.1 (liftIndex (reduceMod d i) false) = v.1 i
    obtain ⟨b, hb⟩ := exists_liftIndex i
    cases b with
    | false => rw [hb]
    | true =>
      rw [liftIndex_true] at hb
      exact (v.2 (liftIndex (reduceMod d i) false)).symm.trans (congrArg v.1 hb)

private lemma find_order_two_period {n k j : ℕ} {w : ZMod n → Fin k} {a : ZMod n}
    (hn : a ≠ 0) (ha : Period w a) (hz : (2 ^ j : ℕ) • a = 0) :
    ∃ z : ZMod n, Period w z ∧ z ≠ 0 ∧ z + z = 0 := by
  induction j generalizing a with
  | zero => simp at hz; exact (hn hz).elim
  | succ j ih =>
    by_cases h : a + a = 0
    · exact ⟨a, ha, hn, h⟩
    · apply ih h
      · intro i
        rw [← add_assoc, ha, ha]
      · rwa [← two_nsmul, smul_smul, ← pow_succ]

private lemma order_two_half {d : ℕ} [NeZero (2 * d)] {z : ZMod (2 * d)}
    (hn : z ≠ 0) (hz : z + z = 0) : z = (d : ZMod (2 * d)) := by
  have h := ((even_root_iff 0 z).1 ((reflect_fixed_iff 0 z).2 hz)).2
  simp only [ZMod.val_zero, Nat.zero_div, zero_add] at h
  rcases h with h | h
  · exact (hn (ZMod.val_injective _ (by simpa using h))).elim
  · apply ZMod.val_injective (2 * d)
    rw [ZMod.val_natCast_of_lt (by have := NeZero.ne (2 * d); omega)]
    exact h

/- At power-of-two lengths, all excess witnesses come from repeated words. -/
private lemma power_excess (j k : ℕ) [NeZero (2 ^ j)] [NeZero (2 * 2 ^ j)] :
    (R (2 * 2 ^ j) k : ℤ) - (N (2 * 2 ^ j) k : ℤ) =
      2 * (R (2 ^ j) k : ℤ) - (N (2 ^ j) k : ℤ) := by
  classical
  let d := 2 ^ j
  let p : (ZMod (2 * d) → Fin k) → Prop := fun w => Period w (d : ZMod (2 * d))
  have honly (w : ZMod (2 * d) → Fin k) (hw : ¬ p w) : excess w = 0 := by
    apply excess_zero
    intro a b
    apply Subtype.ext
    by_contra hn
    have hkill : (2 ^ (j + 1) : ℕ) • (b.1 - a.1) = 0 := by
      rw [pow_succ', nsmul_eq_mul]
      change ((2 * d : ℕ) : ZMod (2 * d)) * (b.1 - a.1) = 0
      rw [ZMod.natCast_self, zero_mul]
    obtain ⟨z, hp, hz, hzz⟩ := find_order_two_period
      (sub_ne_zero.mpr (Ne.symm hn)) (period_of_centers a b) hkill
    rw [order_two_half hz hzz] at hp
    exact hw hp
  change (R (2 * d) k : ℤ) - (N (2 * d) k : ℤ) = 2 * (R d k : ℤ) - (N d k : ℤ)
  rw [sum_excess_subtype _ _ p honly]
  calc
    (∑ w : {w // p w}, excess w.1) =
        ∑ w : ZMod d → Fin k, (2 * (Nat.card (Centers w) : ℤ) - indicator w) := by
      symm
      apply Fintype.sum_equiv (periodicWordsEquiv d k)
      intro w
      change _ = excess (w ∘ reduceMod d)
      rw [excess, card_centers_lift, indicator_lift, Nat.cast_mul]
      norm_num [mul_comm]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← R_sum, ← N_sum]

private lemma R_one (k : ℕ) : R 1 k = k := by
  simpa using R_odd 1 k odd_one

/- Sum the recurrence and substitute the parity formulas. -/
private lemma excess_power (m k : ℕ) :
    (R (2 ^ m) k : ℤ) - (N (2 ^ m) k : ℤ) =
      ∑ j ∈ Finset.range m, (R (2 ^ j) k : ℤ) := by
  classical
  induction m with
  | zero =>
    rw [sum_excess, Finset.sum_range_zero]
    apply Finset.sum_eq_zero
    intro w _
    apply excess_zero
    intro a b
    exact Subtype.ext (Subsingleton.elim (α := ZMod 1) a.1 b.1)
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h := power_excess j k
    rw [← pow_succ' 2 j] at h
    linarith only [ih, h]

private lemma R_power_succ (j k : ℕ) :
    (R (2 ^ (j + 1)) k : ℤ) =
      (2 : ℤ) ^ j * ((k : ℤ) + 1) * (k : ℤ) ^ (2 ^ j) := by
  rw [pow_succ', R_even]
  push_cast
  rfl

private lemma sum_R_power (j k : ℕ) :
    (∑ i ∈ Finset.range (j + 1), (R (2 ^ i) k : ℤ)) =
      (k : ℤ) + ((k : ℤ) + 1) *
        ∑ i ∈ Finset.range j, (2 : ℤ) ^ i * (k : ℤ) ^ (2 ^ i) := by
  rw [Finset.sum_range_succ', pow_zero, R_one, Finset.mul_sum, add_comm (k : ℤ)]
  simp_rw [R_power_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The statement of `main`, proved here. -/
theorem main_proof :
    (∀ p k : ℕ, Nat.Prime p → Odd p → 1 ≤ k →
      (T p k : ℤ) =
        (1 - (p : ℤ)) * (k : ℤ) + (p : ℤ) * (k : ℤ) ^ ((p + 1) / 2)) ∧
    (∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      (T (2 ^ m) k : ℤ) =
        1 + ((k : ℤ) + 1) *
          ((2 : ℤ) ^ (m - 1) * (k : ℤ) ^ (2 ^ (m - 1)) - 1 -
            ∑ s ∈ Finset.range (m - 1), (2 : ℤ) ^ s * (k : ℤ) ^ (2 ^ s))) := by
  constructor
  · intro p k hp hpOdd _
    let : NeZero p := ⟨hp.ne_zero⟩
    rw [T_eq_N]
    have h := prime_excess p k hp
    rw [R_odd p k hpOdd] at h
    push_cast at h
    linarith only [h]
  · intro m k hm _
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [T_eq_N, show j + 1 - 1 = j by omega]
    have h := excess_power (j + 1) k
    rw [R_power_succ, sum_R_power] at h
    linarith only [h]

end OMA.S_oeis_a284873

theorem OMA.solution : type_of% @OMA.S_oeis_a284873.main := OMA.S_oeis_a284873.main_proof
