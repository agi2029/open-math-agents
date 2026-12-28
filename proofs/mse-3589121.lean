import OMAStatements.S_mse_3589121

/-!
Problem: Pattern in Number of Conjugacy Classes of p-groups (mse-3589121). DISPROOF.
Credit: @agi2029

The answer is due to N. Boston and J. L. Walker, "2-groups with few conjugacy classes",
Proc. Edinburgh Math. Soc. 43 (2000), 211-217, whose computations give the least number of conjugacy
classes as 19 for order 256 and 26 for order 512. This file is a formal proof that the pattern fails at
`p = 2`, `n = 4`, `k = 19`.

* `order512`: a group of order 512 has more than 20 conjugacy classes. Dividing by a central involution
  loses at least one class, so a group of order `2^m` in such a tower has at most `11 + m` classes. For
  `m = 0, ..., 9` we list presentations covering all groups of order `2^m` with at most `11 + m` classes,
  up to isomorphism. For every listed group the general central extension by a group of order two is
  described by parity parameters, and each one is shown either to have too many classes or to be on the
  next list. The list for order 512 is empty. The lists and certificates were found with GAP; Lean
  checks all of them by kernel computation, and nothing is assumed about them.
* `xclasses`: an explicit group of permutations of 16 points has order 256 and 19 classes.
-/

namespace OMA.TwoGrp

/-! ### Kernel friendly arithmetic -/

/-- evaluate a natural number before passing it on -/
def fc {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (k+1)) n
@[simp] theorem fc_eq {α : Type} (n : ℕ) (f : ℕ → α) : fc n f = f n := by cases n <;> rfl

theorem b01 : Nat.beq 0 1 = false := rfl
theorem b11 : Nat.beq 1 1 = true := rfl
theorem beqt {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
theorem beqf {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (beqt e) h

inductive T where
  | leaf : ℕ → T
  | node : T → T → T

/-- `look s t x`: the low bits of `x` choose a path, the rest is a tail shifted by `s`. -/
def look (s : ℕ) : T → ℕ → ℕ
  | .leaf v, x => v ^^^ (x <<< s)
  | .node a b, x => bif Nat.beq (x % 2) 1 then look s b (x/2) else look s a (x/2)

abbrev Raw := List (ℕ × List ℕ)
abbrev Cmp := List (ℕ × ℕ × T)

def mul : Cmp → ℕ → ℕ → ℕ
  | [], x, y => x ^^^ y
  | (s,q,t)::L, x, y =>
    bif Nat.beq x 0 then y else bif Nat.beq y 0 then x else
    fc (bif Nat.beq (y % 2) 1 then look s t (x/2) else x/2) fun x' =>
    fc (y/2) fun y' =>
    fc (mul L x' y') fun r =>
    bif Nat.beq (x % 2) 1 then
      (bif Nat.beq (y % 2) 1 then 2 * mul L q r else 2*r+1)
    else (bif Nat.beq (y % 2) 1 then 2*r+1 else 2*r)

def build (L : Cmp) : List ℕ → ℕ → T
  | [], acc => .leaf acc
  | c::cs, acc => .node (build L cs acc) (fc (mul L acc c) fun a => build L cs a)

def comp : Raw → Cmp
  | [] => []
  | (q,cs)::R => (cs.length, q, build (comp R) cs 0) :: comp R

/-! ### Semantics -/
section sem
variable {G : Type} [Group G]

structure Good (ζ : ℕ → G) : Prop where
  hom : ∀ v w, ζ (v ^^^ w) = ζ v * ζ w
  cen : ∀ v g, ζ v * g = g * ζ v

theorem Good.zero {ζ : ℕ → G} (h : Good ζ) : ζ 0 = 1 := by
  have := h.hom 0 0
  simpa using this
theorem Good.sq {ζ : ℕ → G} (h : Good ζ) (v : ℕ) : ζ v * ζ v = 1 := by
  rw [← h.hom, Nat.xor_self, h.zero]

def ev (ζ : ℕ → G) : List G → ℕ → G
  | [], v => ζ v
  | g::gs, v => (if v % 2 = 1 then g else 1) * ev ζ gs (v/2)

theorem xor_shift_mod (v u l : ℕ) : (v ^^^ (u <<< (l+1))) % 2 = v % 2 := by
  have : (v ^^^ (u <<< (l+1))).testBit 0 = v.testBit 0 := by
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]; simp
  rw [Nat.testBit_zero, Nat.testBit_zero] at this
  have := decide_eq_decide.1 this
  omega
theorem xor_shift_div (v u l : ℕ) : (v ^^^ (u <<< (l+1))) / 2 = (v/2) ^^^ (u <<< l) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_shiftLeft]

variable {ζ : ℕ → G}

theorem ev_xor (h : Good ζ) (gs : List G) : ∀ v u, ev ζ gs (v ^^^ (u <<< gs.length)) = ev ζ gs v * ζ u := by
  induction gs with
  | nil => intro v u; simp [ev, h.hom]
  | cons g gs ih =>
    intro v u
    simp only [ev, List.length_cons, xor_shift_mod, xor_shift_div, ih, mul_assoc]

theorem ev_zero (h : Good ζ) (gs : List G) : ev ζ gs 0 = 1 := by
  induction gs with
  | nil => exact h.zero
  | cons g gs ih => simp [ev, ih]

theorem ev_split (h : Good ζ) (gs : List G) (v : ℕ) :
    ev ζ gs v = ev ζ gs (v % 2^gs.length) * ζ (v >>> gs.length) := by
  rw [← ev_xor h]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < gs.length
  · simp [hi, show ¬ gs.length ≤ i by omega]
  · simp [hi, show gs.length ≤ i by omega]

/-- `gs` satisfies the relations `R` with tails evaluated by `ζ` -/
def Sat (ζ : ℕ → G) : List G → Raw → Prop
  | [], [] => True
  | g::gs, (q,cs)::R => g*g = ev ζ gs q ∧ List.Forall₂ (fun h c => h*g = g*ev ζ gs c) gs cs ∧ Sat ζ gs R
  | _, _ => False

theorem Sat.length : ∀ {gs : List G} {R : Raw}, Sat ζ gs R → gs.length = R.length
  | [], [], _ => rfl
  | g::gs, (q,cs)::R, h => by simp [Sat.length h.2.2]
  | [], _::_, h => h.elim
  | _::_, [], h => h.elim

theorem look_build (h : Good ζ) {L : Cmp} {gs : List G} {g : G}
    (hm : ∀ x y, ev ζ gs (mul L x y) = ev ζ gs x * ev ζ gs y) :
    ∀ (hs : List G) (cs : List ℕ), List.Forall₂ (fun h c => h*g = g*ev ζ gs c) hs cs → ∀ acc x,
      g * ev ζ gs (look gs.length (build L cs acc) x) = g * ev ζ gs acc * g⁻¹ * ev ζ hs x * g := by
  intro hs cs hf
  induction hf with
  | nil =>
    intro acc x
    simp only [build, look, ev_xor h, ev]
    rw [mul_assoc _ (ζ x) g, h.cen]; group
  | @cons k c hs cs hk _ ih =>
    intro acc x
    simp only [build, look, fc_eq, ev]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · simp [hx, ih, b01]
    · have : k = g * ev ζ gs c * g⁻¹ := by rw [← hk]; group
      simp only [hx, b11, cond_true, ih, hm, if_true]
      conv_rhs => rw [this]
      group

theorem mul_sound (h : Good ζ) : ∀ (gs : List G) (R : Raw), Sat ζ gs R → ∀ x y,
    ev ζ gs (mul (comp R) x y) = ev ζ gs x * ev ζ gs y
  | [], [], _, x, y => by simp [comp, mul, ev, h.hom]
  | g::gs, (q,cs)::R, hs, x, y => by
    have ih := mul_sound h gs R hs.2.2
    have hl := look_build h ih gs cs hs.2.1 0
    have hlen : cs.length = gs.length := hs.2.1.length_eq.symm
    rw [ev_zero h] at hl
    simp only [comp, mul]
    by_cases hx0 : x = 0
    · subst hx0; simp [ev_zero h, show Nat.beq 0 0 = true from rfl]
    by_cases hy0 : y = 0
    · subst hy0; simp [ev_zero h, beqf hx0, show Nat.beq 0 0 = true from rfl]
    have e1 : Nat.beq x 0 = false := beqf hx0
    have e2 : Nat.beq y 0 = false := beqf hy0
    have hd : ∀ r, (2*r+1)/2 = r := by intro r; omega
    simp only [e1, e2, cond_false, fc_eq, hlen]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · simp [b01, b11, hx, hy, ev, ih]
    · have := hl (x/2)
      simp [b01, b11, hx, hy, ev, ih, hd, ← mul_assoc, Nat.add_mod] at this ⊢
      rw [this]
    · simp [b01, b11, hx, hy, ev, ih, hd, ← mul_assoc, Nat.add_mod]
    · have := hl (x/2)
      simp [b01, b11, hx, hy, ev, ih, hd, ← mul_assoc, Nat.add_mod] at this ⊢
      rw [← hs.1, mul_assoc g g, this]; simp [mul_assoc]
  | [], _::_, h, _, _ => h.elim
  | _::_, [], h, _, _ => h.elim

/-! ### Realisation -/
def Real (ζ : ℕ → G) (gs : List G) (R : Raw) : Prop :=
  Good ζ ∧ Sat ζ gs R ∧ ∀ g, ∃ x, ev ζ gs x = g

/-- product of words -/
def evw (σ : ℕ → ℕ) (m : ℕ) (L : Cmp) : List ℕ → ℕ → ℕ
  | [], v => σ v <<< m
  | w::ws, v => bif Nat.beq (v%2) 1 then fc (evw σ m L ws (v/2)) (fun r => mul L w r) else evw σ m L ws (v/2)

theorem evw_sound (h : Good ζ) {gs : List G} {R : Raw} (hs : Sat ζ gs R) {σ : ℕ → ℕ} {ζ' : ℕ → G}
    (hσ : ∀ v, ζ (σ v) = ζ' v) (ws : List ℕ) : ∀ v,
    ev ζ gs (evw σ gs.length (comp R) ws v) = ev ζ' (ws.map (ev ζ gs)) v := by
  induction ws with
  | nil =>
    intro v
    have := ev_xor h gs 0 (σ v)
    rw [Nat.zero_xor, ev_zero h, one_mul] at this
    simp [evw, ev, this, hσ]
  | cons w ws ih =>
    intro v
    simp only [evw, ev, List.map_cons, fc_eq]
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [b01, b11, hv, ih, mul_sound h gs R hs]

/-- equality up to a tail killed by `kb` -/
def keq (kb : ℕ → Bool) (m a b : ℕ) : Bool :=
  fc (a ^^^ b) fun d => Nat.beq (d % 2^m) 0 && kb (d >>> m)

theorem keq_sound (h : Good ζ) (gs : List G) {kb : ℕ → Bool} (hk : ∀ v, kb v = true → ζ v = 1) {a b : ℕ}
    (hab : keq kb gs.length a b = true) : ev ζ gs a = ev ζ gs b := by
  simp only [keq, fc_eq, Bool.and_eq_true] at hab
  have hab1 := beqt hab.1
  have : a = b ^^^ (((a ^^^ b) >>> gs.length) <<< gs.length) := by
    have h2 : (a ^^^ b) = (((a ^^^ b) >>> gs.length) <<< gs.length) := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hab1)).symm
    rw [← h2, Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [this, ev_xor h, hk _ hab.2, mul_one]

def all2 {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => f a b && all2 f as bs
  | _, _ => false
theorem all2_sound {α β : Type} (f : α → β → Bool) : ∀ as bs, all2 f as bs = true → List.Forall₂ (fun a b => f a b = true) as bs
  | [], [], _ => .nil
  | a::as, b::bs, h => by
    simp only [all2, Bool.and_eq_true] at h
    exact .cons h.1 (all2_sound f as bs h.2)
  | [], _::_, h => by simp [all2] at h
  | _::_, [], h => by simp [all2] at h

def chk (kb : ℕ → Bool) (σ : ℕ → ℕ) (m : ℕ) (L : Cmp) : List ℕ → Raw → Bool
  | [], [] => true
  | w::ws, (q,cs)::R => keq kb m (mul L w w) (evw σ m L ws q) &&
      all2 (fun u c => keq kb m (mul L u w) (mul L w (evw σ m L ws c))) ws cs && chk kb σ m L ws R
  | _, _ => false

theorem chk_sound (h : Good ζ) {gs : List G} {R : Raw} (hs : Sat ζ gs R) {σ : ℕ → ℕ} {ζ' : ℕ → G}
    (hσ : ∀ v, ζ (σ v) = ζ' v) {kb : ℕ → Bool} (hk : ∀ v, kb v = true → ζ v = 1) :
    ∀ ws R', chk kb σ gs.length (comp R) ws R' = true → Sat ζ' (ws.map (ev ζ gs)) R'
  | [], [], _ => trivial
  | w::ws, (q,cs)::R', hc => by
    simp only [chk, Bool.and_eq_true] at hc
    refine ⟨?_, ?_, chk_sound h hs hσ hk ws R' hc.2⟩
    · have := keq_sound h gs hk hc.1.1
      rwa [mul_sound h gs R hs, evw_sound h hs hσ] at this
    · rw [List.forall₂_map_left_iff]
      refine (all2_sound _ _ _ hc.1.2).imp ?_
      intro a b hab
      have := keq_sound h gs hk hab
      rwa [mul_sound h gs R hs, mul_sound h gs R hs, evw_sound h hs hσ] at this
  | [], _::_, h => by simp [chk] at h
  | _::_, [], h => by simp [chk] at h

/-- old generators from new ones, up to tails -/
def back (σ : ℕ → ℕ) (m : ℕ) (L : Cmp) (ws : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, y::ys => Nat.beq (evw σ m L ws y % 2^m) b && back σ m L ws (2*b) ys

theorem ev_basis (h : Good ζ) : ∀ (gs : List G) (i : ℕ) (hi : i < gs.length), ev ζ gs (2^i) = gs[i]
  | g::gs, 0, _ => by simp [ev, ev_zero h]
  | g::gs, i+1, hi => by
    have := ev_basis h gs i (by simpa using hi)
    simp [ev, pow_succ, this]

theorem back_sound {σ : ℕ → ℕ} {m : ℕ} {L : Cmp} {ws : List ℕ} : ∀ (ys : List ℕ) (b : ℕ),
    back σ m L ws b ys = true → ∀ i < ys.length, ∃ y, evw σ m L ws y % 2^m = 2^i * b
  | y::ys, b, h, 0, _ => by
    simp only [back, Bool.and_eq_true] at h
    exact ⟨y, by simpa using beqt h.1⟩
  | y::ys, b, h, i+1, hi => by
    simp only [back, Bool.and_eq_true] at h
    obtain ⟨y, hy⟩ := back_sound ys _ h.2 i (by simpa using hi)
    exact ⟨y, by rw [hy]; ring⟩

/-- subset closed under multiplication containing generators and tails is everything -/
theorem ev_mem (S : Submonoid G) (gs : List G) (h1 : ∀ v, ζ v ∈ S) (h2 : ∀ g ∈ gs, g ∈ S) :
    ∀ v, ev ζ gs v ∈ S := by
  induction gs with
  | nil => exact h1
  | cons g gs ih =>
    intro v
    simp only [ev]
    refine S.mul_mem ?_ (ih (fun g hg => h2 g (by simp [hg])) _)
    split_ifs
    · exact h2 g (by simp)
    · exact S.one_mem

theorem transfer (h : Good ζ) {gs : List G} {R : Raw} (hr : Real ζ gs R) {σ : ℕ → ℕ} {ζ' : ℕ → G}
    (h' : Good ζ') (hσ : ∀ v, ζ (σ v) = ζ' v) {kb : ℕ → Bool} (hk : ∀ v, kb v = true → ζ v = 1)
    {ws ys : List ℕ} {R' : Raw} (hc : chk kb σ gs.length (comp R) ws R' = true)
    (hb : back σ gs.length (comp R) ws 1 ys = true) (hy : ys.length = gs.length)
    (hz : ∀ v, ∃ x, ev ζ' (ws.map (ev ζ gs)) x = ζ v) : Real ζ' (ws.map (ev ζ gs)) R' := by
  have hs := chk_sound h hr.2.1 hσ hk ws R' hc
  refine ⟨h', hs, ?_⟩
  let S : Submonoid G := { carrier := Set.range (ev ζ' (ws.map (ev ζ gs)))
                           one_mem' := ⟨0, ev_zero h' _⟩
                           mul_mem' := by
                            rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
                            exact ⟨_, mul_sound h' _ _ hs a b⟩ }
  intro g
  obtain ⟨x, rfl⟩ := hr.2.2 g
  refine ev_mem S gs hz ?_ x
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨y, hy⟩ := back_sound ys 1 hb i (by omega)
  have e := evw_sound h hr.2.1 hσ ws y
  rw [ev_split h, hy, mul_one, ev_basis h gs i hi] at e
  obtain ⟨u, hu⟩ := hz (evw σ gs.length (comp R) ws y >>> gs.length)
  have h3 : gs[i] = ev ζ' (ws.map (ev ζ gs)) y * ζ (evw σ gs.length (comp R) ws y >>> gs.length) := by
    rw [← e, mul_assoc, h.sq, mul_one]
  rw [h3]
  exact S.mul_mem ⟨y, rfl⟩ ⟨u, hu⟩

end sem

def dot : List Bool → ℕ → Bool
  | [], _ => false
  | b::τ, v => Bool.xor (b && Nat.beq (v%2) 1) (dot τ (v/2))

def lin : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p::ps, v => (bif Nat.beq (v%2) 1 then p else 0) ^^^ lin ps (v/2)

theorem xor_div2 (v w : ℕ) : (v ^^^ w)/2 = v/2 ^^^ w/2 := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_div_two]
theorem beq_xor (v w : ℕ) : Nat.beq ((v ^^^ w)%2) 1 = Bool.xor (Nat.beq (v%2) 1) (Nat.beq (w%2) 1) := by
  have h : ∀ v : ℕ, Nat.beq (v%2) 1 = v.testBit 0 := by
    intro v
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h, Nat.testBit_zero, b01, b11]
  rw [h, h, h, Nat.testBit_xor]

theorem dot_xor (τ : List Bool) : ∀ v w, dot τ (v ^^^ w) = Bool.xor (dot τ v) (dot τ w) := by
  induction τ with
  | nil => intros; rfl
  | cons b τ ih =>
    intro v w
    simp only [dot, xor_div2, beq_xor, ih]
    cases b <;> cases Nat.beq (v%2) 1 <;> cases Nat.beq (w%2) 1 <;> cases dot τ (v/2) <;> cases dot τ (w/2) <;> rfl
theorem dot_zero (τ : List Bool) : dot τ 0 = false := by
  have := dot_xor τ 0 0; simpa using this

theorem dot_lin (τ : List Bool) (φ : List ℕ) : ∀ v, dot τ (lin φ v) = dot (φ.map (dot τ)) v := by
  induction φ with
  | nil => intro v; simp [lin, dot, dot_zero]
  | cons p ps ih =>
    intro v
    simp only [lin, dot, List.map_cons, dot_xor, ih]
    cases Nat.beq (v%2) 1 <;> simp [dot_zero]

theorem dot_shift (τ : List Bool) : ∀ n, dot τ (1 <<< n) = τ.getD n false := by
  induction τ with
  | nil => intro n; rfl
  | cons b τ ih =>
    intro n
    cases n with
    | zero => simp [dot, b11, dot_zero]
    | succ n =>
      have h1 : (1 <<< (n+1)) % 2 = 0 := by rw [Nat.shiftLeft_eq, pow_succ]; omega
      have h2 : (1 <<< (n+1)) / 2 = 1 <<< n := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]; omega
      simp [dot, h1, h2, ih, b01]

section
variable {G : Type} [Group G]

def zl (z : G) (τ : List Bool) (v : ℕ) : G := if dot τ v then z else 1

theorem zl_good {z : G} (hz : ∀ g, z*g = g*z) (h2 : z*z = 1) (τ : List Bool) : Good (zl z τ) where
  hom v w := by
    simp only [zl, dot_xor]
    cases dot τ v <;> cases dot τ w <;> simp [h2]
  cen v g := by simp only [zl]; split_ifs <;> simp [hz]

theorem one_good : Good (fun _ : ℕ => (1:G)) := ⟨by simp, by simp⟩

theorem ev_small {ζ : ℕ → G} (h : Good ζ) (gs : List G) (v : ℕ) (hv : v < 2^gs.length) :
    ev ζ gs v = ev (fun _ => 1) gs v := by
  induction gs generalizing v with
  | nil => have : v = 0 := by simpa using hv
           subst this; simp [ev, h.zero]
  | cons g gs ih =>
    simp only [ev]; rw [ih]
    simp only [List.length_cons, pow_succ] at hv; omega

theorem ev_one_mul {ζ : ℕ → G} (h : Good ζ) (gs : List G) (v : ℕ) :
    ev ζ gs v = ev (fun _ => 1) gs v * ζ (v >>> gs.length) := by
  rw [ev_split h, ev_split one_good gs v, ev_small h _ _ (Nat.mod_lt _ (by positivity)), mul_one]

/-! ### Lifting a presentation from the quotient by a central involution -/
def covl (l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c::cs, n => (c ^^^ ((1 <<< n) <<< l)) :: covl l cs (n+1)
def cov : Raw → ℕ → Raw
  | [], _ => []
  | (q,cs)::R, n => (q ^^^ ((1 <<< n) <<< cs.length), covl cs.length cs (n+1)) :: cov R (n+1+cs.length)

open Classical in
noncomputable def errl (g : G) (gs : List G) : List G → List ℕ → List Bool
  | h::hs, c::cs => decide (h*g ≠ g*ev (fun _ => 1) gs c) :: errl g gs hs cs
  | _, _ => []
open Classical in
noncomputable def errs : List G → Raw → List Bool
  | g::gs, (q,cs)::R => decide (g*g ≠ ev (fun _ => 1) gs q) :: (errl g gs gs cs ++ errs gs R)
  | _, _ => []

/-- satisfied up to `z` -/
def Sat' (z : G) : List G → Raw → Prop
  | [], [] => True
  | g::gs, (q,cs)::R => (g*g = ev (fun _ => 1) gs q ∨ g*g = ev (fun _ => 1) gs q * z) ∧ q < 2^gs.length ∧
      List.Forall₂ (fun h c => (h*g = g*ev (fun _ => 1) gs c ∨ h*g = g*ev (fun _ => 1) gs c * z) ∧ c < 2^gs.length) gs cs ∧ Sat' z gs R
  | _, _ => False

theorem one_err {z a : G} (gs : List G) (hz : Good (zl z [])) {τ : List Bool} (hτ : Good (zl z τ))
    {n c : ℕ} (hc : c < 2^gs.length) {g : G}
    (h : a = g * ev (fun _ => 1) gs c ∨ a = g * ev (fun _ => 1) gs c * z)
    (hd : τ.getD n false = true ↔ a ≠ g * ev (fun _ => 1) gs c) :
    a = g * ev (zl z τ) gs (c ^^^ ((1 <<< n) <<< gs.length)) := by
  rw [ev_xor hτ, ev_small hτ _ _ hc, zl, dot_shift]
  by_cases h1 : a = g * ev (fun _ => 1) gs c
  · have : τ.getD n false = false := by
      rw [← Bool.not_eq_true]; intro h2; exact hd.1 h2 h1
    rw [this]; simpa using h1
  · rw [hd.2 h1]
    simpa [mul_assoc] using h.resolve_left h1

theorem covl_sat {z g : G} (hz : ∀ τ, Good (zl z τ)) {τ : List Bool} (gs : List G) :
    ∀ (hs : List G) (cs : List ℕ) (n : ℕ),
    List.Forall₂ (fun h c => (h*g = g*ev (fun _ => 1) gs c ∨ h*g = g*ev (fun _ => 1) gs c * z) ∧ c < 2^gs.length) hs cs →
    (∀ j, j < (errl g gs hs cs).length → τ.getD (n+j) false = (errl g gs hs cs).getD j false) →
    List.Forall₂ (fun h c => h*g = g*ev (zl z τ) gs c) hs (covl gs.length cs n)
  | [], [], n, _, _ => .nil
  | h::hs, c::cs, n, hf, hj => by
    cases hf with
    | cons h1 h2 =>
    refine .cons ?_ (covl_sat hz gs hs cs (n+1) h2 ?_)
    · refine one_err gs (hz _) (hz _) h1.2 h1.1 ?_
      have := hj 0 (by simp [errl])
      simp only [Nat.add_zero] at this
      rw [this]; simp [errl]
    · intro j hj'
      have := hj (j+1) (by simp [errl, hj'])
      rw [show n + 1 + j = n + (j+1) by ring, this]; simp [errl]
  | [], _::_, _, h, _ => by cases h
  | _::_, [], _, h, _ => by cases h

theorem errl_length (g : G) (gs : List G) : ∀ (hs : List G) (cs : List ℕ), hs.length = cs.length →
    (errl g gs hs cs).length = cs.length
  | [], [], _ => rfl
  | h::hs, c::cs, hh => by simp [errl, errl_length g gs hs cs (by simpa using hh)]
  | [], _::_, h => by simp at h
  | _::_, [], h => by simp at h

theorem cov_sat {z : G} (hz : ∀ τ, Good (zl z τ)) {τ : List Bool} : ∀ (gs : List G) (R : Raw) (n : ℕ),
    Sat' z gs R → (∀ j, j < (errs gs R).length → τ.getD (n+j) false = (errs gs R).getD j false) →
    Sat (zl z τ) gs (cov R n)
  | [], [], n, _, _ => trivial
  | g::gs, (q,cs)::R, n, h, hj => by
    have hl : gs.length = cs.length := h.2.2.1.length_eq
    have hel := errl_length g gs gs cs hl
    simp only [cov, ← hl]
    refine ⟨?_, covl_sat hz gs gs cs (n+1) h.2.2.1 ?_, cov_sat hz gs R _ h.2.2.2 ?_⟩
    · have h1 := h.1
      have := one_err (a := g*g) (g := 1) (n := n) gs (hz []) (hz τ) h.2.1 (by simpa using h1) ?_
      · simpa using this
      have := hj 0 (by simp [errs])
      simp only [Nat.add_zero] at this
      rw [this]; simp [errs]
    · intro j hj'
      have := hj (j+1) (by simp [errs]; omega)
      rw [show n + 1 + j = n + (j+1) by ring, this]
      simp [errs, List.getElem?_append_left hj']
    · intro j hj'
      have := hj (j+1+cs.length) (by simp [errs, hel]; omega)
      rw [show n + 1 + gs.length + j = n + (j+1+cs.length) by rw [hl]; ring, this]
      rw [errs, show j+1+cs.length = (cs.length + j)+1 by ring, List.getD_cons_succ]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hel]; simp
  | [], _::_, _, h, _ => h.elim
  | _::_, [], _, h, _ => h.elim

def wf : Raw → Bool
  | [] => true
  | (q,cs)::R => Nat.blt q (2^cs.length) && cs.all (fun c => Nat.blt c (2^cs.length)) && wf R

theorem ev_map {H : Type} [Group H] (f : G →* H) (gs : List G) : ∀ v,
    f (ev (fun _ => 1) gs v) = ev (fun _ => 1) (gs.map f) v := by
  induction gs with
  | nil => intro v; simp [ev]
  | cons g gs ih => intro v; simp only [ev, List.map_cons, map_mul, ih]; split_ifs <;> simp

theorem lift_sat {H : Type} [Group H] (f : G →* H) {z : G} (hk : ∀ g, f g = 1 → g = 1 ∨ g = z)  :
    ∀ (gs : List G) (R : Raw), wf R = true → Sat (fun _ => 1) (gs.map f) R → Sat' z gs R
  | [], [], _, _ => trivial
  | g::gs, (q,cs)::R, hw, h => by
    simp only [wf, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hw
    have hl : gs.length = cs.length := by have := h.2.1.length_eq; simpa using this
    have key : ∀ a b : G, f a = f b → a = b ∨ a = b * z := by
      intro a b hab
      rcases hk (b⁻¹ * a) (by simp [hab]) with h | h
      · left; exact (inv_mul_eq_one.1 h).symm
      · right; rw [← h]; group
    refine ⟨key _ _ ?_, by rw [hl]; exact hw.1.1, ?_, lift_sat f hk gs R hw.2 h.2.2⟩
    · rw [ev_map, map_mul]; exact h.1
    · have h2 := h.2.1
      rw [List.forall₂_map_left_iff] at h2
      rw [List.forall₂_iff_get] at h2 ⊢
      refine ⟨h2.1, fun i h1 h3 => ⟨key _ _ ?_, by rw [hl]; exact hw.1.2 _ (List.get_mem _ _)⟩⟩
      rw [map_mul, map_mul, ev_map]; exact h2.2 i h1 h3
  | [], _::_, _, h => h.elim
  | _::_, [], _, h => h.elim

theorem lift_real {H : Type} [Group H] (f : G →* H) (hf : Function.Surjective f) {z : G}
    (hz : ∀ g, z*g = g*z) (h2 : z*z = 1) (hk : ∀ g, f g = 1 → g = 1 ∨ g = z) {R : Raw} (hw : wf R = true)
    {hs : List H} (hr : Real (fun _ => 1) hs R) :
    ∃ gs τ, Real (zl z (true::τ)) gs (cov R 1) ∧ gs.length = hs.length := by
  have hg := zl_good hz h2
  obtain ⟨gs, rfl⟩ : ∃ gs : List G, gs.map f = hs :=
    ⟨hs.map (Function.surjInv hf), by simp [Function.comp_def, Function.surjInv_eq]⟩
  have hs' := lift_sat f hk gs R hw hr.2.1
  refine ⟨gs, errs gs R, ⟨hg _, cov_sat hg gs R 1 hs' ?_, ?_⟩, by simp⟩
  · intro j _
    rw [add_comm, List.getD_cons_succ]
  · intro g
    obtain ⟨x, hx⟩ := hr.2.2 (f g)
    rw [← ev_map] at hx
    have e := ev_one_mul (hg (true :: errs gs R)) gs x
    have hz1 : zl z (true :: errs gs R) 1 = z := by simp [zl, dot, b11, dot_zero]
    have h3 : ∀ v, zl z (true :: errs gs R) v = 1 ∨ zl z (true :: errs gs R) v = z := by
      intro v; simp only [zl]; split_ifs <;> simp
    have h4 := ev_xor (hg (true :: errs gs R)) gs x 1
    rcases hk (g⁻¹ * ev (fun _ => 1) gs x) (by simp [hx]) with h | h <;>
      rcases h3 (x >>> gs.length) with h5 | h5
    · exact ⟨x, by rw [e, h5, ← inv_mul_eq_one.1 h, mul_one]⟩
    · exact ⟨_, by rw [h4, e, h5, hz1, mul_assoc, h2, mul_one, ← inv_mul_eq_one.1 h]⟩
    · exact ⟨_, by rw [h4, e, h5, hz1, mul_one, eq_mul_of_inv_mul_eq h, mul_assoc, h2, mul_one]⟩
    · exact ⟨x, by rw [e, h5, eq_mul_of_inv_mul_eq h, mul_assoc, h2, mul_one]⟩

/-! ### Reduction modulo known trivial tails -/
def red : List ℕ → ℕ → ℕ
  | [], v => v
  | b::B, v => fc (v ^^^ b) fun w => bif Nat.ble w v then red B w else red B v

theorem red_sound {ζ : ℕ → G} (h : Good ζ) : ∀ (B : List ℕ), (∀ b ∈ B, ζ b = 1) → ∀ v, ζ (red B v) = ζ v
  | [], _, v => rfl
  | b::B, hB, v => by
    have ih := red_sound h B (fun b hb => hB b (by simp [hb]))
    simp only [red, fc_eq]
    cases Nat.ble (v ^^^ b) v
    · simp [ih]
    · simp [ih, h.hom, hB b (by simp)]

def tst (m : ℕ) (L : Cmp) : List (ℕ × ℕ × ℕ) → List ℕ → List ℕ
  | [], B => B
  | (a,b,c)::ts, B =>
    fc (mul L (mul L a b) c ^^^ mul L a (mul L b c)) fun d =>
    fc (d >>> m) fun e =>
    bif Nat.beq (d % 2^m) 0 then tst m L ts (B ++ [red B e]) else tst m L ts B

theorem shift_back {d m : ℕ} (h : d % 2^m = 0) : (d >>> m) <<< m = d := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

theorem tst_sound {ζ : ℕ → G} (h : Good ζ) {gs : List G} {R : Raw} (hs : Sat ζ gs R) : ∀ ts B,
    (∀ b ∈ B, ζ b = 1) → ∀ b ∈ tst gs.length (comp R) ts B, ζ b = 1
  | [], B, hB => hB
  | (a,b,c)::ts, B, hB => by
    simp only [tst, fc_eq]
    cases hd : Nat.beq ((mul (comp R) (mul (comp R) a b) c ^^^ mul (comp R) a (mul (comp R) b c)) % 2^gs.length) 0
    · exact tst_sound h hs ts B hB
    · refine tst_sound h hs ts _ ?_
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hB x hx
      · rw [List.mem_singleton.1 hx, red_sound h B hB]
        have h1 := shift_back (beqt hd)
        have h2 := ev_xor h gs (mul (comp R) a (mul (comp R) b c)) ((mul (comp R) (mul (comp R) a b) c ^^^ mul (comp R) a (mul (comp R) b c)) >>> gs.length)
        rw [h1, Nat.xor_comm (mul (comp R) (mul (comp R) a b) c), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
        simp only [mul_sound h gs R hs] at h2
        rw [mul_assoc] at h2
        rw [Nat.xor_comm]
        exact (left_eq_mul.1 h2)

/-- first check: `P` (with tails in few parameters) is the general extension -/
def stA (m : ℕ) (R : Raw) (ts : List (ℕ × ℕ × ℕ)) (ws φ ys : List ℕ) (P : Raw) : Bool :=
  let L := comp (cov R 1)
  let B := tst m L ts []
  wf R && Nat.beq ys.length m && chk (fun v => Nat.beq (red B v) 0) (lin (1::φ)) m L ws P && back (lin (1::φ)) m L ws 1 ys

theorem stA_sound {H : Type} [Group H] (f : G →* H) (hf : Function.Surjective f) {z : G}
    (hz : ∀ g, z*g = g*z) (h2 : z*z = 1) (hk : ∀ g, f g = 1 → g = 1 ∨ g = z) {R : Raw}
    {hs : List H} (hr : Real (fun _ => 1) hs R) {ts ws φ ys P}
    (hc : stA hs.length R ts ws φ ys P = true) :
    ∃ gs τ, Real (zl z (true::τ)) gs P ∧ τ.length = φ.length := by
  simp only [stA, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hw, hy⟩, hc⟩, hb⟩ := hc
  obtain ⟨gs, τ, hr', hl⟩ := lift_real f hf hz h2 hk hw hr
  have hg := zl_good hz h2
  rw [← hl] at hc hb hy
  have hτ : dot (true::τ) 1 = true := by simp [dot, b11, dot_zero]
  refine ⟨ws.map (ev (zl z (true::τ)) gs), φ.map (dot (true::τ)), ?_, by simp⟩
  have hσ : ∀ v, zl z (true::τ) (lin (1::φ) v) = zl z (true :: φ.map (dot (true::τ))) v := by
    intro v; simp only [zl, dot_lin, List.map_cons, hτ]
  refine transfer (hg _) hr' (hg _) hσ (kb := _) ?_ hc hb (beqt hy) ?_
  · intro v hv
    rw [← red_sound (hg _) _ (tst_sound (hg _) hr'.2.1 ts [] (by simp)) v, beqt hv, (hg _).zero]
  · intro v
    have h1 : zl z (true :: φ.map (dot (true::τ))) 1 = z := by simp [zl, dot, b11, dot_zero]
    have := fun u => ev_xor (hg (true :: φ.map (dot (true::τ)))) (ws.map (ev (zl z (true::τ)) gs)) 0 u
    simp only [Nat.zero_xor, ev_zero (hg _), one_mul] at this
    by_cases hv : dot (true::τ) v = true
    · exact ⟨_, by rw [this 1, h1]; simp [zl, hv]⟩
    · exact ⟨0, by rw [ev_zero (hg _)]; simp [zl, hv]⟩

/-- third check: identify a surviving extension -/
def stC (m : ℕ) (L : Cmp) (τ : List Bool) (ws ys : List ℕ) (yz : ℕ) (R' : Raw) : Bool :=
  Nat.beq ys.length m && keq (fun v => !dot τ v) m (evw (fun _ => 0) m L ws yz) (1 <<< m) &&
  chk (fun v => !dot τ v) (fun _ => 0) m L ws R' && back (fun _ => 0) m L ws 1 ys

theorem stC_sound {z : G} (hz : ∀ g, z*g = g*z) (h2 : z*z = 1) {τ : List Bool} {gs : List G} {P : Raw}
    (hr : Real (zl z (true::τ)) gs P) {ws ys yz R'}
    (hc : stC gs.length (comp P) (true::τ) ws ys yz R' = true) :
    ∃ hs : List G, Real (fun _ => 1) hs R' := by
  simp only [stC, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hy, he⟩, hc⟩, hb⟩ := hc
  have hg := zl_good hz h2
  have hkb : ∀ v, (!dot (true::τ) v) = true → zl z (true::τ) v = 1 := by
    intro v hv; simp only [Bool.not_eq_true'] at hv; simp [zl, hv]
  have hσ : ∀ v : ℕ, zl z (true::τ) ((fun _ => 0) v) = (fun _ => (1:G)) v := fun v => (hg _).zero
  refine ⟨_, transfer (hg _) hr one_good hσ hkb hc hb (beqt hy) ?_⟩
  intro v
  have h1 : zl z (true::τ) 1 = z := by simp [zl, dot, b11, dot_zero]
  have h3 := keq_sound (hg _) gs hkb he
  have h4 := ev_xor (hg (true::τ)) gs 0 1
  rw [Nat.zero_xor, ev_zero (hg _), one_mul, h1] at h4
  rw [h4, evw_sound (hg _) hr.2.1 hσ] at h3
  by_cases hv : dot (true::τ) v = true
  · exact ⟨yz, by rw [h3]; simp [zl, hv]⟩
  · exact ⟨0, by rw [ev_zero one_good]; simp [zl, hv]⟩
end

def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allN n f
theorem allN_sound : ∀ (n : ℕ) (f : ℕ → Bool), allN n f = true → ∀ x < n, f x = true
  | n+1, f, h, x, hx => by
    simp only [allN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | rfl
    · exact allN_sound n f h.2 x h1
    · exact h.1

def ent (tb x : ℕ) : ℕ := (tb >>> (13*x)) % 8192

def wev (L : Cmp) : List ℕ → ℕ
  | [] => 0
  | a::w => fc (wev L w) fun r => mul L (2^a) r

def wchk (m : ℕ) (L : Cmp) (gn : List (ℕ × ℕ)) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | b, w::ws => Nat.beq (wev L w % 2^m) b && w.all (fun a => gn.any fun p => Nat.beq p.1 a) && wchk m L gn (2*b) ws

def rchk (m tb : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | c, x::xs => Nat.beq (ent tb x) c && Nat.blt x (2^m) && rchk m tb (c+1) xs

def stB (m : ℕ) (L : Cmp) (tb : ℕ) (S : List (List ℕ)) (gn : List (ℕ × ℕ)) (wd : List (List ℕ)) (rp : List ℕ) : Bool :=
  gn.all (fun p => Nat.beq (mul L p.2 (2^p.1)) 0) &&
  allN (2^m) (fun x => fc (ent tb x) fun ex => gn.all fun p =>
    fc (mul L (mul L p.2 x) (2^p.1)) fun v => fc (ent tb (v % 2^m)) fun ey =>
      Nat.beq (ex % 32) (ey % 32) && Nat.beq (red (S.getD (ex % 32) []) ((ex/32) ^^^ (ey/32) ^^^ (v >>> m))) 0) &&
  Nat.beq wd.length m && wchk m L gn 1 wd && rchk m tb 0 rp && Nat.beq rp.length S.length && Nat.ble S.length 32

def reg (τ : List Bool) (s : List ℕ) : Bool := s.all fun v => !dot τ v
def cnt (τ : List Bool) : List (List ℕ) → ℕ
  | [] => 0
  | s::S => (bif reg τ s then 2 else 1) + cnt τ S

theorem cnt_eq (τ : List Bool) (S : List (List ℕ)) :
    ((Finset.range S.length ×ˢ (Finset.univ : Finset Bool)).filter (fun p => p.2 = true → reg τ (S.getD p.1 []) = true)).card = cnt τ S := by
  have h1 : ∀ (S : List (List ℕ)), cnt τ S = ∑ c ∈ Finset.range S.length, (if reg τ (S.getD c []) = true then 2 else 1) := by
    intro S
    induction S with
    | nil => rfl
    | cons s S ih =>
      rw [List.length_cons, Finset.sum_range_succ', cnt, ih, add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      cases reg τ s <;> simp
  rw [h1, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : reg τ (S.getD c []) = true
  · simp only [h]; simp
  · simp only [h]; simp

section
variable {G : Type} [Group G]

theorem wev_mem {ζ : ℕ → G} (h : Good ζ) {gs : List G} {R : Raw} (hs : Sat ζ gs R) (A : Submonoid G)
    (w : List ℕ) (hw : ∀ a ∈ w, ev ζ gs (2^a) ∈ A) : ev ζ gs (wev (comp R) w) ∈ A := by
  induction w with
  | nil => simp [wev, ev_zero h, A.one_mem]
  | cons a w ih =>
    simp only [wev, fc_eq, mul_sound h gs R hs]
    exact A.mul_mem (hw a (by simp)) (ih fun a ha => hw a (by simp [ha]))

theorem wchk_sound {m : ℕ} {L : Cmp} {gn : List (ℕ × ℕ)} : ∀ (ws : List (List ℕ)) (b : ℕ), wchk m L gn b ws = true →
    ∀ i < ws.length, ∃ w, wev L w % 2^m = 2^i*b ∧ ∀ a ∈ w, ∃ p ∈ gn, p.1 = a
  | w::ws, b, h, 0, _ => by
    simp only [wchk, Bool.and_eq_true] at h
    refine ⟨w, by simpa using beqt h.1.1, ?_⟩
    intro a ha
    have := (List.all_eq_true.1 h.1.2) a ha
    obtain ⟨p, hp, h3⟩ := List.any_eq_true.1 this
    exact ⟨p, hp, beqt h3⟩
  | w::ws, b, h, i+1, hi => by
    simp only [wchk, Bool.and_eq_true] at h
    obtain ⟨w', h1, h2⟩ := wchk_sound ws _ h.2 i (by simpa using hi)
    exact ⟨w', by rw [h1]; ring, h2⟩

theorem rchk_sound {m tb : ℕ} : ∀ (xs : List ℕ) (c : ℕ), rchk m tb c xs = true →
    ∀ i < xs.length, ∃ x < 2^m, ent tb x = c + i
  | x::xs, c, h, 0, _ => by
    simp only [rchk, Bool.and_eq_true, Nat.blt_eq] at h
    exact ⟨x, h.1.2, by simpa using beqt h.1.1⟩
  | x::xs, c, h, i+1, hi => by
    simp only [rchk, Bool.and_eq_true] at h
    obtain ⟨y, h1, h2⟩ := rchk_sound xs _ h.2 i (by simpa using hi)
    exact ⟨y, h1, by rw [h2]; ring⟩

theorem red_dot (τ : List Bool) (B : List ℕ) (hB : reg τ B = true) (v : ℕ) (h : red B v = 0) : dot τ v = false := by
  have hg : Good (zl (Multiplicative.ofAdd (1 : ZMod 2)) τ) := zl_good (fun g => mul_comm _ _) (by decide) τ
  have := red_sound hg B (by
    intro b hb
    have := List.all_eq_true.1 hB b hb
    simp only [Bool.not_eq_true'] at this
    simp [zl, this]) v
  rw [h, hg.zero] at this
  by_contra hv
  rw [Bool.not_eq_false] at hv
  simp only [zl, hv, if_true] at this
  exact absurd this (by decide)

theorem stB_sound [Finite G] {z : G} (hz : ∀ g, z*g = g*z) (h2 : z*z = 1) (hz1 : z ≠ 1) {τ : List Bool} {gs : List G}
    {P : Raw} (hr : Real (zl z (true::τ)) gs P) (hcard : Nat.card G = 2^(gs.length+1)) {tb S gn wd rp}
    (hc : stB gs.length (comp P) tb S gn wd rp = true) : cnt (true::τ) S ≤ Nat.card (ConjClasses G) := by
  classical
  simp only [stB, Bool.and_eq_true, List.all_eq_true, fc_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hinv, hinvt⟩, hwl⟩, hwd⟩, hrp⟩, hrl⟩, h32⟩ := hc
  have hinvt := allN_sound _ _ hinvt
  have hg := zl_good hz h2 (true::τ)
  set ζ := zl z (true::τ) with hζ
  set m := gs.length with hm
  let F : Fin (2^m) × Bool → G := fun p => ev ζ gs p.1 * (if p.2 then z else 1)
  have hF : ∀ v, ev ζ gs v = F (⟨v % 2^m, Nat.mod_lt _ (by positivity)⟩, dot (true::τ) (v >>> m)) := by
    intro v; rw [ev_split hg]; rfl
  have hsurj : Function.Surjective F := by
    intro g; obtain ⟨x, rfl⟩ := hr.2.2 g; exact ⟨_, (hF x).symm⟩
  have hbij : Function.Bijective F := by
    haveI := Fintype.ofFinite G
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    rw [← Nat.card_eq_fintype_card (α := G), hcard]; simp [pow_succ]
  let E := Equiv.ofBijective F hbij
  let lb : Fin (2^m) × Bool → ℕ × Bool := fun p =>
    (ent tb p.1 % 32, reg (true::τ) (S.getD (ent tb p.1 % 32) []) && Bool.xor p.2 (dot (true::τ) (ent tb p.1 / 32)))
  let lab : G → ℕ × Bool := fun g => lb (E.symm g)
  have hlab : ∀ p, lab (F p) = lb p := by
    intro p; show lb (E.symm (E p)) = _; simp
  let A : Submonoid G := { carrier := {g | ∀ h, lab (g⁻¹ * h * g) = lab h}
                           one_mem' := by intro h; simp
                           mul_mem' := by
                            intro a b ha hb h
                            have : (a*b)⁻¹ * h * (a*b) = b⁻¹ * (a⁻¹ * h * a) * b := by group
                            rw [this, hb, ha] }
  have hzA : ∀ v, ζ v ∈ A := by
    intro v h
    rw [mul_assoc, ← hg.cen]; simp
  have hgen : ∀ p ∈ gn, ev ζ gs (2^p.1) ∈ A := by
    intro p hp h
    obtain ⟨⟨x, b⟩, rfl⟩ := hsurj h
    have hi : (ev ζ gs (2^p.1))⁻¹ = ev ζ gs p.2 := by
      symm; apply eq_inv_of_mul_eq_one_left
      rw [← mul_sound hg gs P hr.2.1, beqt (hinv p hp), ev_zero hg]
    have hx := List.all_eq_true.1 (hinvt x x.2) p hp
    simp only [Bool.and_eq_true] at hx
    set v := mul (comp P) (mul (comp P) p.2 x) (2^p.1) with hv
    have e1 : (ev ζ gs (2^p.1))⁻¹ * F (x,b) * ev ζ gs (2^p.1) = F (⟨v % 2^m, Nat.mod_lt _ (by positivity)⟩, Bool.xor b (dot (true::τ) (v >>> m))) := by
      have : (ev ζ gs (2^p.1))⁻¹ * F (x,b) * ev ζ gs (2^p.1) = ev ζ gs v * (if b then z else 1) := by
        rw [hi, hv, mul_sound hg gs P hr.2.1, mul_sound hg gs P hr.2.1]
        simp only [F]
        cases b
        · simp
        · simp only [if_true]; rw [mul_assoc, mul_assoc, mul_assoc, hz, mul_assoc]
      rw [this, hF v]
      simp only [F]
      cases b <;> cases dot (true::τ) (v >>> m) <;> simp [mul_assoc, h2]
    rw [e1, hlab, hlab]
    simp only [lb]
    have h3 := beqt hx.1
    rw [← h3]
    refine Prod.ext rfl ?_
    simp only
    cases hreg : reg (true::τ) (S.getD (ent tb x % 32) []) with
    | false => rfl
    | true =>
      have := red_dot _ _ hreg _ (beqt hx.2)
      rw [dot_xor, dot_xor] at this
      revert this
      cases b <;> cases dot (true::τ) (v >>> m) <;> cases dot (true::τ) (ent tb x / 32) <;>
        cases dot (true::τ) (ent tb (v % 2^m) / 32) <;> simp
  have hall : ∀ g, g ∈ A := by
    intro g
    obtain ⟨x, rfl⟩ := hr.2.2 g
    refine ev_mem A gs hzA ?_ x
    intro g hgm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgm
    obtain ⟨w, hw1, hw2⟩ := wchk_sound wd 1 hwd i (by rw [beqt hwl]; exact hi)
    have h3 := wev_mem hg hr.2.1 A w (by
      intro a ha; obtain ⟨p, hp, rfl⟩ := hw2 a ha; exact hgen p hp)
    rw [ev_split hg, hw1, mul_one, ev_basis hg gs i hi] at h3
    have := A.mul_mem h3 (hzA (wev (comp P) w >>> gs.length))
    rwa [mul_assoc, hg.sq, mul_one] at this
  let clab : ConjClasses G → ℕ × Bool := Quotient.lift lab (by
    intro a b hab
    obtain ⟨c, hc⟩ := isConj_iff.1 hab
    rw [← hc]
    have := hall c (c * a * c⁻¹)
    rw [← this]; congr 1; group)
  haveI := Fintype.ofFinite (ConjClasses G)
  rw [← cnt_eq, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := clab))
  rintro ⟨c, b⟩ hcb
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hcb
  obtain ⟨x, hx1, hx2⟩ := rchk_sound rp 0 hrp c (by rw [beqt hrl]; exact hcb.1)
  have h32 := Nat.le_of_ble_eq_true h32
  refine Finset.mem_image.2 ⟨ConjClasses.mk (F (⟨x,hx1⟩, b)), Finset.mem_univ _, ?_⟩
  show lab (F (⟨x,hx1⟩, b)) = _
  rw [hlab]
  have e3 : ent tb x % 32 = c := by rw [hx2]; omega
  have e4 : ent tb x / 32 = 0 := by rw [hx2]; omega
  simp only [lb, e3, e4, dot_zero]
  cases b
  · simp
  · rw [hcb.2 rfl]; rfl
end

/-! ### One step of the descent -/
structure Srv where
  code : ℕ
  tgt : ℕ
  ws : List ℕ
  ys : List ℕ
  yz : ℕ

structure Cert where
  R : Raw
  ts : List (ℕ × ℕ × ℕ)
  ws : List ℕ
  phi : List ℕ
  P : Raw
  tb : ℕ
  S : List (List ℕ)
  gn : List (ℕ × ℕ)
  wd : List (List ℕ)
  rp : List ℕ
  sv : List Srv

def allB : ℕ → ℕ → ℕ → List Bool → (ℕ → List Bool → Bool) → Bool
  | 0, _, c, τ, f => f c τ
  | n+1, p, c, τ, f => fc (p/2) fun p' => allB n p' c (false::τ) f && fc (c+p') fun c' => allB n p' c' (true::τ) f

theorem allB_sound (f : ℕ → List Bool → Bool) : ∀ n p c τ, allB n p c τ f = true →
    ∀ σ : List Bool, σ.length = n → ∃ d, f d (σ.reverse ++ τ) = true
  | 0, p, c, τ, h, σ, hσ => by
    rw [List.length_eq_zero_iff] at hσ; subst hσ; exact ⟨c, h⟩
  | n+1, p, c, τ, h, b::σ, hσ => by
    simp only [allB, fc_eq, Bool.and_eq_true] at h
    cases b
    · obtain ⟨d, hd⟩ := allB_sound f n _ _ _ h.1 σ (by simpa using hσ)
      exact ⟨d, by simpa using hd⟩
    · obtain ⟨d, hd⟩ := allB_sound f n _ _ _ h.2 σ (by simpa using hσ)
      exact ⟨d, by simpa using hd⟩

def step (m : ℕ) (C : Cert) (nx : List Raw) : Bool :=
  let L := comp C.P
  Nat.beq C.R.length m && Nat.beq C.P.length m &&
  stA m C.R C.ts C.ws C.phi ((List.range m).map (2^·)) C.P &&
  stB m L C.tb C.S C.gn C.wd C.rp &&
  allB C.phi.length (2^C.phi.length) 0 [] fun c τ =>
    Nat.ble (13+m) (cnt (true::τ) C.S) ||
    C.sv.any fun s => Nat.beq s.code c && (match nx[s.tgt]? with
      | some R' => stC m L (true::τ) s.ws s.ys s.yz R'
      | none => false)

/-- `G` has one of the listed presentations -/
def Lst (G : Type) [Group G] (Rs : List Raw) : Prop := ∃ R ∈ Rs, ∃ gs : List G, Real (fun _ => 1) gs R

theorem step_sound {G H : Type} [Group G] [Finite G] [Group H] (f : G →* H) (hf : Function.Surjective f) {z : G}
    (hz : ∀ g, z*g = g*z) (h2 : z*z = 1) (hz1 : z ≠ 1) (hk : ∀ g, f g = 1 → g = 1 ∨ g = z) {m : ℕ}
    (hcard : Nat.card G = 2^(m+1)) (hcc : Nat.card (ConjClasses G) ≤ 12 + m)
    {C : Cert} {nx : List Raw} (hs : step m C nx = true) (hr : ∃ hs : List H, Real (fun _ => 1) hs C.R) : Lst G nx := by
  simp only [step, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨hm1, hm2⟩, hA⟩, hB⟩, hall⟩ := hs
  obtain ⟨hs, hr⟩ := hr
  have hl : hs.length = m := by rw [hr.2.1.length, beqt hm1]
  obtain ⟨gs, τ, hr', hτ⟩ := stA_sound f hf hz h2 hk hr (by rw [hl]; exact hA)
  have hl' : gs.length = m := by rw [hr'.2.1.length, beqt hm2]
  have hcount := stB_sound hz h2 hz1 hr' (by rw [hl']; exact hcard) (by rw [hl']; exact hB)
  obtain ⟨d, hd⟩ := allB_sound _ _ _ _ _ hall τ.reverse (by simpa using hτ)
  simp only [List.reverse_reverse, List.append_nil, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hd
  rcases hd with hd | ⟨s, _, _, hs⟩
  · have := Nat.le_of_ble_eq_true hd; omega
  · cases hn : nx[s.tgt]? with
    | none => simp [hn] at hs
    | some R' =>
      simp only [hn] at hs
      exact ⟨R', List.mem_of_getElem? hn, stC_sound hz h2 hr' (by rw [hl']; exact hs)⟩

/-- every group of order `2^(m+1)` with few classes has a central involution to divide out -/
theorem descend {m : ℕ} {Cs : List Cert} {nx : List Raw} (hs : Cs.all (fun C => step m C nx) = true)
    (ih : ∀ (H : Type) [Group H] [Finite H], Nat.card H = 2^m → Nat.card (ConjClasses H) ≤ 11 + m → Lst H (Cs.map Cert.R))
    (G : Type) [Group G] [Finite G] (hc : Nat.card G = 2^(m+1)) (hcc : Nat.card (ConjClasses G) ≤ 12 + m) : Lst G nx := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card hc
  haveI : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hc]; exact Nat.one_lt_two_pow (by omega)
  haveI := hp.center_nontrivial
  have hpc : IsPGroup 2 (Subgroup.center G) := hp.to_subgroup _
  obtain ⟨n, hn0, hn⟩ := (IsPGroup.nontrivial_iff_card hpc).1 inferInstance
  obtain ⟨⟨z, hzc⟩, hzo⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) 2 (by rw [hn]; exact dvd_pow_self _ hn0.ne')
  have hzo : orderOf z = 2 := by rwa [← Subgroup.orderOf_coe] at hzo
  have hz : ∀ g, z*g = g*z := fun g => (Subgroup.mem_center_iff.1 hzc g).symm
  have h2 : z*z = 1 := by rw [← pow_two, ← hzo]; exact pow_orderOf_eq_one z
  have hz1 : z ≠ 1 := by intro h; rw [h, orderOf_one] at hzo; omega
  have hmem : ∀ g, g ∈ Subgroup.zpowers z → g = 1 ∨ g = z := by
    rintro g ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left; show z ^ (2*j) = 1; rw [zpow_mul, zpow_two, h2, one_zpow]
    · right; show z ^ (2*j+1) = z; rw [zpow_add, zpow_mul, zpow_two, h2, one_zpow, one_mul, zpow_one]
  haveI : (Subgroup.zpowers z).Normal := ⟨by
    intro n hn g
    rcases hmem n hn with rfl | rfl
    · simp [Subgroup.one_mem]
    · rw [← hz, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  let f := QuotientGroup.mk' (Subgroup.zpowers z)
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hk : ∀ g, f g = 1 → g = 1 ∨ g = z := fun g hg => hmem g ((QuotientGroup.eq_one_iff g).1 hg)
  have hcq : Nat.card (G ⧸ Subgroup.zpowers z) = 2^m := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z)
    rw [hc, Nat.card_zpowers, hzo, pow_succ] at this; omega
  have hcl : Nat.card (ConjClasses (G ⧸ Subgroup.zpowers z)) ≤ 11 + m := by
    haveI := Fintype.ofFinite (ConjClasses G)
    haveI := Fintype.ofFinite (ConjClasses (G ⧸ Subgroup.zpowers z))
    have h1 : Function.Surjective (ConjClasses.map f) := by
      intro c; obtain ⟨q, rfl⟩ := ConjClasses.exists_rep c
      obtain ⟨g, rfl⟩ := hf q; exact ⟨ConjClasses.mk g, rfl⟩
    have h3 : ¬ Function.Injective (ConjClasses.map f) := by
      intro h
      have h4 : ConjClasses.map f (ConjClasses.mk z) = ConjClasses.map f (ConjClasses.mk 1) := by
        show ConjClasses.mk (f z) = ConjClasses.mk (f 1)
        have h6 : f z = 1 := (QuotientGroup.eq_one_iff z).2 (Subgroup.mem_zpowers z)
        rw [map_one, h6]
      have h5 := ConjClasses.mk_eq_mk_iff_isConj.1 (h h4)
      exact hz1 (isConj_one_left.1 h5)
    rw [Nat.card_eq_fintype_card] at hcc ⊢
    have := Fintype.card_lt_of_surjective_not_injective _ h1 h3
    omega
  obtain ⟨R, hR, hr⟩ := ih _ hcq hcl
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hR
  exact step_sound f hf hz h2 hz1 hk hc hcc (List.all_eq_true.1 hs C hC) hr
def cs0 : List Cert := [
⟨[],[],[],[],[],0x0,[[]],[],[],[0],[⟨0,0,[1],[],1⟩]⟩]
def nx0 : List Raw := [
[(0,[])]]
theorem ok0 : cs0.all (fun C => step 0 C nx0) = true := by decide +kernel
def cs1 : List Cert := [
⟨[(0,[])],[],[1],[2],[(2,[])],0x2000,[[],[]],[(0,5)],[[0]],[0,1],[⟨0,0,[1,2],[1],2⟩,⟨1,1,[1,2],[1],2⟩]⟩]
def nx1 : List Raw := [
[(0,[1]),(0,[])],
[(1,[1]),(0,[])]]
theorem ok1 : cs1.all (fun C => step 1 C nx1) = true := by decide +kernel
def cs2 : List Cert := [
⟨[(0,[1]),(0,[])],[],[1,2],[2,4,8],[(4,[9]),(8,[])],0x18008002000,[[],[4],[4],[4]],[(0,9),(1,34)],[[0],[1]],[0,1,2,3],[⟨0,0,[1,2,4],[1,2],4⟩,⟨1,1,[1,2,4],[1,2],4⟩,⟨2,2,[1,2,4],[1,2],4⟩,⟨3,2,[2,7,4],[3,1],4⟩,⟨4,1,[3,5,4],[6,7],4⟩,⟨5,1,[1,3,4],[1,7],4⟩,⟨6,2,[1,7,4],[1,7],4⟩,⟨7,3,[1,2,4],[1,2],4⟩]⟩,
⟨[(1,[1]),(0,[])],[(1,1,1)],[1,10],[8],[(1,[1]),(2,[])],0x18008002000,[[],[],[],[]],[(0,11)],[[0],[0,0]],[0,1,2,3],[⟨0,1,[7,4,2],[7,4],2⟩,⟨1,4,[1,2,4],[1,2],4⟩]⟩]
def nx2 : List Raw := [
[(0,[1,2]),(0,[1]),(0,[])],
[(2,[1,2]),(0,[1]),(0,[])],
[(0,[3,2]),(0,[1]),(0,[])],
[(2,[3,2]),(1,[1]),(0,[])],
[(1,[1,2]),(1,[1]),(0,[])]]
theorem ok2 : cs2.all (fun C => step 2 C nx2) = true := by decide +kernel
def cs3 : List Cert := [
⟨[(0,[1,2]),(0,[1]),(0,[])],[],[1,2,4],[2,4,8,16,32,64],[(8,[17,34]),(32,[65]),(64,[])],0x3801800a0040018008002000,[[],[8,4],[32,4],[40,4],[8,32],[8,36],[32,12],[40,12]],[(0,17),(1,130),(2,516)],[[0],[1],[2]],[0,1,2,3,4,5,6,7],[⟨2,0,[1,2,4,8],[1,2,4],8⟩,⟨3,0,[7,2,12,8],[15,2,12],8⟩,⟨4,0,[12,3,2,8],[6,4,9],8⟩,⟨5,0,[7,12,10,8],[7,12,10],8⟩,⟨6,0,[1,4,14,8],[1,14,2],8⟩,⟨7,0,[10,5,14,8],[15,9,5],8⟩,⟨10,0,[13,3,4,8],[13,15,4],8⟩,⟨11,1,[1,2,4,8],[1,2,4],8⟩,⟨12,2,[1,2,4,8],[1,2,4],8⟩,⟨13,2,[13,10,3,8],[6,10,15],8⟩,⟨14,2,[11,6,4,8],[7,6,4],8⟩,⟨15,2,[4,6,15,8],[6,3,1],8⟩,⟨16,0,[11,4,1,8],[4,13,2],8⟩,⟨17,2,[15,9,10,8],[10,12,15],8⟩,⟨18,0,[7,9,13,8],[10,5,6],8⟩,⟨19,2,[12,5,3,8],[11,7,9],8⟩,⟨20,0,[15,9,3,8],[10,14,13],8⟩,⟨21,2,[13,3,4,8],[13,7,4],8⟩,⟨22,2,[2,7,9,8],[12,1,15],8⟩,⟨23,0,[12,2,15,8],[7,2,9],8⟩,⟨24,0,[7,12,1,8],[4,15,10],8⟩,⟨25,2,[3,1,4,8],[2,11,4],8⟩,⟨26,0,[11,1,13,8],[2,3,14],8⟩,⟨27,2,[15,13,14,8],[5,3,7],8⟩,⟨28,2,[1,3,4,8],[1,3,4],8⟩,⟨29,0,[6,15,3,8],[3,15,14],8⟩,⟨30,0,[1,4,7,8],[1,7,2],8⟩,⟨31,2,[12,15,6,8],[14,5,9],8⟩,⟨34,2,[10,4,15,8],[7,9,2],8⟩,⟨35,2,[5,4,2,8],[11,4,2],8⟩,⟨36,0,[1,15,10,8],[1,12,7],8⟩,⟨37,1,[12,11,10,8],[6,12,9],8⟩,⟨38,2,[2,6,1,8],[4,1,3],8⟩,⟨39,2,[15,6,11,8],[3,7,13],8⟩,⟨42,2,[3,12,14,8],[7,14,10],8⟩,⟨43,2,[14,4,5,8],[14,3,2],8⟩,⟨44,2,[13,2,1,8],[4,2,5],8⟩,⟨45,2,[7,10,3,8],[6,10,13],8⟩,⟨46,0,[13,9,6,8],[10,7,11],8⟩,⟨47,1,[10,7,6,8],[6,9,5],8⟩,⟨48,0,[7,10,1,8],[4,10,7],8⟩,⟨49,2,[10,1,6,8],[2,9,13],8⟩,⟨50,2,[9,13,10,8],[9,12,3],8⟩,⟨51,0,[15,14,13,8],[3,13,7],8⟩,⟨52,0,[5,10,3,8],[14,10,7],8⟩,⟨53,2,[15,11,6,8],[13,15,11],8⟩,⟨54,0,[13,14,7,8],[14,5,15],8⟩,⟨55,2,[10,7,14,8],[14,9,5],8⟩,⟨56,1,[3,15,1,8],[4,5,3],8⟩,⟨57,2,[15,1,11,8],[2,6,13],8⟩,⟨58,2,[9,5,11,8],[9,5,11],8⟩,⟨59,1,[4,7,13,8],[5,6,1],8⟩,⟨60,2,[15,11,1,8],[4,14,11],8⟩,⟨61,1,[14,7,3,8],[11,7,6],8⟩,⟨62,2,[5,7,11,8],[7,11,14],8⟩,⟨63,1,[9,13,15,8],[9,6,11],8⟩]⟩,
⟨[(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1)],[1,2,20],[4,16,64],[(2,[9,2]),(8,[1]),(8,[])],0x3801800a0040018008002000,[[],[2],[2],[2],[],[2],[2],[2]],[(0,69),(1,34)],[[0],[1],[0,0]],[0,1,2,3,4,5,6,7],[⟨1,3,[1,2,4,8],[1,2,4],8⟩,⟨3,4,[1,2,4,8],[1,2,4],8⟩,⟨5,5,[1,2,4,8],[1,2,4],8⟩,⟨7,5,[5,14,12,8],[5,14,12],8⟩]⟩,
⟨[(0,[3,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1)],[1,2,36],[2,8,16],[(8,[3,18]),(16,[9]),(4,[])],0x180081020040018008002000,[[],[4],[4],[],[4]],[(0,17),(1,66)],[[0],[1],[0,1,0,1]],[0,1,2,3,4],[⟨0,0,[1,2,8,4],[1,2,8],4⟩,⟨1,3,[5,14,8,4],[9,14,8],4⟩,⟨2,6,[1,2,4,8],[1,2,4],8⟩,⟨3,7,[1,2,4,8],[1,2,4],8⟩,⟨4,3,[15,13,12,4],[6,11,8],12⟩,⟨5,4,[13,15,8,4],[13,7,8],4⟩,⟨6,7,[2,13,4,8],[6,1,4],8⟩,⟨7,8,[1,2,4,8],[1,2,4],8⟩]⟩,
⟨[(2,[3,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,2)],[1,2,20],[6,18],[(2,[11,2]),(9,[1]),(0,[])],0x2181080820040018008002000,[[],[],[],[],[]],[(0,5),(1,38)],[[0],[1],[0,0]],[0,1,2,3,4],[⟨0,1,[1,2,8,4],[1,2,8],4⟩,⟨1,4,[6,11,4,12],[7,5,4],12⟩,⟨2,4,[6,1,12,4],[2,9,8],12⟩,⟨3,4,[1,14,4,12],[1,10,4],12⟩]⟩,
⟨[(1,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,2,1),(2,2,2)],[1,18,132],[64],[(1,[1,2]),(1,[1]),(2,[])],0x3801800a0040018008002000,[[],[],[],[],[],[],[],[]],[(0,23)],[[0],[0,0],[0,0,0,0]],[0,1,2,3,4,5,6,7],[]⟩]
def nx3 : List Raw := [
[(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(0,[1,6,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,4]),(0,[1,2]),(1,[1]),(0,[])],
[(0,[3,6,4]),(0,[3,2]),(1,[1]),(0,[])],
[(4,[3,6,4]),(0,[3,2]),(1,[1]),(0,[])],
[(4,[3,6,4]),(2,[3,2]),(1,[1]),(0,[])]]
theorem ok3 : cs3.all (fun C => step 3 C nx3) = true := by decide +kernel
def cs4 : List Cert := [
⟨[(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,2,1)],[1,2,4,72],[2,8,16,32,64,256],[(16,[5,34,68]),(64,[129,34]),(128,[1]),(8,[])],0x438218a0a0090018008202008003801800a0040018008002000,[[],[8,4],[32,8],[36],[32,4],[4,8],[32,8],[36],[8],[40,12]],[(0,33),(1,258),(2,1028)],[[0],[1],[2],[0,1,0,1]],[0,1,2,3,4,5,6,7,8,12],[⟨2,0,[1,2,4,8,16],[1,2,4,8],16⟩,⟨3,0,[5,12,26,16,8],[19,28,18,16],8⟩,⟨4,1,[1,2,4,8,16],[1,2,4,8],16⟩,⟨5,2,[1,2,4,8,16],[1,2,4,8],16⟩,⟨6,3,[1,2,4,8,16],[1,2,4,8],16⟩,⟨7,3,[5,14,20,8,16],[21,14,20,8],16⟩,⟨10,4,[1,2,4,8,16],[1,2,4,8],16⟩,⟨11,4,[21,14,12,24,16],[13,6,28,24],16⟩,⟨12,2,[30,9,20,24,16],[10,13,20,24],16⟩,⟨13,5,[1,2,4,8,16],[1,2,4,8],16⟩,⟨14,6,[1,2,4,8,16],[1,2,4,8],16⟩,⟨15,6,[5,6,20,24,16],[21,22,20,24],16⟩,⟨16,0,[26,29,9,24,8],[20,9,30,16],24⟩,⟨17,4,[10,9,12,8,16],[10,9,12,8],16⟩,⟨18,7,[1,2,4,8,16],[1,2,4,8],16⟩,⟨19,7,[13,26,28,24,16],[21,10,12,24],16⟩,⟨20,3,[18,5,4,8,16],[6,17,4,8],16⟩,⟨21,6,[26,21,20,24,16],[6,25,20,24],16⟩,⟨22,8,[1,2,4,8,16],[1,2,4,8],16⟩,⟨23,8,[21,2,4,24,16],[21,2,4,24],16⟩,⟨24,0,[6,28,9,16,8],[20,27,26,16],8⟩,⟨25,4,[14,9,12,8,16],[10,5,12,8],16⟩,⟨26,7,[30,25,12,24,16],[10,21,28,24],16⟩,⟨27,7,[13,22,12,8,16],[5,30,12,8],16⟩,⟨28,3,[22,5,20,8,16],[22,5,20,8],16⟩,⟨29,6,[6,21,4,8,16],[22,5,4,8],16⟩,⟨30,8,[22,25,20,24,16],[26,5,20,24],16⟩,⟨31,8,[14,13,20,24,16],[30,29,20,24],16⟩,⟨34,7,[29,1,18,16,8],[2,12,19,16],8⟩,⟨35,9,[1,2,4,8,16],[1,2,4,8],16⟩,⟨36,8,[26,25,12,24,16],[26,25,12,24],16⟩,⟨37,8,[26,13,12,24,16],[6,25,12,24],16⟩,⟨38,3,[26,17,12,8,16],[18,9,28,8],16⟩,⟨39,6,[10,17,28,8,16],[18,25,12,8],16⟩,⟨42,7,[17,5,30,16,24],[9,23,11,24],8⟩,⟨43,9,[29,14,4,24,16],[29,14,4,24],16⟩,⟨44,8,[25,30,12,8,16],[9,22,28,8],16⟩,⟨45,8,[6,21,12,24,16],[14,29,12,24],16⟩,⟨46,3,[6,21,28,8,16],[14,29,12,8],16⟩,⟨47,6,[30,29,28,8,16],[6,5,12,8],16⟩,⟨48,7,[2,30,25,16,8],[28,1,27,16],8⟩,⟨49,7,[2,22,13,16,24],[31,1,11,24],8⟩,⟨50,10,[1,2,4,8,16],[1,2,4,8],16⟩,⟨51,11,[1,2,4,8,16],[1,2,4,8],16⟩,⟨52,3,[17,2,12,8,16],[17,2,28,8],16⟩,⟨53,3,[21,2,12,24,16],[13,2,12,24],16⟩,⟨54,1,[18,25,12,8,16],[10,17,28,8],16⟩,⟨55,2,[29,6,28,24,16],[5,14,28,24],16⟩,⟨56,9,[2,17,4,8,16],[18,1,4,8],16⟩,⟨57,9,[30,29,4,24,16],[30,29,4,24],16⟩,⟨58,11,[2,29,20,24,16],[14,1,20,24],16⟩,⟨59,12,[1,2,4,8,16],[1,2,4,8],16⟩,⟨60,6,[9,2,28,24,16],[9,2,28,24],16⟩,⟨61,6,[29,6,28,8,16],[5,30,12,8],16⟩,⟨62,2,[6,13,12,8,16],[6,13,28,8],16⟩,⟨63,5,[10,9,28,24,16],[10,9,28,24],16⟩]⟩,
⟨[(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,2),(4,1,1)],[1,2,4,40],[6,8,34,64,256],[(4,[21,34,4]),(34,[65,2]),(64,[1]),(0,[])],0x63831848a0090218108082008003801800a0040018008002000,[[],[4],[16],[20],[16,4],[4],[16],[20],[],[16,4]],[(0,9),(1,138),(2,516)],[[0],[1],[2],[0,0]],[0,1,2,3,4,5,6,7,8,12],[⟨2,9,[27,28,2,16,8],[13,4,26,16],8⟩,⟨3,9,[17,4,22,16,8],[9,14,2,16],8⟩,⟨6,9,[21,12,6,16,24],[19,30,26,24],8⟩,⟨7,9,[13,20,10,16,24],[19,28,10,24],8⟩,⟨8,9,[11,4,17,16,8],[12,29,2,16],8⟩,⟨9,9,[23,4,5,16,8],[6,5,2,16],8⟩,⟨10,9,[2,12,11,16,8],[21,1,18,16],8⟩,⟨11,9,[22,28,11,16,24],[15,27,18,24],8⟩,⟨12,9,[15,20,9,16,8],[20,15,10,16],8⟩,⟨13,9,[19,12,21,16,8],[30,31,18,16],8⟩,⟨14,9,[18,20,23,16,24],[7,9,10,24],8⟩,⟨15,9,[9,20,15,16,8],[17,31,10,16],8⟩,⟨18,12,[7,9,26,24,8],[18,12,23,16],24⟩,⟨19,13,[1,2,4,8,16],[1,2,4,8],16⟩,⟨22,13,[9,6,20,8,16],[9,6,20,8],16⟩,⟨23,12,[25,29,22,16,8],[25,23,19,16],8⟩,⟨24,12,[30,2,1,16,8],[4,2,3,16],8⟩,⟨25,13,[3,21,12,24,16],[30,15,28,24],16⟩,⟨26,12,[14,9,19,24,8],[18,30,7,16],24⟩,⟨27,12,[30,5,15,24,8],[29,30,31,16],24⟩,⟨28,12,[11,10,13,8,24],[19,10,23,8],24⟩,⟨29,13,[22,5,20,24,16],[6,21,20,24],16⟩,⟨30,13,[17,7,28,8,16],[17,23,28,8],16⟩,⟨31,13,[22,7,28,24,16],[3,13,12,24],16⟩]⟩,
⟨[(0,[1,6,4]),(2,[1,2]),(0,[1]),(0,[])],[(2,2,1),(2,2,2),(4,1,1),(4,2,2)],[1,2,4,136],[2,4,40,64,256],[(16,[33,6,4]),(34,[65,2]),(64,[1]),(0,[])],0x43821800a0041018024002008003801800a0040018008002000,[[],[4],[16,4],[4],[16],[20],[16],[20],[],[16,4]],[(0,33),(1,138),(2,516)],[[0],[1],[2],[1,1]],[0,1,2,3,4,5,6,7,8,10],[⟨2,4,[25,18,20,16,8],[25,10,12,16],8⟩,⟨3,4,[15,6,20,24,8],[3,30,28,16],24⟩,⟨6,7,[1,15,20,24,8],[1,15,28,16],24⟩,⟨7,9,[5,20,6,8,24],[27,30,26,8],24⟩,⟨8,4,[4,10,9,16,8],[20,18,1,16],8⟩,⟨9,11,[5,12,3,8,24],[11,23,10,8],24⟩,⟨10,7,[25,28,23,8,24],[17,15,18,8],24⟩,⟨11,14,[1,2,4,8,16],[1,2,4,8],16⟩,⟨12,7,[28,31,1,24,8],[4,15,9,16],24⟩,⟨13,14,[21,11,20,8,24],[5,7,28,8],24⟩,⟨14,11,[6,4,13,16,8],[6,3,2,16],8⟩,⟨15,4,[12,18,31,16,24],[7,10,25,24],8⟩,⟨18,11,[19,15,30,8,24],[14,15,3,8],24⟩,⟨19,13,[21,10,14,8,24],[15,10,14,8],24⟩,⟨22,14,[3,12,9,16,8],[20,29,18,16],8⟩,⟨23,14,[19,30,7,8,24],[14,23,13,8],24⟩,⟨24,4,[15,18,9,16,8],[20,10,7,16],8⟩,⟨25,13,[28,25,19,16,24],[18,22,17,24],8⟩,⟨26,14,[14,5,17,24,8],[28,7,14,16],24⟩,⟨27,9,[14,23,29,24,8],[19,30,7,16],24⟩,⟨28,9,[13,9,19,8,24],[10,22,11,8],24⟩,⟨29,14,[30,19,31,8,24],[29,15,6,8],24⟩,⟨30,4,[9,13,23,8,24],[9,30,3,8],24⟩,⟨31,13,[9,31,29,16,8],[17,30,5,16],8⟩]⟩,
⟨[(2,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1)],[1,2,36,72],[16,32,64,256],[(2,[5,2,20]),(16,[33,42]),(32,[1]),(10,[])],0x3801808a0090018008282008003801800a0040018008002000,[[],[2],[8,2],[8],[8],[2],[8,2],[8],[2,8],[2]],[(0,261),(1,66)],[[0],[1],[0,0],[0,0,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12],[⟨1,15,[1,2,4,8,16],[1,2,4,8],16⟩,⟨3,16,[1,2,4,8,16],[1,2,4,8],16⟩,⟨4,17,[1,2,4,8,16],[1,2,4,8],16⟩,⟨5,18,[1,2,4,8,16],[1,2,4,8],16⟩,⟨6,17,[1,6,4,8,16],[1,6,4,8],16⟩,⟨7,18,[7,30,12,24,16],[11,22,28,24],16⟩,⟨9,17,[31,10,28,8,16],[15,26,12,8],16⟩,⟨11,17,[7,30,28,24,16],[27,6,28,24],16⟩,⟨12,15,[31,18,28,24,16],[23,18,28,24],16⟩,⟨13,19,[1,2,4,8,16],[1,2,4,8],16⟩,⟨14,16,[19,18,12,24,16],[19,18,12,24],16⟩,⟨15,20,[1,2,4,8,16],[1,2,4,8],16⟩]⟩,
⟨[(2,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1)],[1,2,36,72],[16,36,256],[(2,[5,2,20]),(18,[1,2]),(16,[1]),(2,[])],0x3801808a0090018008082008003801800a0040018008002000,[[],[2],[],[2],[],[2],[],[2],[2],[2]],[(0,133),(1,106)],[[0],[1],[0,0],[1,1]],[0,1,2,3,4,5,6,7,8,12],[⟨1,21,[1,2,4,8,16],[1,2,4,8],16⟩,⟨3,22,[1,2,4,8,16],[1,2,4,8],16⟩,⟨5,23,[1,2,4,8,16],[1,2,4,8],16⟩,⟨7,23,[1,30,4,24,16],[1,14,4,24],16⟩]⟩,
⟨[(2,[5,2,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,4,1),(4,4,2)],[1,2,36,72],[32,260],[(2,[5,2,4]),(8,[1,2]),(9,[1]),(0,[])],0x3801800a0090018008002008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[]],[(0,77),(1,34)],[[0],[1],[0,0],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12],[]⟩,
⟨[(0,[3,6,4]),(0,[3,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1)],[1,2,68,136],[2,16,32],[(16,[3,6,36]),(32,[3,18]),(9,[1]),(4,[])],0x430008002004003020800200500180080020040018008002000,[[],[4],[4],[],[],[4],[]],[(0,33),(1,130)],[[0],[1],[1,0,1,0],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,8,11],[⟨0,1,[1,2,16,4,8],[1,2,8,16],4⟩,⟨1,15,[17,10,16,4,8],[5,18,8,16],4⟩,⟨2,24,[1,2,4,8,16],[1,2,4,8],16⟩,⟨3,25,[1,2,4,8,16],[1,2,4,8],16⟩,⟨4,15,[30,25,16,4,8],[22,13,8,16],4⟩,⟨5,22,[6,7,16,12,8],[15,9,24,16],4⟩,⟨6,25,[18,13,4,8,16],[6,17,4,8],16⟩,⟨7,26,[1,2,4,8,16],[1,2,4,8],16⟩]⟩,
⟨[(4,[3,6,4]),(0,[3,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2)],[1,2,68,40],[10,32],[(4,[3,22,4]),(16,[11,2]),(5,[1]),(0,[])],0x30108082044003010808200500180080020040018008002000,[[],[],[],[],[],[],[]],[(0,9),(1,66)],[[0],[1],[0,1,0,1],[0,0]],[0,1,2,3,4,8,11],[⟨0,2,[1,2,16,4,8],[1,2,8,16],4⟩,⟨1,15,[25,30,8,28,24],[17,26,24,4],20⟩,⟨2,16,[30,9,16,4,8],[18,13,8,16],4⟩,⟨3,21,[18,31,16,28,24],[19,5,24,20],4⟩]⟩,
⟨[(4,[3,6,4]),(2,[3,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,4,4)],[1,2,68,40],[10,34],[(4,[3,22,4]),(18,[11,2]),(5,[1]),(0,[])],0x30108082044003010808200500180080020040018008002000,[[],[],[],[],[],[],[]],[(0,9),(1,74)],[[0],[1],[1,0,1,0],[0,0]],[0,1,2,3,4,8,11],[⟨0,5,[1,2,16,4,8],[1,2,8,16],4⟩,⟨1,22,[25,7,8,28,24],[17,31,24,4],20⟩,⟨2,16,[30,21,24,12,8],[30,13,24,16],20⟩,⟨3,16,[13,18,8,28,24],[13,22,24,4],20⟩]⟩]
def nx4 : List Raw := [
[(0,[5,10,4,8]),(0,[1,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(0,[5,2,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(8,[5,2,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(0,[5,10,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(0,[5,10,4,8]),(4,[1,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(8,[5,2,12,8]),(4,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(0,[5,10,12,8]),(4,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(0,[5,10,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,12,8]),(0,[5,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(8,[5,10,4,8]),(0,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(8,[5,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(8,[5,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(4,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(8,[9,6,4,8]),(2,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,8]),(4,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,4,8]),(0,[5,6,4]),(0,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,8]),(2,[1,2,4]),(0,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,8]),(6,[1,2,4]),(0,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,8]),(2,[1,2,4]),(2,[1,2]),(1,[1]),(0,[])],
[(0,[3,6,12,8]),(0,[3,6,4]),(3,[1,2]),(1,[1]),(0,[])],
[(8,[3,6,12,8]),(0,[3,6,4]),(3,[1,2]),(1,[1]),(0,[])],
[(8,[3,6,12,8]),(4,[3,6,4]),(3,[1,2]),(1,[1]),(0,[])]]
theorem ok4 : cs4.all (fun C => step 4 C nx4) = true := by decide +kernel
def cs5 : List Cert := [
⟨[(0,[5,10,4,8]),(0,[1,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,4,1)],[1,2,4,136,272],[2,16,32,64,128,512,1024],[(32,[5,10,68,136]),(128,[257,34,516]),(512,[257,34]),(8,[1]),(8,[])],0x403a01980a089601843130200d603a02800a004681803020200b603802990a0090018008102008003801800a0040018008002000,[[],[8,4],[32,4,64],[72],[32,8,64],[68],[32,68,12],[64],[64,4],[64,36,8],[96,40,12],[8,64],[64,40,4],[72,12]],[(0,65),(1,514),(2,4100)],[[0],[1],[2],[0,1,0,1],[0,2,0,2]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24],[⟨6,0,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨7,1,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨14,2,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨15,3,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨22,2,[49,12,10,16,40,32],[9,20,18,48,8],32⟩,⟨23,3,[33,58,20,8,48,32],[33,26,20,8,48],32⟩,⟨30,0,[41,52,50,48,8,32],[17,44,42,16,40],32⟩,⟨31,1,[1,26,36,8,16,32],[1,26,36,8,16],32⟩,⟨32,4,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨33,5,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨34,0,[49,30,2,56,40,32],[25,4,14,48,56],32⟩,⟨35,1,[57,38,34,24,8,32],[9,36,6,16,56],32⟩,⟨36,0,[9,4,38,48,24,32],[25,38,2,24,40],32⟩,⟨37,1,[49,36,62,48,24,32],[41,54,34,24,40],32⟩,⟨40,4,[1,20,26,16,8,32],[1,28,10,16,8],32⟩,⟨41,5,[9,52,14,48,24,32],[57,22,10,56,40],32⟩,⟨42,0,[1,18,46,8,24,32],[1,58,22,8,56],32⟩,⟨43,1,[49,46,58,56,8,32],[57,44,62,16,24],32⟩,⟨44,2,[17,60,54,16,24,32],[41,62,18,56,8],32⟩,⟨45,3,[9,44,22,48,56,32],[57,22,26,56,40],32⟩,⟨48,4,[57,34,52,40,48,32],[57,34,20,40,48],32⟩,⟨49,5,[1,14,36,56,16,32],[1,62,36,56,16],32⟩,⟨50,0,[1,14,2,24,8,32],[1,4,54,16,56],32⟩,⟨51,1,[33,22,10,56,40,32],[33,20,14,48,56],32⟩,⟨52,0,[41,4,46,48,24,32],[57,30,2,24,40],32⟩,⟨53,1,[41,20,22,16,56,32],[57,6,42,24,8],32⟩,⟨56,4,[1,62,58,56,8,32],[1,12,38,16,56],32⟩,⟨57,5,[17,36,26,16,40,32],[9,60,34,48,8],32⟩,⟨58,0,[17,50,30,40,56,32],[57,26,46,40,56],32⟩,⟨59,1,[33,50,38,8,56,32],[33,58,30,8,24],32⟩,⟨60,2,[1,54,52,24,48,32],[1,6,52,24,48],32⟩,⟨61,3,[49,22,36,24,48,32],[49,22,36,24,48],32⟩,⟨70,2,[1,58,60,8,16,32],[1,58,60,8,16],32⟩,⟨71,3,[57,26,12,40,16,32],[25,58,12,40,16],32⟩,⟨78,0,[49,44,18,16,40,32],[9,44,50,48,8],32⟩,⟨79,1,[9,18,44,8,48,32],[41,18,12,8,48],32⟩,⟨86,0,[33,42,28,40,16,32],[33,42,60,40,16],32⟩,⟨87,1,[49,44,34,16,8,32],[9,36,18,16,8],32⟩,⟨94,2,[41,20,18,48,8,32],[17,12,10,16,40],32⟩,⟨95,3,[17,34,12,8,16,32],[49,34,44,8,16],32⟩,⟨96,4,[9,34,46,8,24,32],[9,34,14,8,24],32⟩,⟨97,5,[1,46,2,56,8,32],[1,4,54,16,56],32⟩,⟨98,2,[57,58,14,40,56,32],[49,50,30,40,56],32⟩,⟨99,3,[49,18,46,40,56,32],[25,58,22,40,56],32⟩,⟨100,0,[17,28,46,16,56,32],[41,14,18,24,8],32⟩,⟨101,1,[25,14,44,24,16,32],[41,38,28,56,16],32⟩,⟨104,4,[17,38,60,24,16,32],[17,46,44,24,16],32⟩,⟨105,5,[17,18,44,40,16,32],[17,18,12,40,16],32⟩,⟨106,2,[33,14,50,24,8,32],[33,28,14,16,56],32⟩,⟨107,3,[1,2,38,8,56,32],[1,2,6,8,24],32⟩,⟨108,2,[41,14,12,24,48,32],[57,6,28,24,48],32⟩,⟨109,3,[33,36,30,16,24,32],[33,54,34,56,8],32⟩,⟨112,4,[1,44,6,16,56,32],[1,62,26,56,8],32⟩,⟨113,5,[9,10,38,8,24,32],[9,10,14,8,24],32⟩,⟨114,2,[49,46,10,56,8,32],[57,52,6,16,24],32⟩,⟨115,3,[25,26,38,40,24,32],[49,50,54,40,24],32⟩,⟨116,0,[41,44,62,48,56,32],[25,46,26,56,40],32⟩,⟨117,1,[49,12,30,48,24,32],[41,46,26,24,40],32⟩,⟨120,4,[25,50,14,40,56,32],[49,58,22,40,24],32⟩,⟨121,5,[33,28,50,16,8,32],[33,44,26,16,8],32⟩,⟨122,2,[17,34,46,40,56,32],[57,34,46,40,56],32⟩,⟨123,3,[1,42,46,40,24,32],[1,42,6,40,24],32⟩,⟨124,2,[41,4,54,48,56,32],[25,46,2,56,40],32⟩,⟨125,3,[1,6,44,56,16,32],[1,30,60,24,16],32⟩]⟩,
⟨[(0,[5,2,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,2,1),(8,1,1),(8,2,1),(8,4,1),(8,8,1)],[1,2,4,136,528],[2,8,32,64,128,1024],[(32,[5,66,12,136]),(128,[257,6,68]),(256,[1,2]),(17,[1]),(8,[])],0xc6921880a0890858008002008006941810a00c005840800200a043821890a0090018008002008003801800a0040018008002000,[[],[8,4],[32,8],[36],[32,4],[4,8],[32,8],[36],[],[36],[8],[36],[40,12],[36]],[(0,65),(1,514),(2,2052)],[[0],[1],[2],[1,0,1,0],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23],[⟨6,6,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨7,6,[53,34,36,40,16,32],[53,34,36,40,16],32⟩,⟨14,7,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨15,7,[53,38,36,8,16,32],[53,6,36,8,16],32⟩,⟨20,6,[10,25,36,56,48,32],[58,41,36,56,48],32⟩,⟨21,7,[2,41,4,40,16,32],[26,1,4,40,16],32⟩,⟨28,6,[38,41,4,40,16,32],[26,37,4,40,16],32⟩,⟨29,7,[30,5,4,8,16,32],[6,13,4,8,16],32⟩,⟨38,6,[34,57,20,8,16,32],[42,33,52,8,16],32⟩,⟨39,7,[42,57,20,56,48,32],[26,9,20,56,48],32⟩,⟨46,6,[62,41,20,24,48,32],[42,45,20,24,48],32⟩,⟨47,7,[54,45,20,40,16,32],[46,37,52,40,16],32⟩,⟨52,6,[1,2,20,8,16,32],[1,2,52,8,16],32⟩,⟨53,6,[61,34,20,56,48,32],[13,34,20,56,48],32⟩,⟨60,7,[41,58,20,40,16,32],[25,10,52,40,16],32⟩,⟨61,7,[21,10,20,24,48,32],[5,10,20,24,48],32⟩]⟩,
⟨[(8,[5,2,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(8,1,1),(8,2,1),(8,2,2)],[1,2,4,136,80],[8,18,64,128,1024],[(8,[5,34,76,8]),(64,[129,38,4]),(128,[1,2]),(9,[1]),(0,[])],0x268b1850a0c900582081020880068a1818a00c005820810200a023811848a0090018008002008003801800a0040018008002000,[[],[2],[16],[18],[16,2],[2],[16],[18],[],[18],[],[18],[16,2],[18]],[(0,17),(1,258),(2,1028)],[[0],[1],[2],[0,1,0,1],[0,0]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23],[]⟩,
⟨[(0,[5,10,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,2,1),(8,4,1),(8,4,2)],[1,2,4,136,272],[2,24,64,128,1024],[(32,[5,10,76,8]),(64,[129,38,4]),(128,[1,2]),(9,[1]),(0,[])],0x3801850a28910182081020881038a1800a004101820800200a1038a1850a0090018008102008003801800a0040018008002000,[[],[4],[16],[],[16],[4],[16],[],[],[4],[]],[(0,65),(1,258),(2,1028)],[[0],[1],[2],[1,0,1,0],[0,2,0,2]],[0,1,2,3,4,5,6,7,8,12,16],[⟨10,8,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨11,9,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨14,8,[17,54,4,24,16,32],[17,54,4,24,16],32⟩,⟨15,9,[25,30,52,24,16,32],[57,14,52,24,16],32⟩,⟨26,10,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨27,11,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨30,12,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨31,13,[1,2,4,8,16,32],[1,2,4,8,16],32⟩]⟩,
⟨[(0,[5,10,4,8]),(4,[1,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,2,2)],[1,2,4,136,272],[2,16,72,128,1024],[(32,[5,10,68,8]),(68,[129,34,4]),(128,[1,2]),(8,[1]),(0,[])],0x3801840a089101803010200d103802800a004101803000200b103802850a0090018008102008003801800a0040018008002000,[[],[4],[16,4],[],[16],[4],[16,4],[],[4],[20],[16,4],[],[16,4],[4]],[(0,65),(1,274),(2,1028)],[[0],[1],[2],[0,1,0,1,1,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24],[]⟩,
⟨[(8,[5,2,12,8]),(4,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(8,1,1),(8,8,8)],[1,2,4,136,80],[8,18,66,128,1024],[(8,[5,34,76,8]),(68,[129,38,4]),(128,[1,2]),(9,[1]),(0,[])],0x268b1850a0c900582081020880068a1818a00c005820810200a023811848a0090018008002008003801800a0040018008002000,[[],[2],[16],[18],[16,2],[2],[16],[18],[],[18],[],[18],[16,2],[18]],[(0,17),(1,274),(2,1028)],[[0],[1],[2],[1,0,1,0],[0,0]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23],[]⟩,
⟨[(0,[5,10,12,8]),(4,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,2,2)],[1,2,4,136,272],[2,24,72,128,1024],[(32,[5,10,76,8]),(68,[129,38,4]),(128,[1,2]),(9,[1]),(0,[])],0x3801850a28910182081020881038a1800a004101820800200a1038a1850a0090018008102008003801800a0040018008002000,[[],[4],[16],[],[16],[4],[16],[],[],[4],[]],[(0,65),(1,274),(2,1028)],[[0],[1],[2],[0,1,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,16],[⟨10,9,[50,57,4,8,32,16],[10,49,4,8,32],16⟩,⟨11,14,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨14,9,[46,9,52,40,32,16],[42,13,52,24,32],16⟩,⟨15,14,[46,25,52,40,32,16],[10,13,52,24,32],16⟩,⟨26,12,[49,38,12,24,32,16],[49,30,28,40,32],16⟩,⟨27,13,[21,50,12,40,32,16],[29,50,44,24,32],16⟩,⟨30,15,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨31,16,[1,2,4,8,16,32],[1,2,4,8,16],32⟩]⟩,
⟨[(0,[5,10,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,4,1)],[1,2,4,136,272],[2,16,32,64,136,1024],[(32,[5,10,68,136]),(128,[261,34,68]),(256,[1,34]),(8,[1]),(8,[])],0x3801890a089086100810200d005101800a004006140820200b005101880a0090018008102008003801800a0040018008002000,[[],[8,4],[8,4],[32],[32,8],[4],[4],[32,8],[4],[32,8],[32,8],[8],[40],[8,4]],[(0,65),(1,514),(2,2052)],[[0],[1],[2],[0,1,0,1],[0,2,0,2]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24],[⟨6,17,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨7,18,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨14,18,[26,25,36,40,48,32],[26,25,36,40,48],32⟩,⟨15,19,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨18,8,[1,2,4,8,16,48],[1,2,4,8,16],48⟩,⟨19,9,[21,2,20,56,16,48],[5,2,20,40,16],48⟩,⟨22,17,[58,1,52,40,48,32],[2,57,52,40,48],32⟩,⟨23,18,[25,42,4,40,48,32],[25,42,4,40,48],32⟩,⟨26,9,[38,9,4,24,48,16],[26,53,4,40,32],48⟩,⟨27,14,[38,29,4,40,48,16],[46,53,4,56,32],48⟩,⟨30,18,[58,1,20,40,48,32],[2,57,20,40,48],32⟩,⟨31,19,[26,9,36,8,16,32],[42,25,36,8,16],32⟩,⟨38,17,[17,58,12,40,16,32],[49,26,12,40,16],32⟩,⟨39,18,[17,50,60,8,48,32],[17,50,28,8,48],32⟩,⟨46,18,[34,9,44,8,48,32],[42,33,12,8,48],32⟩,⟨47,19,[41,34,28,40,16,32],[41,34,60,40,16],32⟩,⟨50,8,[58,57,12,40,16,48],[42,41,12,56,16],48⟩,⟨51,9,[45,58,60,56,48,16],[37,58,60,24,32],48⟩,⟨54,17,[18,1,28,8,16,32],[2,49,28,8,16],32⟩,⟨55,18,[17,42,12,8,16,32],[49,10,44,8,16],32⟩,⟨58,9,[30,57,28,56,16,48],[58,5,12,40,16],48⟩,⟨59,14,[46,29,28,8,16,48],[6,37,44,8,16],48⟩,⟨62,18,[34,49,60,8,48,32],[50,33,28,8,48],32⟩,⟨63,19,[58,33,44,40,48,32],[34,57,44,40,48],32⟩]⟩,
⟨[(0,[5,10,12,8]),(0,[5,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,4,1),(8,8,1)],[1,2,4,136,272],[2,24,64,136,1024],[(32,[5,10,76,8]),(64,[133,38,4]),(128,[1,2]),(9,[1]),(0,[])],0x3801850a00d0060808102088005081800a004006080800200b005081850a0090018008102008003801800a0040018008002000,[[],[4],[20],[16],[16],[4],[20],[16],[],[4,16],[16],[],[16],[4,16]],[(0,65),(1,258),(2,1028)],[[0],[1],[2],[1,0,1,0],[0,2,0,2]],[0,1,2,3,4,5,6,7,8,12,15,16,19,28],[]⟩,
⟨[(8,[5,10,4,8]),(0,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,2),(4,4,4),(8,1,1)],[1,2,4,136,80],[10,16,64,128,1026],[(8,[5,42,68,8]),(64,[129,34,4]),(130,[1,2]),(8,[1]),(0,[])],0x23811848a0c9121803018200d123812808a044121803008200b103802850a0090018008102008003801800a0040018008002000,[[],[4],[16,4],[],[16],[4],[16,4],[],[4],[20],[16,4],[],[16,4],[4]],[(0,17),(1,258),(2,1044)],[[0],[1],[2],[0,0,0,1,0,1],[0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24],[]⟩,
⟨[(0,[5,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,4,1)],[1,2,4,136,272],[2,16,32,64,136,1032],[(32,[5,10,68,136]),(128,[261,34,68]),(258,[1,2]),(8,[1]),(8,[])],0x3801890a089086100810200d005101800a004006140820200b005101880a0090018008102008003801800a0040018008002000,[[],[8,4],[8,4],[32],[32],[8,4],[8,4],[32],[4],[32],[32],[8],[32],[12]],[(0,65),(1,514),(2,2324)],[[0],[1],[2],[0,1,0,1],[2,2]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24],[⟨18,10,[50,21,28,24,16,48],[62,33,60,24,16],48⟩,⟨19,15,[58,5,44,56,16,48],[62,57,44,40,16],48⟩,⟨20,10,[54,10,11,48,40,8],[38,34,35,32,56],48⟩,⟨21,10,[34,14,35,48,8,40],[21,49,35,16,56],48⟩,⟨22,10,[34,33,55,40,24,56],[50,49,31,56,24],48⟩,⟨23,10,[6,42,7,48,24,56],[21,26,19,24,56],48⟩,⟨26,10,[6,5,44,8,16,48],[30,29,12,8,16],48⟩,⟨27,15,[22,41,4,24,48,16],[42,5,4,40,32],48⟩,⟨28,15,[33,22,11,56,8,40],[49,37,47,16,40],48⟩,⟨29,15,[53,17,27,48,8,40],[10,22,11,16,56],48⟩,⟨30,15,[57,50,23,40,56,24],[17,42,31,56,40],48⟩,⟨31,15,[61,17,47,16,24,56],[58,5,35,40,8],48⟩,⟨50,10,[1,2,4,8,16,48],[1,2,4,8,16],48⟩,⟨51,10,[5,54,52,40,16,48],[5,38,36,56,16],48⟩,⟨52,10,[45,18,59,56,8,40],[6,26,63,16,40],48⟩,⟨53,15,[2,6,3,48,8,40],[21,1,3,16,56],48⟩,⟨54,10,[49,53,39,16,24,56],[9,54,3,40,8],48⟩,⟨55,15,[18,62,7,16,56,24],[6,57,27,24,8],48⟩,⟨58,15,[1,2,4,8,16,48],[1,2,4,8,16],48⟩,⟨59,15,[13,46,4,40,16,48],[45,30,4,56,16],48⟩,⟨60,10,[17,61,35,16,8,40],[57,13,35,16,8],48⟩,⟨61,15,[54,58,43,16,40,8],[46,42,27,32,8],48⟩,⟨62,10,[53,22,31,40,56,24],[30,37,47,56,40],48⟩,⟨63,15,[14,34,55,48,56,24],[53,50,35,40,56],48⟩]⟩,
⟨[(8,[5,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1)],[1,2,4,136,80],[10,16,64,130,1026],[(8,[5,42,68,8]),(64,[133,34,4]),(130,[1,2]),(8,[1]),(0,[])],0x23811850a0c9006080818200d025081808a044006080808200b005091848a0090018008102008003801800a0040018008002000,[[],[4],[4],[18],[18],[4],[4],[18],[4],[18],[18],[],[18],[4]],[(0,17),(1,258),(2,1044)],[[0],[1],[2],[0,0,0,1,0,1],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24],[⟨3,11,[57,62,20,56,48,16],[57,62,36,24,32],48⟩,⟨7,16,[29,54,28,8,16,48],[37,30,44,8,16],48⟩,⟨10,12,[18,25,52,8,48,16],[26,33,20,8,32],48⟩,⟨14,12,[46,25,52,56,48,16],[10,45,20,24,32],48⟩,⟨19,12,[42,21,12,24,48,16],[46,41,28,40,32],48⟩,⟨23,12,[62,45,28,8,48,16],[54,21,28,8,32],48⟩,⟨26,11,[1,58,44,40,48,16],[1,26,60,56,32],48⟩,⟨30,16,[45,58,52,56,16,48],[45,58,36,40,16],48⟩]⟩,
⟨[(8,[5,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,4,4),(8,1,1)],[1,2,4,136,80],[10,16,66,130,1026],[(8,[5,42,68,8]),(68,[133,34,4]),(130,[1,2]),(8,[1]),(0,[])],0x23811850a0c9006080818200d025081808a044006080808200b005091848a0090018008102008003801800a0040018008002000,[[],[4],[4],[18],[18],[4],[4],[18],[4],[18],[18],[],[18],[4]],[(0,17),(1,274),(2,1044)],[[0],[1],[2],[0,1,0,1],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24],[⟨3,13,[1,46,4,24,48,16],[1,14,4,40,32],48⟩,⟨7,13,[29,34,12,56,16,48],[53,50,28,40,16],48⟩,⟨10,13,[26,45,20,24,48,16],[46,57,36,40,32],48⟩,⟨14,13,[38,25,36,24,48,16],[58,37,52,40,32],48⟩,⟨19,13,[42,61,44,56,48,16],[6,25,28,24,32],48⟩,⟨23,13,[14,21,44,40,48,16],[14,21,60,56,32],48⟩,⟨26,13,[25,10,12,8,48,16],[25,58,60,8,32],48⟩,⟨30,13,[61,62,36,40,16,48],[61,62,52,56,16],48⟩]⟩,
⟨[(4,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2)],[1,2,4,72,208],[14,66,128,1030],[(4,[13,42,4,8]),(34,[65,2,4]),(66,[1,2]),(0,[1]),(0,[])],0x83813020a04a001800800200d0a3803008a0440a1802408200b023811828a00a0a18024082008003801800a0040018008002000,[[],[],[8],[],[8],[],[8],[],[],[8],[8],[],[8],[]],[(0,9),(1,138),(2,532)],[[0],[1],[2],[0,0],[2,2]],[0,1,2,3,4,5,6,7,8,10,12,16,22,24],[]⟩,
⟨[(8,[9,6,4,8]),(2,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1)],[1,2,4,264,80],[6,72,130,1024],[(8,[41,6,4,8]),(34,[69,2,4]),(64,[1,2]),(0,[1]),(0,[])],0x238118018104081812408200d0250418018104021810808200b005051800a0040a18024002008003801800a0040018008002000,[[],[],[10],[],[],[10],[],[10],[],[10],[10],[],[10],[]],[(0,17),(1,138),(2,516)],[[0],[1],[2],[1,1],[0,0]],[0,1,2,3,4,5,6,7,8,10,15,16,21,24],[]⟩,
⟨[(2,[5,2,12,8]),(0,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(8,1,1),(8,2,1),(8,4,1),(8,8,1)],[1,2,68,136,528],[32,64,128,1024],[(2,[5,2,12,40]),(32,[65,70,20]),(64,[1,2]),(21,[1]),(2,[])],0x26801800a0090258408202008006851800a00c005810800200a003801800a0090018008202008003801800a0040018008002000,[[],[2],[8,2],[8],[8],[2],[8,2],[8],[8],[],[2],[8],[2,8],[8]],[(0,517),(1,130)],[[0],[1],[0,0],[0,0,1,0,1,0],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23],[⟨5,20,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨7,20,[49,14,4,56,48,32],[49,14,4,56,48],32⟩,⟨13,21,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨15,22,[1,2,4,8,16,32],[1,2,4,8,16],32⟩]⟩,
⟨[(2,[5,2,12,8]),(4,[1,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(8,1,1),(8,2,1),(8,2,2)],[1,2,68,136,528],[80,128,1024],[(2,[5,2,12,8]),(20,[33,38,4]),(32,[1,2]),(9,[1]),(0,[])],0x6801800a0090058208102008006821800a00c005800800200a003801800a0090018008102008003801800a0040018008002000,[[],[],[4],[4],[4],[],[4],[4],[4],[],[],[4],[4],[4]],[(0,261),(1,82)],[[0],[1],[0,0],[0,0,0,1,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23],[]⟩,
⟨[(2,[5,2,4,8]),(0,[5,6,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,4,2),(8,8,1)],[1,2,68,136,4112],[16,64,1024],[(2,[5,2,36,8]),(32,[5,22,4]),(32,[1,2]),(5,[1]),(0,[])],0x3801809800d00181080820480038018018004001800809200b003801808a00a0018008012008003801800a0040018008002000,[[],[2],[2],[],[],[2],[2],[],[2],[2],[2],[],[2],[2]],[(0,261),(1,130)],[[0],[1],[0,0],[0,1,0,0,0,1],[0,0,1,0,0,1]],[0,1,2,3,4,5,6,7,8,9,12,16,21,28],[]⟩,
⟨[(2,[5,2,12,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,4,1)],[1,2,68,136,528],[32,64,144,1024],[(2,[5,2,12,40]),(32,[69,66,4]),(64,[9,2]),(16,[1]),(0,[])],0xa3841808a0090a18508202008083841808a104081840800200a023811800a0090018008202008003801800a0040018008002000,[[],[2],[8],[2],[2],[2],[10],[2],[8,2],[2],[2]],[(0,517),(1,130)],[[0],[1],[0,0],[0,0,0,1,0,1],[0,0,1,0,0,1]],[0,1,2,3,4,5,6,7,8,12,16],[⟨1,23,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨3,24,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨5,25,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨7,26,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨9,23,[39,50,60,24,16,32],[15,50,44,24,16],32⟩,⟨11,24,[47,42,44,8,48,32],[31,42,44,8,48],32⟩,⟨13,27,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨15,28,[1,2,4,8,16,32],[1,2,4,8,16],32⟩]⟩,
⟨[(2,[5,2,12,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,4,2)],[1,2,68,136,528],[64,144,1040],[(2,[5,2,12,8]),(16,[37,34,4]),(34,[1,2]),(8,[1]),(0,[])],0x43821800a0090418208102008043821800a084041820800200a003801800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[4],[],[4],[],[]],[(0,277),(1,66)],[[0],[1],[0,0],[0,0,1,0,1,0],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,16],[]⟩,
⟨[(2,[5,2,12,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,1),(4,4,4),(8,1,1)],[1,2,68,136,528],[80,144,1040],[(2,[5,2,12,8]),(20,[37,34,4]),(34,[1,2]),(8,[1]),(0,[])],0x43821800a0090418208102008043821800a084041820800200a003801800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[4],[],[4],[],[]],[(0,277),(1,82)],[[0],[1],[0,0],[0,0,0,1,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,16],[]⟩,
⟨[(2,[5,2,12,8]),(2,[1,2,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(8,1,1),(8,2,1),(8,4,1),(8,8,1)],[1,2,68,136,528],[32,68,1024],[(2,[5,2,12,40]),(34,[17,2,4]),(32,[1,2]),(1,[1]),(2,[])],0x3813400a009021812c082008003803408a00c021802c08200a003801800a0090018008082008003801800a0040018008002000,[[],[2],[2],[2],[2],[2],[2],[2],[],[2],[2],[2],[2],[2]],[(0,261),(1,218)],[[0],[1],[0,0],[1,1],[1,1,1,1]],[0,1,2,3,4,5,6,7,8,12,16,18,20,22],[⟨1,29,[1,2,4,8,16,32],[1,2,4,8,16],32⟩,⟨3,29,[61,10,36,56,48,32],[29,10,36,56,48],32⟩,⟨5,29,[55,30,20,56,48,32],[19,14,20,56,48],32⟩,⟨7,29,[19,6,52,40,16,32],[31,54,20,40,16],32⟩]⟩,
⟨[(2,[5,2,12,8]),(6,[1,2,4]),(0,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(8,1,1),(8,2,1),(8,2,2)],[1,2,68,136,528],[32,84,1024],[(2,[5,2,12,40]),(38,[1,2,4]),(32,[1,2]),(5,[1]),(2,[])],0x3813400a009001812c002008023803400a00c021802c00200a003801800a0090018008002008003801800a0040018008002000,[[],[2],[],[2],[],[2],[],[2],[],[],[2],[],[2],[]],[(0,261),(1,138)],[[0],[1],[0,0],[0,0,0,1,1,0],[1,1,1,1]],[0,1,2,3,4,5,6,7,8,12,16,18,20,22],[]⟩,
⟨[(2,[5,2,12,8]),(2,[1,2,4]),(2,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1)],[1,2,68,136,528],[68,1040],[(2,[5,2,12,8]),(18,[1,2,4]),(18,[1,2]),(1,[1]),(0,[])],0x3803400a009001802c002008003803400a00c001802c00200a003801800a0090018008002008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,149),(1,90)],[[0],[1],[0,0],[1,1],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,16,18,20,22],[]⟩,
⟨[(0,[3,6,12,8]),(0,[3,6,4]),(3,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1)],[1,2,132,264,528],[2,32,64],[(32,[3,6,12,72]),(64,[3,6,36]),(3,[1,2]),(9,[1]),(4,[])],0x3000800208a0038008002005044820810200a00480081020080038008002004003000800200500180080020040018008002000,[[],[4],[4],[],[],[],[],[],[4],[],[]],[(0,65),(1,258)],[[0],[1],[1,0,1,0],[0,1,0,1,0,1,0,1],[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]],[0,1,2,3,4,8,11,15,16,19,20],[]⟩,
⟨[(8,[3,6,12,8]),(0,[3,6,4]),(3,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1)],[1,2,132,264,80],[18,64],[(8,[3,6,44,8]),(32,[3,22,4]),(11,[1,2]),(5,[1]),(0,[])],0x23010808200a0238108082045004810808200a00481080820080038008002004003000800200500180080020040018008002000,[[],[],[],[],[],[],[],[],[],[],[]],[(0,17),(1,130)],[[0],[1],[0,0,1,0,1,0],[0,1,0,1,0,1,0,1],[0,0]],[0,1,2,3,4,8,11,15,16,19,20],[]⟩,
⟨[(8,[3,6,12,8]),(4,[3,6,4]),(3,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,4),(8,2,1)],[1,2,132,264,80],[18,66],[(8,[3,6,44,8]),(36,[3,22,4]),(11,[1,2]),(5,[1]),(0,[])],0x23010808200a0238108082045004810808200a00481080820080038008002004003000800200500180080020040018008002000,[[],[],[],[],[],[],[],[],[],[],[]],[(0,17),(1,146)],[[0],[1],[1,0,1,0],[0,1,0,1,0,1,0,1],[0,0]],[0,1,2,3,4,8,11,15,16,19,20],[]⟩]
def nx5 : List Raw := [
[(0,[5,10,20,24,16]),(0,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],
[(16,[5,10,20,24,16]),(0,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],
[(0,[5,10,20,24,16]),(8,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],
[(16,[5,10,20,24,16]),(8,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],
[(0,[5,10,4,8,16]),(0,[1,2,12,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(16,[5,10,4,8,16]),(0,[1,2,12,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(0,[5,18,12,24,16]),(0,[1,6,12,8]),(0,[1,2,4]),(3,[1,2]),(1,[1]),(0,[])],
[(0,[5,18,12,24,16]),(8,[1,6,12,8]),(0,[1,2,4]),(3,[1,2]),(1,[1]),(0,[])],
[(0,[5,10,28,8,16]),(0,[9,14,4,8]),(0,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(16,[5,10,28,8,16]),(0,[9,14,4,8]),(0,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,28,8,16]),(0,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(16,[5,10,28,8,16]),(0,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,28,8,16]),(8,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(16,[5,10,28,8,16]),(8,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(16,[5,10,28,8,16]),(4,[9,14,4,8]),(0,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,28,8,16]),(12,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(16,[5,10,28,8,16]),(12,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,20,24,16]),(0,[5,10,12,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],
[(16,[5,10,20,24,16]),(0,[5,10,12,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],
[(16,[5,10,20,24,16]),(8,[5,10,12,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,24,16]),(0,[9,14,12,8]),(0,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,24,16]),(0,[9,14,12,8]),(4,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,24,16]),(8,[9,14,12,8]),(4,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],
[(2,[5,2,12,24,16]),(0,[5,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,16]),(8,[5,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,16]),(0,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,16]),(8,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,16]),(8,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,16]),(2,[9,2,4,8]),(0,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])]]
theorem ok5 : cs5.all (fun C => step 5 C nx5) = true := by decide +kernel
def cs6 : List Cert := [
⟨[(0,[5,10,20,24,16]),(0,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,8,1),(16,2,1),(16,4,1)],[1,2,4,264,528,1056],[2,48,128,256,1024,4096],[(64,[5,10,20,152,16]),(128,[257,10,516,8]),(512,[257,38,4]),(2,[1,2]),(9,[1]),(0,[])],0x207881840a009141823080240d307982880a0843418a3010208b3078828c0a2092418008002008007981880a084241800810200e2039018c0a209301883090200d303902800a004101803000200b303802840a0090018008102008003801800a0040018008002000,[[],[4],[16,32],[],[16,32],[],[16,4],[32],[32],[32,20],[48,4],[32],[32,20],[4],[],[32]],[(0,129),(1,514),(2,4100)],[[0],[1],[2],[1,0,1,0],[2,0,2,0],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,32,39],[]⟩,
⟨[(16,[5,10,20,24,16]),(0,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(16,1,1)],[1,2,4,264,528,160],[18,34,128,256,1024,4096],[(16,[5,10,84,152,16]),(128,[257,42,516,8]),(512,[257,38,4]),(10,[1,2]),(9,[1]),(0,[])],0x207891848a049141823088244d307992888a0843418a3010208b3078928c8a2492418108082048007991888a084241810810200e2039018c0a209301883098200d303902800a004101803000200b303802840a0090018008182008003801800a0040018008002000,[[],[6],[16,32],[],[16,32],[],[16,6],[32],[32],[32,22],[48,6],[32],[32,22],[6],[],[32]],[(0,33),(1,514),(2,4100)],[[0],[1],[2],[0,1,0,1],[0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,32,39],[]⟩,
⟨[(0,[5,10,20,24,16]),(8,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(16,2,1)],[1,2,4,264,528,1056],[2,48,144,256,1024,4096],[(64,[5,10,20,152,16]),(136,[257,10,516,8]),(512,[257,38,4]),(2,[1,2]),(9,[1]),(0,[])],0x207881840a009141823080240d307982880a0843418a3010208b3078828c0a2092418008002008007981880a084241800810200e2039018c0a209301883090200d303902800a004101803000200b303802840a0090018008102008003801800a0040018008002000,[[],[4],[16,32],[],[16,32],[],[16,4],[32],[32],[32,20],[48,4],[32],[32,20],[4],[],[32]],[(0,129),(1,546),(2,4100)],[[0],[1],[2],[0,1,0,1],[2,0,2,0],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,32,39],[]⟩,
⟨[(16,[5,10,20,24,16]),(8,[1,10,4,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,1,1),(8,4,1),(8,8,8),(16,1,1)],[1,2,4,264,528,160],[18,34,130,256,1024,4096],[(16,[5,10,84,152,16]),(136,[257,42,516,8]),(512,[257,38,4]),(10,[1,2]),(9,[1]),(0,[])],0x207891848a049141823088244d307992888a0843418a3010208b3078928c8a2492418108082048007991888a084241810810200e2039018c0a209301883098200d303902800a004101803000200b303802840a0090018008182008003801800a0040018008002000,[[],[6],[16,32],[],[16,32],[],[16,6],[32],[32],[32,22],[48,6],[32],[32,22],[6],[],[32]],[(0,33),(1,546),(2,4100)],[[0],[1],[2],[1,0,1,0],[0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,32,39],[]⟩,
⟨[(0,[5,10,4,8,16]),(0,[1,2,12,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,4,1),(8,4,2),(8,4,4),(8,8,4),(16,2,1),(16,2,2)],[1,2,4,264,528,65568],[2,16,32,64,128,256,4096],[(64,[5,10,132,264,528]),(512,[1025,66,12,8]),(1024,[133,66,4]),(16,[65,2]),(16,[1]),(0,[])],0x103881940a2895018c3030208d403802810a804481803011c00b503a82950a209181a80821c208103aa1850aa04081a00831c00f003aa1950a289481843001c00d503a02800a004401803020200b403802900a0090018008102008003801800a0040018008002000,[[],[8,20,4],[64,4],[16],[64,8],[16],[64,28],[16],[4,16],[24,68],[72,12],[8,16],[72,20],[12,16],[16,8,4],[16]],[(0,129),(1,2050),(2,8196)],[[0],[1],[2],[0,1,0,1],[0,2,0,2],[0,1,0,2,0,1,0,2]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,25,32],[⟨14,0,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨15,0,[41,36,2,112,72,96,64],[113,4,98,80,40,96],64⟩,⟨30,1,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨31,1,[33,66,68,8,16,32,64],[33,66,68,8,16,32],64⟩,⟨40,2,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨41,2,[25,34,68,40,48,32,64],[89,34,68,40,48,32],64⟩,⟨42,3,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨43,3,[41,98,68,8,48,32,64],[105,98,68,8,48,32],64⟩,⟨44,3,[121,84,10,112,40,32,64],[121,52,106,48,104,32],64⟩,⟨45,3,[89,116,10,48,40,32,64],[25,52,10,48,40,32],64⟩,⟨56,3,[1,94,52,120,80,96,64],[1,126,52,120,80,96],64⟩,⟨57,3,[89,94,52,56,48,96,64],[105,30,20,24,112,96],64⟩,⟨58,2,[57,126,20,120,112,96,64],[73,94,52,24,48,96],64⟩,⟨59,2,[89,30,52,56,48,96,64],[41,30,20,24,112,96],64⟩,⟨60,3,[73,20,94,48,88,96,64],[121,30,42,56,104,96],64⟩,⟨61,3,[49,116,30,80,88,96,64],[105,94,42,24,72,96],64⟩,⟨78,1,[73,94,74,88,8,96,64],[17,20,62,16,88,96],64⟩,⟨79,1,[89,38,34,120,104,32,64],[105,36,6,112,24,32],64⟩,⟨94,1,[17,116,30,80,24,96,64],[9,94,42,88,72,96],64⟩,⟨95,1,[105,84,126,48,24,96,64],[25,62,106,120,104,96],64⟩,⟨104,3,[121,102,98,120,40,96,64],[73,36,70,112,24,96],64⟩,⟨105,3,[49,102,66,88,104,96,64],[89,68,38,48,56,96],64⟩,⟨106,3,[1,66,102,8,56,96,64],[1,66,102,8,56,96],64⟩,⟨107,3,[97,74,126,72,120,32,64],[97,74,62,72,120,32],64⟩,⟨108,2,[1,66,102,8,56,32,64],[1,66,38,8,56,32],64⟩,⟨109,2,[113,126,42,24,104,32,64],[25,84,30,112,56,32],64⟩,⟨120,4,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨121,4,[89,52,42,48,104,32,64],[25,84,10,112,40,32],64⟩,⟨122,4,[81,20,30,16,24,32,64],[73,126,10,88,8,32],64⟩,⟨123,4,[25,30,116,56,48,96,64],[105,30,84,24,112,96],64⟩,⟨124,4,[65,10,62,8,120,96,64],[65,10,126,8,56,96],64⟩,⟨125,4,[41,74,62,8,24,96,64],[105,74,30,8,24,96],64⟩]⟩,
⟨[(16,[5,10,4,8,16]),(0,[1,2,12,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,1,1),(8,4,1),(8,4,2),(8,4,4),(8,8,4),(16,1,1)],[1,2,4,264,528,160],[16,32,128,256,1026,4096],[(16,[5,10,68,136,16]),(128,[257,34,524,8]),(512,[261,34,4]),(8,[1,2]),(8,[1]),(0,[])],0x2039018c0a449301923098244d303902888a604341903089c40b3039828c8a409241980891c408203991888a604241980899c00f003891848a049141823001c00d103882800a004101803010200b103802840a0090018008082008003801800a0040018008002000,[[],[2,4],[16,2],[],[16,4],[],[16,6],[],[2],[18,4],[18,6],[4],[2,20],[6],[2,4],[]],[(0,33),(1,514),(2,4100)],[[0],[1],[2],[0,0,0,1,0,1],[0,0,0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,25,32],[]⟩,
⟨[(0,[5,18,12,24,16]),(0,[1,6,12,8]),(0,[1,2,4]),(3,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,8,1),(8,8,2),(8,8,4)],[1,2,4,264,1040,544],[2,40,128,256,4096],[(64,[5,18,12,152,16]),(128,[257,6,76,8]),(256,[1,2,4]),(19,[1,2]),(9,[1]),(0,[])],0x146881840a009045820800200f1068a1800a28c105820800208a003801840a209101820800200f1038a1800a004101820800200e046821840a2091458008002008006801800a00c005800800200a1038a1840a0090018008002008003801800a0040018008002000,[[],[4],[16],[],[16],[4],[16],[],[],[],[],[],[4],[],[],[]],[(0,129),(1,514),(2,2052)],[[0],[1],[2],[1,0,1,0],[0,1,0,1,0,1,0,1],[0,2,0,2]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23,32,40],[]⟩,
⟨[(0,[5,18,12,24,16]),(8,[1,6,12,8]),(0,[1,2,4]),(3,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,8,1),(8,8,2)],[1,2,4,264,1040,544],[2,40,136,256,4096],[(64,[5,18,12,152,16]),(136,[257,6,76,8]),(256,[1,2,4]),(19,[1,2]),(9,[1]),(0,[])],0x146881840a009045820800200f1068a1800a28c105820800208a003801840a209101820800200f1038a1800a004101820800200e046821840a2091458008002008006801800a00c005800800200a1038a1840a0090018008002008003801800a0040018008002000,[[],[4],[16],[],[16],[4],[16],[],[],[],[],[],[4],[],[],[]],[(0,129),(1,546),(2,2052)],[[0],[1],[2],[1,0,1,0,1,1],[0,1,0,1,0,1,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23,32,40],[]⟩,
⟨[(0,[5,10,28,8,16]),(0,[9,14,4,8]),(0,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,8,4),(16,2,1)],[1,2,4,264,528,1568],[2,32,128,280,4096],[(64,[5,10,28,136,144]),(128,[265,14,68,72]),(256,[1,34,36]),(3,[1,2]),(8,[1]),(4,[])],0x1450a1850a2891418008002008143801800a284141800800200f103821840a089106080810200d105081810a2041460a0810200e003801850a289046080810200d0050a1800a0040060a0810200b0050a1850a0090018008002008003801800a0040018008002000,[[],[4],[4],[],[4],[],[],[4],[],[4],[4],[4],[],[4],[4],[]],[(0,129),(1,514),(2,2052)],[[0],[1],[2],[1,0,1,0],[0,2,0,2],[1,2,1,2]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(16,[5,10,28,8,16]),(0,[9,14,4,8]),(0,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2)],[1,2,4,264,528,160],[26,128,258,522,4096],[(16,[5,10,92,8,16]),(64,[137,270,292,296]),(256,[145,146,148]),(67,[1,2]),(36,[1]),(18,[])],0x850d1820a3491a188084020481a3811840a1041a1810808200f1a3811868a2091a60d0808220d1a5041808a1041a60d0808200e123891860a149006050848200d0050c1800a0040060c0848200b0050c1828a0090018008482008003801800a0040018008002000,[[],[],[18],[18],[18],[18],[],[],[18],[18],[],[18],[18],[],[18],[]],[(0,1185),(1,258),(2,2052)],[[0],[1],[2],[0,0,1,0,1,0],[0,0,0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(0,[5,10,28,8,16]),(0,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,4,4),(8,8,4)],[1,2,4,264,528,1568],[2,32,128,280,4120],[(64,[5,10,28,136,144]),(128,[265,14,68,72]),(260,[1,2,4]),(3,[1,2]),(8,[1]),(4,[])],0x1450a1850a2891418208002008143801800a284141820810200f103821840a089146080810200d105081810a2041060a0810200e003801850a289046080810200d0050a1800a0040060a0810200b0050a1850a0090018008102008003801800a0040018008002000,[[],[4],[4],[],[],[4],[4],[],[],[],[],[4],[],[],[4],[]],[(0,129),(1,514),(2,2340)],[[0],[1],[2],[1,0,1,0],[0,1,2,1,0,2],[2,2]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(16,[5,10,28,8,16]),(0,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,8,4)],[1,2,4,264,528,160],[26,128,258,4098],[(16,[5,10,92,8,16]),(64,[137,46,4,8]),(132,[1,2,4]),(11,[1,2]),(0,[1]),(0,[])],0x85041820a1090818108082048083811808a104081810808200f083811820a049086040808204d085041808a104086040808200e003801828a149006050800200d005051800a004006050800200b005051828a0090018008002008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,33),(1,258),(2,1060)],[[0],[1],[2],[0,0,1,0,1,0],[0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(0,[5,10,28,8,16]),(8,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,8,4)],[1,2,4,264,528,1568],[2,152,280,4120],[(64,[5,10,28,8,16]),(72,[137,14,4,8]),(132,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],0x85041820a1090818008002008083801800a104081800800200f083801820a009086040800200d085041800a104086040800200e003801820a109006040800200d005041800a004006040800200b005041820a0090018008002008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,129),(1,290),(2,1060)],[[0],[1],[2],[0,1,2,0,1,2],[0,1,1,2,0,2],[1,1]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(16,[5,10,28,8,16]),(8,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,4),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,4,4)],[1,2,4,264,528,160],[26,130,258,4098],[(16,[5,10,92,8,16]),(72,[137,46,4,8]),(132,[1,2,4]),(11,[1,2]),(0,[1]),(0,[])],0x85041820a1090818108082048083811808a104081810808200f083811820a049086040808204d085041808a104086040808200e003801828a149006050800200d005051800a004006050800200b005051828a0090018008002008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,33),(1,290),(2,1060)],[[0],[1],[2],[1,0,1,0],[0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(16,[5,10,28,8,16]),(4,[9,14,4,8]),(0,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,2,2),(8,4,1),(8,8,1)],[1,2,4,264,528,160],[26,136,258,4096,16384],[(16,[5,10,92,8,16]),(68,[137,46,4,8]),(128,[1,258,260]),(11,[1,2]),(64,[1]),(32,[])],0x85041820a1090818108082048083811888a104081810808200f083811820a449086140808244d085041808a104086140808200e0038018a8a549006050880200d005051800a004006050880200b0050518a8a0090018008002008003801800a0040018008002000,[[],[],[],[],[32],[32],[32],[32],[],[32],[32],[32],[],[32],[32],[]],[(0,2081),(1,2322),(2,1028)],[[0],[1],[2],[0,1,0,1],[1,1],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(0,[5,10,28,8,16]),(12,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,2),(8,4,1),(8,4,4)],[1,2,4,264,528,1568],[2,32,144,280,4120],[(64,[5,10,28,136,144]),(140,[265,14,68,72]),(260,[1,2,4]),(3,[1,2]),(8,[1]),(4,[])],0x1450a1850a2891418208002008143801800a284141820810200f103821840a089146080810200d105081810a2041060a0810200e003801850a289046080810200d0050a1800a0040060a0810200b0050a1850a0090018008102008003801800a0040018008002000,[[],[4],[4],[],[],[4],[4],[],[],[],[],[4],[],[],[4],[]],[(0,129),(1,562),(2,2340)],[[0],[1],[2],[0,1,0,1],[1,1,2,2],[2,2]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(16,[5,10,28,8,16]),(12,[9,14,4,8]),(4,[1,2,4]),(3,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,2),(8,4,1),(8,4,2)],[1,2,4,264,528,160],[26,138,258,4098],[(16,[5,10,92,8,16]),(76,[137,46,4,8]),(132,[1,2,4]),(11,[1,2]),(0,[1]),(0,[])],0x85041820a1090818108082048083811808a104081810808200f083811820a049086040808204d085041808a104086040808200e003801828a149006050800200d005051800a004006050800200b005051828a0090018008002008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,33),(1,306),(2,1060)],[[0],[1],[2],[0,0,0,1,0,1],[0,0,1,1],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,48],[]⟩,
⟨[(0,[5,10,20,24,16]),(0,[5,10,12,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,1,1),(8,2,1),(8,4,1),(8,8,1),(8,8,4),(16,2,1),(16,4,1)],[1,2,4,264,528,1056],[2,48,128,264,4096],[(64,[5,10,20,152,16]),(128,[261,10,76,8]),(256,[1,38,4]),(2,[1,2]),(9,[1]),(0,[])],0x143801840a0090460a0800208d145081800a0841460a0810208b145081840a0890078208002008143801800a084007820810200e003801840a089106080810200d005081800a004006080800200b005081840a0090018008102008003801800a0040018008002000,[[],[4],[4],[16],[16],[],[],[16],[],[16],[16],[],[],[4],[],[16]],[(0,129),(1,514),(2,2052)],[[0],[1],[2],[1,0,1,0],[2,0,2,0],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,35],[]⟩,
⟨[(16,[5,10,20,24,16]),(0,[5,10,12,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,8,4),(16,1,1)],[1,2,4,264,528,160],[18,34,128,264,4096],[(16,[5,10,84,152,16]),(128,[261,42,76,8]),(256,[1,38,4]),(10,[1,2]),(9,[1]),(0,[])],0x143811848a0490460a0808208d145091808a0841460a0810208b145091848a0890078208082048143811808a084007820810200e003801840a0c9106080818200d005081800a004006080800200b005081840a0090018008182008003801800a0040018008002000,[[],[6],[6],[16],[16],[],[],[16],[],[16],[16],[],[],[6],[],[16]],[(0,33),(1,514),(2,2052)],[[0],[1],[2],[0,1,0,1],[0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,35],[]⟩,
⟨[(16,[5,10,20,24,16]),(8,[5,10,12,8]),(0,[1,6,4]),(2,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,1,1),(8,4,1),(8,8,4),(8,8,8),(16,1,1)],[1,2,4,264,528,160],[18,34,130,264,4096],[(16,[5,10,84,152,16]),(136,[261,42,76,8]),(256,[1,38,4]),(10,[1,2]),(9,[1]),(0,[])],0x143811848a0490460a0808208d145091808a0841460a0810208b145091848a0890078208082048143811808a084007820810200e003801840a0c9106080818200d005081800a004006080800200b005081840a0090018008182008003801800a0040018008002000,[[],[6],[6],[16],[16],[],[],[16],[],[16],[16],[],[],[6],[],[16]],[(0,33),(1,546),(2,2052)],[[0],[1],[2],[1,0,1,0],[0,2,0,2],[0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,24,32,35],[]⟩,
⟨[(2,[5,2,12,24,16]),(0,[9,14,12,8]),(0,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,8,1),(8,8,2),(8,8,8)],[1,2,132,264,1040,2080],[128,288,4096],[(2,[5,2,12,24,16]),(32,[73,78,12,8]),(64,[1,2,4]),(17,[1,2]),(1,[1]),(0,[])],0x6821800a00f0058208102088046801800a00c045800800200a043821800a00f0418208102088043821800a084041820800200e046801800a0090458008102008006821800a00c005800800200a003801800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[4],[],[],[],[],[],[4],[],[],[]],[(0,517),(1,130)],[[0],[1],[0,0],[1,0,0,0,1,0],[1,0,1,0,1,0,1,0],[0,0,1,0,0,1]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23,32,44],[]⟩,
⟨[(2,[5,2,12,24,16]),(0,[9,14,12,8]),(4,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,8,1),(8,8,2)],[1,2,132,264,1040,2080],[128,288,4128],[(2,[5,2,12,24,16]),(32,[73,78,12,8]),(68,[1,2,4]),(17,[1,2]),(1,[1]),(0,[])],0x6821800a00f0058208102088046801800a00c045800800200a043821800a00f0418208102088043821800a084041820800200e046801800a0090458008102008006821800a00c005800800200a003801800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[4],[],[],[],[],[],[4],[],[],[]],[(0,549),(1,130)],[[0],[1],[0,0],[0,0,1,0,1,0],[0,1,0,1,0,1,0,1],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23,32,44],[]⟩,
⟨[(2,[5,2,12,24,16]),(8,[9,14,12,8]),(4,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,1),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,4),(8,8,1)],[1,2,132,264,1040,2080],[160,288,4128],[(2,[5,2,12,24,16]),(40,[73,78,12,8]),(68,[1,2,4]),(17,[1,2]),(1,[1]),(0,[])],0x6821800a00f0058208102088046801800a00c045800800200a043821800a00f0418208102088043821800a084041820800200e046801800a0090458008102008006821800a00c005800800200a003801800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[4],[],[],[],[],[],[4],[],[],[]],[(0,549),(1,162)],[[0],[1],[0,0],[1,0,0,0,1,0],[0,1,0,1,0,1,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,16,19,20,23,32,44],[]⟩,
⟨[(2,[5,2,12,24,16]),(0,[5,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,4,4),(8,8,4),(16,4,1)],[1,2,132,264,1040,2080],[64,128,272,4096],[(2,[5,2,12,24,80]),(64,[133,162,36,40]),(128,[21,18,4]),(40,[9,2]),(4,[1]),(0,[])],0xa3811800a0090a185082020080a3811808a1040a1812c08200a023811800a049021852c202048023841808a044001842c00200c0a3851800a009081802c282008083841800a1040a1850808200a023851800a0090018008282008003801800a0040018008002000,[[],[2],[10,2],[],[2],[2],[2],[],[8,2],[],[2],[8,2],[2]],[(0,1029),(1,258)],[[0],[1],[0,0],[0,0,0,1,0,1],[0,0,1,0,0,1],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,16,26,32],[⟨1,5,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨3,5,[37,90,68,40,112,32,64],[101,90,68,40,112,32],64⟩,⟨5,6,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨7,6,[77,90,116,104,48,96,64],[29,26,20,40,112,96],64⟩,⟨9,7,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨11,7,[117,42,36,8,112,32,64],[117,106,36,8,112,32],64⟩,⟨13,8,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨15,8,[33,98,68,8,16,32,64],[33,98,68,8,16,32],64⟩]⟩,
⟨[(2,[5,2,12,24,16]),(8,[5,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1)],[1,2,132,264,1040,2080],[160,272,4096],[(2,[5,2,12,24,16]),(40,[69,66,4,8]),(64,[5,2,4]),(16,[1,2]),(0,[1]),(0,[])],0x43801800a0090418208102008043801800a084041802c00200a003801800a009001822c102008003821800a004001822c00200c043821800a009041802c102008043821800a084041820800200a003821800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[],[],[4],[],[],[4],[]],[(0,517),(1,162)],[[0],[1],[0,0],[0,1,0,1,0,0],[0,1,0,0,1,0],[1,1]],[0,1,2,3,4,5,6,7,8,12,16,26,32],[]⟩,
⟨[(2,[5,2,12,24,16]),(0,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,4),(8,8,1),(16,2,1)],[1,2,132,264,1040,2080],[64,128,304,4096],[(2,[5,2,12,24,80]),(64,[141,170,36,8]),(128,[21,18,4]),(42,[1,2]),(4,[1]),(0,[])],0xa3841800a0090818108202108083841800a1040a1850800200b023811808a0490018508282148003842800a044021840808200c0a3812800a0090818508202008083842808a144081810800200b003802800a0090018008202008003801800a0040018008002000,[[],[2],[2],[2],[2],[2],[8],[2],[8],[2],[8],[2],[2]],[(0,1029),(1,258)],[[0],[1],[0,0],[0,1,0,1,0,0],[0,1,0,0,1,0],[0,0,0,1,0,0,1,0,1,0,0,1]],[0,1,2,3,4,5,6,7,8,12,14,16,32],[⟨1,9,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨3,10,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨5,11,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨7,12,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨9,13,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨11,14,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨13,11,[123,82,28,40,48,32,64],[11,50,124,40,48,32],64⟩,⟨15,12,[75,34,60,72,112,32,64],[107,34,124,72,112,32],64⟩]⟩,
⟨[(2,[5,2,12,24,16]),(8,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4)],[1,2,132,264,1040,2080],[64,160,304,4096],[(2,[5,2,12,24,80]),(72,[141,138,36,8]),(128,[21,18,4]),(42,[1,2]),(4,[1]),(0,[])],0xa3841800a0090a18008202148083841808a1040a1850808200b023811800a0490218408282108023852808a044001850800200c083802800a00908185082820080a3842800a1440a1800808200b023802800a0090018008202008003801800a0040018008002000,[[],[2],[2],[2],[2],[2],[10],[2],[10],[2],[10],[2],[2]],[(0,1029),(1,290)],[[0],[1],[0,0],[0,0,0,1,0,1],[0,0,1,0,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,32],[⟨1,15,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨3,15,[77,66,84,56,16,96,64],[45,66,20,56,16,96],64⟩,⟨5,16,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨7,16,[13,34,20,120,16,96,64],[45,98,84,120,16,96],64⟩,⟨9,17,[1,2,4,8,16,32,64],[1,2,4,8,16,32],64⟩,⟨11,17,[29,50,52,88,80,96,64],[125,114,116,88,80,96],64⟩,⟨13,16,[91,82,124,40,112,32,64],[75,114,92,40,112,32],64⟩,⟨15,16,[23,18,28,88,48,96,64],[95,50,108,120,112,96],64⟩]⟩,
⟨[(2,[5,2,12,24,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4)],[1,2,132,264,1040,2080],[128,304,4128],[(2,[5,2,12,24,16]),(32,[77,74,4,8]),(68,[5,2,4]),(18,[1,2]),(0,[1]),(0,[])],0x43821800a0090418008102088043821800a084041820800200b003801800a0090018208102088003822800a004001820800200c043802800a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[4],[],[4],[],[4],[],[]],[(0,549),(1,130)],[[0],[1],[0,0],[0,0,0,1,0,1],[0,0,1,0,0,1],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,32],[]⟩,
⟨[(2,[5,2,12,24,16]),(8,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,8,8)],[1,2,132,264,1040,2080],[160,304,4128],[(2,[5,2,12,24,16]),(40,[77,74,4,8]),(68,[5,2,4]),(18,[1,2]),(0,[1]),(0,[])],0x43821800a0090418008102088043821800a084041820800200b003801800a0090018208102088003822800a004001820800200c043802800a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[4],[],[4],[],[4],[],[]],[(0,549),(1,162)],[[0],[1],[0,0],[0,1,0,1,0,0],[0,1,0,0,1,0],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,32],[]⟩,
⟨[(2,[5,2,12,24,16]),(2,[9,2,4,8]),(0,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,8,1),(8,8,2),(16,4,1),(16,4,2)],[1,2,132,264,1040,2080],[132,4096],[(2,[5,2,12,24,16]),(34,[9,2,4,8]),(32,[1,2,4]),(1,[1,2]),(1,[1]),(0,[])],0x3803400a009001802c00200f003803400a00c001802c00200a003801800a009001800800200f003801800a004001800800200e003803400a009001802c002008003803400a00c001802c00200a003801800a0090018008002008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,261),(1,186)],[[0],[1],[0,0],[1,1],[1,1,1,1],[0,0,0,1,1,0,1,1]],[0,1,2,3,4,5,6,7,8,12,16,18,20,22,32,40],[]⟩]
def nx6 : List Raw := [
[(0,[5,10,36,40,48,32]),(0,[1,18,12,8,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,36,40,48,32]),(16,[1,18,12,8,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,4,8,48,32]),(0,[17,2,12,8,16]),(0,[13,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,36,8,48,32]),(0,[17,18,12,8,16]),(0,[13,2,4,8]),(4,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(0,[5,10,4,8,48,32]),(16,[17,2,12,8,16]),(8,[13,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(0,[5,18,20,24,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(0,[21,2,20,24,16]),(0,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(0,[5,18,20,24,16]),(8,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(0,[21,2,20,24,16]),(8,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(0,[13,26,20,8,16]),(0,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(16,[13,26,20,8,16]),(0,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(0,[29,10,20,8,16]),(0,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(16,[29,10,20,8,16]),(0,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(0,[13,26,20,8,16]),(8,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(16,[13,26,20,8,16]),(8,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(8,[13,10,20,8,16]),(0,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(8,[29,26,20,8,16]),(0,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,32]),(8,[13,10,20,8,16]),(8,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])]]
theorem ok6 : cs6.all (fun C => step 6 C nx6) = true := by decide +kernel
def cs7 : List Cert := [
⟨[(0,[5,10,36,40,48,32]),(0,[1,18,12,8,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,4,1),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,4),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(16,8,1),(16,16,1)],[1,2,4,520,1040,262176,2112],[2,48,80,256,512,16384],[(128,[5,10,36,296,560,32]),(512,[1025,18,12,8,16]),(1024,[141,74,4,8]),(4,[69,2,4]),(18,[1,2]),(0,[1]),(0,[])],0x838418a0a509281943020200d283902800a484241923001c08b283942880a109041940811c108083921800a504041900831c10f083921880a489241823021c18d283802820a084281923010208b2839028a0a4090818008002008083861820a0840818008302010003821880a109201863010218d203802820a4042c1803021c00b2038428a0a5090c1940831c108003941820a5840c1900811c00f0039418a0a1092c1903001c00d203902800a004201803000200b203802880a0090018008302008003801800a0040018008002000,[[],[8,4],[32],[],[32],[],[32],[],[8],[12],[4],[12],[8],[4],[8,4],[],[]],[(0,257),(1,2050),(2,8196)],[[0],[1],[2],[1,0,1,0],[2,0,2,0],[0,2,0,1,0,2,0,1],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,25,32,64],[]⟩,
⟨[(0,[5,10,36,40,48,32]),(16,[1,18,12,8,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,4),(16,2,1),(16,2,2),(16,4,2),(16,8,1)],[1,2,4,520,1040,262176,2112],[2,48,80,272,512,16384],[(128,[5,10,36,296,560,32]),(528,[1025,18,12,8,16]),(1024,[141,74,4,8]),(4,[69,2,4]),(18,[1,2]),(0,[1]),(0,[])],0x838418a0a509281943020200d283902800a484241923001c08b283942880a109041940811c108083921800a504041900831c10f083921880a489241823021c18d283802820a084281923010208b2839028a0a4090818008002008083861820a0840818008302010003821880a109201863010218d203802820a4042c1803021c00b2038428a0a5090c1940831c108003941820a5840c1900811c00f0039418a0a1092c1903001c00d203902800a004201803000200b203802880a0090018008302008003801800a0040018008002000,[[],[8,4],[32],[],[32],[],[32],[],[8],[12],[4],[12],[8],[4],[8,4],[],[]],[(0,257),(1,2114),(2,8196)],[[0],[1],[2],[0,1,0,1],[2,0,2,0],[0,1,0,2,0,1,0,2],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,25,32,64],[]⟩,
⟨[(0,[5,10,4,8,48,32]),(0,[17,2,12,8,16]),(0,[13,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,4,1),(8,4,2),(8,4,4),(8,8,4),(16,2,1),(16,2,2),(16,4,2),(16,8,1),(16,8,2),(16,8,4),(16,8,8)],[1,2,4,520,1040,262176,8256],[2,16,32,256,576,16384],[(128,[5,10,260,520,48,32]),(512,[1041,130,12,8,16]),(1024,[13,130,4,8]),(32,[5,2,4]),(32,[1,2]),(0,[1]),(0,[])],0x3801880a089201923000210d203922810a404281943011c10b203822890a009081800831c008003941810a004081900831c00f003821890a089281903001c18d203902800a404201943010210b203922880a4890019008202088003901800a4040019008302010003901880a409201903030208d203802810a004281803011c00b203902890a489081900821c088003841810a404081800831c00f003841890a409281843001c00d203822800a004201803020200b203802880a0090018008102008003801800a0040018008002000,[[],[8,4],[4],[],[8],[],[44],[],[4],[44],[12],[8],[44],[12],[8,4],[],[]],[(0,257),(1,2050),(2,8196)],[[0],[1],[2],[0,1,0,1],[0,2,0,2],[0,1,0,2,0,1,0,2],[1,2,1,2]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,25,32,64],[]⟩,
⟨[(0,[5,10,36,8,48,32]),(0,[17,18,12,8,16]),(0,[13,2,4,8]),(4,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(8,1,1),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,4),(16,2,1),(16,2,2),(16,4,2),(16,8,1),(16,8,2)],[1,2,4,520,1040,262176,2112],[2,32,80,256,528,16384],[(128,[5,10,36,264,560,32]),(512,[1041,18,12,8,16]),(1024,[141,66,4,8]),(4,[69,2,4]),(16,[1,2]),(0,[1]),(0,[])],0x83841880a489201863010200d203922800a404241923001c18b2038628a0a1090c1840831c108083941800a1040c1800811c10f0839418a0a089241903011c08d203902820a404201923010218b203922880a1890819008002008083901820a40408190080020100039418a0a109281943010208d283802820a0042c1803021c00b283942880a489041840811c108003841820a504041800831c00f003841880a1092c1823001c00d283822800a004281803010200b2838028a0a0090018008002008003801800a0040018008002000,[[],[4,8],[32],[],[4],[],[12],[],[8],[32],[32],[4],[8],[12],[8,4],[],[]],[(0,257),(1,2050),(2,8196)],[[0],[1],[2],[1,0,1,0],[0,2,0,2],[0,1,0,2,0,1,0,2],[1,2,1,2]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,25,32,64],[]⟩,
⟨[(0,[5,10,4,8,48,32]),(16,[17,2,12,8,16]),(8,[13,2,4,8]),(0,[5,2,4]),(0,[1,2]),(0,[1]),(0,[])],[(2,1,1),(2,2,1),(2,2,2),(4,1,1),(4,2,1),(4,2,2),(4,4,1),(4,4,4),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,4),(16,2,1),(16,2,2),(16,4,2),(16,4,4),(16,8,1)],[1,2,4,520,1040,262176,8256],[2,16,32,320,576,16448],[(128,[5,10,260,520,48,32]),(528,[1041,130,12,8,16]),(1032,[13,130,4,8]),(32,[5,2,4]),(32,[1,2]),(0,[1]),(0,[])],0x3801880a089201923000210d203922810a404281943011c10b203822890a009081800831c008003941810a004081900831c00f003821890a089281903001c18d203902800a404201943010210b203922880a4890019008202088003901800a4040019008302010003901880a409201903030208d203802810a004281803011c00b203902890a489081900821c088003841810a404081800831c00f003841890a409281843001c00d203822800a004201803020200b203802880a0090018008102008003801800a0040018008002000,[[],[8,4],[4],[],[8],[],[44],[],[4],[44],[12],[8],[44],[12],[8,4],[],[]],[(0,257),(1,2114),(2,8260)],[[0],[1],[2],[0,1,0,1,1,1],[0,1,1,2,0,2],[0,1,0,2,0,1,0,2],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,18,24,25,32,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(0,[5,18,20,24,16]),(0,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,1),(16,4,1),(16,4,2)],[1,2,260,520,2064,4128,8256],[128,256,528,16384],[(2,[5,2,12,24,48,160]),(128,[261,338,84,24,16]),(256,[45,42,36,8]),(84,[5,18,4]),(10,[1,2]),(4,[1]),(0,[])],0xa3801808a00f0818508282108083811808a144081803408200b023811800a0490018434202048023841800a004086043408200e0a3841808a00f0260134202108085051800a1440a1850800204b003851800a04f0860508282148005011808a0440a604080020100a5001800a00900601082820080a5001808a104006003408200b005011808a00f0a60534202108005051800a044001843400200e0a5041800a0090818034282008083841808a104006010808200b005051800a0090018008282008003801800a0040018008002000,[[],[2],[10,2],[2],[2],[2],[],[2],[8,2],[2],[2],[2],[2],[8,2],[2],[2],[2]],[(0,2053),(1,514)],[[0],[1],[0,0],[1,0,0,0,1,0],[0,0,1,0,0,1],[0,1,0,1,0,1,0,1],[0,0,0,1,0,1,0,0,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,15,16,19,26,32,44,64],[⟨1,0,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨3,1,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨5,0,[53,202,228,72,112,32,192,128],[53,74,228,200,112,32,192],128⟩,⟨7,1,[29,138,84,200,48,224,192,128],[109,10,116,72,240,96,192],128⟩,⟨9,2,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨11,3,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨13,2,[229,250,68,232,240,32,192,128],[37,186,196,232,240,32,192],128⟩,⟨15,3,[213,66,164,248,208,224,64,128],[117,66,228,184,208,224,64],128⟩]⟩,
⟨[(2,[5,2,12,24,48,32]),(0,[21,2,20,24,16]),(0,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,4),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(32,1,1)],[1,2,260,520,2064,4128,8256],[128,256,592,16384],[(2,[5,2,12,24,48,160]),(128,[277,322,84,88,16]),(256,[45,42,36,8]),(80,[21,18,4]),(10,[1,2]),(4,[1]),(0,[])],0x85011800a00f00685082821080a5001800a144006803000200b023811808a0490218130202048003851800a004086843008200e0a5041800a00f0818430282108083841808a104026840808204b023841808a04f0a68008202148025001800a04408681080820100a3801800a0090a185082820080a3801800a1040a1853000200b025001800a00f0a68530282108005051800a044021813000200e0a3851800a00900680302820080a5041800a1440a1850800200b005051800a0090018008282008003801800a0040018008002000,[[],[2],[10],[2],[2],[2],[],[2],[10,2],[],[2],[],[8],[2],[2],[2],[2]],[(0,2053),(1,514)],[[0],[1],[0,0],[0,0,0,1,0,1],[1,0,0,1,0,0],[1,0,1,0,1,0,1,0],[0,0,1,0,0,1,0,0,1,0,0,1]],[0,1,2,3,4,5,6,7,8,12,15,16,26,27,32,44,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(0,[5,18,20,24,16]),(8,[13,10,4,8]),(4,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,1),(16,4,1)],[1,2,260,520,2064,4128,8256],[256,528,16448],[(2,[5,2,12,24,48,32]),(64,[133,146,20,24,16]),(136,[13,10,4,8]),(36,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43801800a00f0418208102088043801800a084041803400200b003801800a0090018234102008003821800a004046023400200e043821800a00f0060034102088045021800a084041820800200b003821800a00f0460208102088005001800a0040460208002010045001800a0090060008102008045001800a084006003400200b005001800a00f0460234102088005021800a004001823400200e045021800a0090418034102008043821800a084006000800200b005021800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[],[],[4],[],[],[],[],[4],[],[],[]],[(0,1093),(1,258)],[[0],[1],[0,0],[0,0,0,1,0,1],[1,0,0,1,0,0],[1,0,1,0,1,0,1,0],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,19,26,32,44,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(0,[21,2,20,24,16]),(8,[13,10,4,8]),(0,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,4),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2)],[1,2,260,520,2064,4128,8256],[256,592,16448],[(2,[5,2,12,24,48,32]),(64,[149,130,20,24,16]),(136,[13,10,4,8]),(32,[5,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x45001800a00f0068208102088045001800a084006803000200b003801800a0090018030102008003821800a004046823000200e045021800a00f0418230102088043821800a084006820800200b003821800a00f0468008102088005001800a0040468008002010043801800a0090418208102008043801800a084041823000200b005001800a00f0468230102088005021800a004001803000200e043821800a0090068030102008045021800a084041820800200b005021800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[],[],[4],[],[],[],[4],[],[],[],[]],[(0,1093),(1,258)],[[0],[1],[0,0],[0,0,0,0,0,0,0,1,0,1],[0,0,1,0,0,1],[0,1,0,1,0,1,0,1],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,15,16,26,27,32,44,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(0,[13,26,20,8,16]),(0,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2)],[1,2,260,520,2064,4128,8256],[128,256,560,16384],[(2,[5,2,12,24,48,160]),(128,[269,346,84,72,16]),(256,[45,42,36,8]),(70,[1,2,4]),(10,[1,2]),(4,[1]),(0,[])],0xa3813c08a009081800828200e083843c00a104081840800200b023811808a0490218508282148023853008a044001840808200d083802808a0090a1840828210e0a3853008a1440a1810808204b003803000a049021800820214e003843c08a0040018108002010083841800a0090818008202108083841800a104081850800200b003803c08a009021850828200e003842800a004021850808200d083803000a0090818408202008083842800a104081800800200b003802800a0090018008202008003801800a0040018008002000,[[],[2],[2],[2],[2],[2],[8],[2],[8],[2],[8],[],[8],[2],[8],[8],[2]],[(0,2053),(1,514)],[[0],[1],[0,0],[0,1,0,1,0,0],[1,0,1,0,0,1,0,1],[0,0,1,0,0,1,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,1,0,0,1]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64],[⟨5,4,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨7,5,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨13,4,[251,26,92,24,80,224,64,128],[35,106,44,152,80,224,64],128⟩,⟨15,5,[143,74,172,200,16,32,64,128],[127,234,12,200,16,32,64],128⟩]⟩,
⟨[(2,[5,2,12,24,48,32]),(16,[13,26,20,8,16]),(0,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,1),(16,4,1)],[1,2,260,520,2064,4128,8256],[128,320,560,16384],[(2,[5,2,12,24,48,160]),(144,[269,282,84,72,16]),(256,[45,42,36,8]),(70,[1,2,4]),(10,[1,2]),(4,[1]),(0,[])],0xa3803c00a049081810820200e083843c08a104081840808200b023811800a0490218408282108003853008a044021850808200d0a3812800a0490a1840820214e083843000a1440a1800800204b023813008a009021800828210e003853c08a0040018108002010083841800a0090a18108202148083841808a104081850808200b003803c00a049001840820200e023852800a004021840808200d0a3803000a00908184082820080a3842808a104081810808200b023802800a0090018008202008003801800a0040018008002000,[[],[2],[2],[2],[2],[2],[10],[2],[10],[2],[10],[],[10],[2],[10],[10],[2]],[(0,2053),(1,578)],[[0],[1],[0,0],[0,1,0,1,0,0,1,1],[0,1,0,0,1,0],[0,0,1,0,0,1,0,1,0,0,1,0],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64],[⟨1,6,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨3,6,[123,234,28,184,144,96,64,128],[83,58,140,56,144,96,64],128⟩,⟨9,7,[1,2,4,8,16,32,64,128],[1,2,4,8,16,32,64],128⟩,⟨11,7,[123,226,28,8,176,160,192,128],[251,98,156,8,176,160,192],128⟩]⟩,
⟨[(2,[5,2,12,24,48,32]),(0,[29,10,20,8,16]),(0,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,4)],[1,2,260,520,2064,4128,8256],[256,624,16384],[(2,[5,2,12,24,48,32]),(64,[157,138,20,8,16]),(128,[13,10,4,8]),(34,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43821800a0090418008102088043821800a084041820800200b003801800a0090018208102008003822800a004001820800200c043802800a0090418208102088043822800a084041800800200b003822800a0090018008102088003821800a004001800800200d043801800a0090418008102008043801800a084041820800200b003821800a0090018208102088003802800a004001820800200c043822800a0090418208102008043802800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,1029),(1,258)],[[0],[1],[0,0],[1,0,0,0,1,0],[0,1,0,0,1,0],[0,0,0,1,0,1,0,0,0,1,0,1],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,14,16,32,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(16,[29,10,20,8,16]),(0,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(8,8,8),(16,1,1),(16,2,1),(16,2,2)],[1,2,260,520,2064,4128,8256],[320,624,16384],[(2,[5,2,12,24,48,32]),(80,[157,138,20,8,16]),(128,[13,10,4,8]),(34,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43821800a0090418008102088043821800a084041820800200b003801800a0090018208102008003822800a004001820800200c043802800a0090418208102088043822800a084041800800200b003822800a0090018008102088003821800a004001800800200d043801800a0090418008102008043801800a084041820800200b003821800a0090018208102088003802800a004001820800200c043822800a0090418208102008043802800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,1029),(1,322)],[[0],[1],[0,0],[0,1,0,1,0,0],[0,1,0,0,1,0,1,1],[0,0,0,1,0,1,0,0,0,1,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,32,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(0,[13,26,20,8,16]),(8,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,1),(16,4,1)],[1,2,260,520,2064,4128,8256],[256,560,16448],[(2,[5,2,12,24,48,32]),(64,[141,154,20,8,16]),(136,[13,10,4,8]),(38,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43803c00a009041800810200e043823c00a084041820800200b003801800a0090018208102088003823000a004001820800200d043802800a009041820810208e043823000a084041800800200b003803000a009001800810208e003823c00a0040018008002010043821800a0090418008102088043821800a084041820800200b003803c00a009001820810200e003822800a004001820800200d043803000a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[4],[],[4],[],[4],[],[4],[],[4],[4],[]],[(0,1093),(1,258)],[[0],[1],[0,0],[0,0,0,0,0,1,0,1,0,0],[0,1,0,0,1,0],[0,0,1,0,0,1,0,1,0,0,1,0],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(16,[13,26,20,8,16]),(8,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,8),(16,1,1),(16,2,1)],[1,2,260,520,2064,4128,8256],[320,560,16448],[(2,[5,2,12,24,48,32]),(80,[141,154,20,8,16]),(136,[13,10,4,8]),(38,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43803c00a009041800810200e043823c00a084041820800200b003801800a0090018208102088003823000a004001820800200d043802800a009041820810208e043823000a084041800800200b003803000a009001800810208e003823c00a0040018008002010043821800a0090418008102088043821800a084041820800200b003803c00a009001820810200e003822800a004001820800200d043803000a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[4],[],[4],[],[4],[],[4],[],[4],[4],[]],[(0,1093),(1,322)],[[0],[1],[0,0],[0,1,0,1,0,0],[0,1,0,0,1,0,1,1],[0,0,1,0,0,1,0,1,0,0,1,0],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(8,[13,10,20,8,16]),(0,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,2),(16,4,1),(16,8,4)],[1,2,260,520,2064,4128,8256],[288,560,16384],[(2,[5,2,12,24,48,32]),(72,[141,138,20,8,16]),(128,[13,10,4,8]),(38,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43801800a0090418008102088043801800a084041820800200b003801800a0090018208102008003822800a004001820800200c043822800a0090418208102088043802800a084041800800200b003822800a0090018008102088003821800a004001800800200d043821800a0090418008102008043821800a084041820800200b003821800a0090018208102088003802800a004001820800200c043802800a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,1029),(1,290)],[[0],[1],[0,0],[0,0,0,1,0,1],[0,0,1,0,0,1],[1,1],[0,0,0,1,1,0,1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,32,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(8,[29,26,20,8,16]),(0,[13,10,4,8]),(2,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(8,8,8),(16,1,1),(16,2,1),(16,4,2)],[1,2,260,520,2064,4128,8256],[288,624,16384],[(2,[5,2,12,24,48,32]),(72,[157,154,20,8,16]),(128,[13,10,4,8]),(34,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43821800a009041800810200e043821800a084041820800200b003801800a0090018208102088003823000a004001820800200d043803000a009041820810208e043822800a084041800800200b003823000a009001800810208e003823c00a0040018008002010043803c00a0090418008102088043823c00a084041820800200b003803c00a009001820810200e003822800a004001820800200d043802800a0090418208102008043803000a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[4],[],[4],[],[4],[],[4],[],[4],[4],[]],[(0,1029),(1,290)],[[0],[1],[0,0],[0,1,0,1,0,0,1,1],[1,0,0,1,0,0],[1,1],[0,0,0,1,1,0,1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,22,32,40,46,64],[]⟩,
⟨[(2,[5,2,12,24,48,32]),(8,[13,10,20,8,16]),(8,[13,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,8),(16,1,1),(16,4,1)],[1,2,260,520,2064,4128,8256],[288,560,16448],[(2,[5,2,12,24,48,32]),(72,[141,138,20,8,16]),(136,[13,10,4,8]),(38,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43801800a0090418008102088043801800a084041820800200b003801800a0090018208102008003822800a004001820800200c043822800a0090418208102088043802800a084041800800200b003822800a0090018008102088003821800a004001800800200d043821800a0090418008102008043821800a084041820800200b003821800a0090018208102088003802800a004001820800200c043802800a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,1093),(1,290)],[[0],[1],[0,0],[0,1,0,1,0,0,1,1],[1,0,0,1,0,0],[1,1],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,32,64],[]⟩]
def nx7 : List Raw := [
[(2,[5,2,12,24,48,96,64]),(0,[5,50,52,24,16,32]),(0,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,96,64]),(32,[5,50,52,24,16,32]),(0,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,96,64]),(0,[5,50,52,24,16,32]),(16,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,96,64]),(32,[5,50,52,24,16,32]),(16,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,96,64]),(0,[45,26,52,40,16,32]),(0,[29,26,20,8,16]),(14,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,96,64]),(32,[45,26,52,40,16,32]),(0,[29,26,20,8,16]),(14,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,96,64]),(16,[13,26,52,40,16,32]),(0,[29,26,20,8,16]),(6,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],
[(2,[5,2,12,24,48,96,64]),(16,[13,26,52,40,16,32]),(16,[29,26,20,8,16]),(6,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])]]
theorem ok7 : cs7.all (fun C => step 7 C nx7) = true := by decide +kernel
def cs8 : List Cert := [
⟨[(2,[5,2,12,24,48,96,64]),(0,[5,50,52,24,16,32]),(0,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,1),(16,4,1),(16,4,2),(16,8,1),(16,8,2),(16,8,4),(16,8,8),(16,16,1),(16,16,8),(32,1,1),(32,2,1)],[1,2,516,1032,4112,8224,16448,32896],[512,1040,65536],[(2,[5,2,12,24,48,96,64]),(128,[261,306,52,24,16,32]),(256,[29,26,20,8,16]),(76,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43822800a0100418008102008043801800a084041823800200c003801800a0090018038102008003802800a004046803800200f043802800a0100068038102008045821800a084041820800200c003821800a0100468208102088005801800a0040468008002011045822800a0090068008102088045822800a084006823800200c005801800a0100468238102008005821800a004001803800200f045802800a0090418238102088043802800a084006800800200c005821800a0090018208102088003822800a0040018208002012043801800a0100418008102088043822800a084041823800200c003822800a0090018238102088003821800a004046823800200f043821800a0100068238102088045802800a084041800800200c003802800a0100468008102008005822800a0040468208002011045801800a0090068208102008045801800a084006803800200c005822800a0100468038102088005802800a004001823800200f045821800a0090418038102008043821800a084006820800200c005802800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[],[],[4],[],[],[],[],[],[4],[],[],[],[]],[(0,2053),(1,514)],[[0],[1],[0,0],[1,0,0,0,1,0],[0,0,1,0,0,1],[0,0,0,1,0,1,0,1,0,1,0,0],[0,0,1,0,1,0,0,0,1,0,1,0],[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,14,15,16,19,26,32,44,64,128],[]⟩,
⟨[(2,[5,2,12,24,48,96,64]),(32,[5,50,52,24,16,32]),(0,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(8,8,8),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(16,8,1),(16,8,2),(16,8,4),(16,8,8),(16,16,1)],[1,2,516,1032,4112,8224,16448,32896],[640,1040,65536],[(2,[5,2,12,24,48,96,64]),(160,[261,306,52,24,16,32]),(256,[29,26,20,8,16]),(76,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43822800a0100418008102008043801800a084041823800200c003801800a0090018038102008003802800a004046803800200f043802800a0100068038102008045821800a084041820800200c003821800a0100468208102088005801800a0040468008002011045822800a0090068008102088045822800a084006823800200c005801800a0100468238102008005821800a004001803800200f045802800a0090418238102088043802800a084006800800200c005821800a0090018208102088003822800a0040018208002012043801800a0100418008102088043822800a084041823800200c003822800a0090018238102088003821800a004046823800200f043821800a0100068238102088045802800a084041800800200c003802800a0100468008102008005822800a0040468208002011045801800a0090068208102008045801800a084006803800200c005822800a0100468038102088005802800a004001823800200f045821800a0090418038102008043821800a084006820800200c005802800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[],[],[4],[],[],[],[],[],[4],[],[],[],[]],[(0,2053),(1,642)],[[0],[1],[0,0],[1,0,0,0,1,0,1,1],[0,0,1,0,0,1,1,1],[0,1,0,1,0,1,0,1,1,1],[0,0,1,0,1,0,0,0,1,0,1,0],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,15,16,19,26,32,44,64,128],[]⟩,
⟨[(2,[5,2,12,24,48,96,64]),(0,[5,50,52,24,16,32]),(16,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(16,1,1),(16,2,1),(16,4,1),(16,4,2),(16,4,4),(16,8,1),(16,8,2),(16,8,4),(16,8,8),(16,16,1)],[1,2,516,1032,4112,8224,16448,32896],[512,1040,65664],[(2,[5,2,12,24,48,96,64]),(128,[261,306,52,24,16,32]),(272,[29,26,20,8,16]),(76,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43822800a0100418008102008043801800a084041823800200c003801800a0090018038102008003802800a004046803800200f043802800a0100068038102008045821800a084041820800200c003821800a0100468208102088005801800a0040468008002011045822800a0090068008102088045822800a084006823800200c005801800a0100468238102008005821800a004001803800200f045802800a0090418238102088043802800a084006800800200c005821800a0090018208102088003822800a0040018208002012043801800a0100418008102088043822800a084041823800200c003822800a0090018238102088003821800a004046823800200f043821800a0100068238102088045802800a084041800800200c003802800a0100468008102008005822800a0040468208002011045801800a0090068208102008045801800a084006803800200c005822800a0100468038102088005802800a004001823800200f045821800a0090418038102008043821800a084006820800200c005802800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[],[],[4],[],[],[],[],[],[4],[],[],[],[]],[(0,2181),(1,514)],[[0],[1],[0,0],[0,0,0,0,1,0,0,0,1,0],[0,0,0,0,0,0,1,0,0,1],[0,1,0,1,0,1,0,1],[0,0,1,0,1,0,0,0,1,0,1,0],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,14,15,16,19,26,32,44,64,128],[]⟩,
⟨[(2,[5,2,12,24,48,96,64]),(32,[5,50,52,24,16,32]),(16,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(8,8,8),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(16,8,1),(16,8,2),(16,8,4)],[1,2,516,1032,4112,8224,16448,32896],[640,1040,65664],[(2,[5,2,12,24,48,96,64]),(160,[261,306,52,24,16,32]),(272,[29,26,20,8,16]),(76,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43822800a0100418008102008043801800a084041823800200c003801800a0090018038102008003802800a004046803800200f043802800a0100068038102008045821800a084041820800200c003821800a0100468208102088005801800a0040468008002011045822800a0090068008102088045822800a084006823800200c005801800a0100468238102008005821800a004001803800200f045802800a0090418238102088043802800a084006800800200c005821800a0090018208102088003822800a0040018208002012043801800a0100418008102088043822800a084041823800200c003822800a0090018238102088003821800a004046823800200f043821800a0100068238102088045802800a084041800800200c003802800a0100468008102008005822800a0040468208002011045801800a0090068208102008045801800a084006803800200c005822800a0100468038102088005802800a004001823800200f045821800a0090418038102008043821800a084006820800200c005802800a0090018008102008003801800a0040018008002000,[[],[],[4],[],[],[],[],[],[4],[],[],[],[],[],[4],[],[],[],[]],[(0,2181),(1,642)],[[0],[1],[0,0],[1,0,0,0,1,0],[0,0,1,0,0,1],[0,1,0,1,0,1,0,1],[0,0,1,0,1,0,0,0,1,0,1,0],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,15,16,19,26,32,44,64,128],[]⟩,
⟨[(2,[5,2,12,24,48,96,64]),(0,[45,26,52,40,16,32]),(0,[29,26,20,8,16]),(14,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(8,8,8),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(16,4,4),(16,8,1),(16,8,2),(16,8,4),(16,8,8),(32,1,1)],[1,2,516,1032,4112,8224,16448,32896],[512,1200,65536],[(2,[5,2,12,24,48,96,64]),(128,[301,282,52,40,16,32]),(256,[29,26,20,8,16]),(78,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43803c00a009041800810208e043823c00a0840418208002011003801800a0090018208102008003803000a004001820800200d043822800a009041820810208e043803000a084041800800200b003823000a009001800810200e003823c00a0040018008002010043821800a0090418008102088043821800a0840418208002011003823c00a009001820810208e003822800a004001820800200d043823000a0090418208102088043822800a0840418008002011003822800a0090018008102088003821800a0040018008002012043823c00a009041800810200e043803c00a084041820800200b003821800a0090018208102088003823000a004001820800200d043802800a009041820810200e043823000a0840418008002011003803000a009001800810208e003803c00a0040018008002010043801800a0090418008102008043801800a084041820800200b003803c00a009001820810200e003802800a004001820800200d043803000a0090418208102008043802800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,2053),(1,514)],[[0],[1],[0,0],[1,0,0,0,1,0],[0,0,0,1,0,0,0,1,0,1,0,1],[0,0,1,0,0,1,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,1,0,0,1],[0,1,0,1,0,1,0,1]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64,80,128],[]⟩,
⟨[(2,[5,2,12,24,48,96,64]),(32,[45,26,52,40,16,32]),(0,[29,26,20,8,16]),(14,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,8),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(16,4,4),(16,8,1),(16,8,2),(16,8,4),(16,8,8),(32,1,1)],[1,2,516,1032,4112,8224,16448,32896],[640,1200,65536],[(2,[5,2,12,24,48,96,64]),(160,[301,282,52,40,16,32]),(256,[29,26,20,8,16]),(78,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43803c00a009041800810208e043823c00a0840418208002011003801800a0090018208102008003803000a004001820800200d043822800a009041820810208e043803000a084041800800200b003823000a009001800810200e003823c00a0040018008002010043821800a0090418008102088043821800a0840418208002011003823c00a009001820810208e003822800a004001820800200d043823000a0090418208102088043822800a0840418008002011003822800a0090018008102088003821800a0040018008002012043823c00a009041800810200e043803c00a084041820800200b003821800a0090018208102088003823000a004001820800200d043802800a009041820810200e043823000a0840418008002011003803000a009001800810208e003803c00a0040018008002010043801800a0090418008102008043801800a084041820800200b003803c00a009001820810200e003802800a004001820800200d043803000a0090418208102008043802800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,2053),(1,642)],[[0],[1],[0,0],[0,1,0,1,0,0],[0,0,0,1,0,0,1,0,0,0],[0,0,1,0,0,1,0,1,0,0,1,0],[0,0,1,0,0,1,0,0,1,0,0,1],[1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64,80,128],[]⟩,
⟨[(2,[5,2,12,24,48,96,64]),(16,[13,26,52,40,16,32]),(0,[29,26,20,8,16]),(6,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,2),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(8,8,8),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(16,4,4),(16,8,1),(16,8,2),(16,8,4),(16,16,8)],[1,2,516,1032,4112,8224,16448,32896],[576,1072,65536],[(2,[5,2,12,24,48,96,64]),(144,[269,282,52,40,16,32]),(256,[29,26,20,8,16]),(70,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43823c00a009041800810208e043803c00a0840418208002011003801800a0090018208102008003823000a004001820800200d043802800a009041820810208e043803000a084041800800200b003803000a009001800810200e003823c00a0040018008002010043801800a0090418008102088043801800a0840418208002011003823c00a009001820810208e003822800a004001820800200d043823000a0090418208102088043802800a0840418008002011003822800a0090018008102088003821800a0040018008002012043803c00a009041800810200e043823c00a084041820800200b003821800a0090018208102088003803000a004001820800200d043822800a009041820810200e043823000a0840418008002011003823000a009001800810208e003803c00a0040018008002010043821800a0090418008102008043821800a084041820800200b003803c00a009001820810200e003802800a004001820800200d043803000a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,2053),(1,578)],[[0],[1],[0,0],[0,1,0,1,0,1,1,0],[0,1,0,0,1,0],[0,0,1,0,1,0,0,0,1,0,1,0],[1,1],[0,0,0,1,1,0,1,1]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64,80,128],[]⟩,
⟨[(2,[5,2,12,24,48,96,64]),(16,[13,26,52,40,16,32]),(16,[29,26,20,8,16]),(6,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(4,2,1),(4,2,2),(4,4,1),(4,4,2),(4,4,4),(8,1,1),(8,2,1),(8,2,2),(8,4,1),(8,4,2),(8,4,4),(8,8,1),(8,8,2),(8,8,4),(8,8,8),(16,1,1),(16,2,1),(16,2,2),(16,4,1),(16,4,2),(16,4,4),(16,8,1),(16,8,8)],[1,2,516,1032,4112,8224,16448,32896],[576,1072,65664],[(2,[5,2,12,24,48,96,64]),(144,[269,282,52,40,16,32]),(272,[29,26,20,8,16]),(70,[1,2,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])],0x43823c00a009041800810208e043803c00a0840418208002011003801800a0090018208102008003823000a004001820800200d043802800a009041820810208e043803000a084041800800200b003803000a009001800810200e003823c00a0040018008002010043801800a0090418008102088043801800a0840418208002011003823c00a009001820810208e003822800a004001820800200d043823000a0090418208102088043802800a0840418008002011003822800a0090018008102088003821800a0040018008002012043803c00a009041800810200e043823c00a084041820800200b003821800a0090018208102088003803000a004001820800200d043822800a009041820810200e043823000a0840418008002011003823000a009001800810208e003803c00a0040018008002010043821800a0090418008102008043821800a084041820800200b003803c00a009001820810200e003802800a004001820800200d043803000a0090418208102008043822800a084041800800200b003802800a0090018008102008003801800a0040018008002000,[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[(0,2181),(1,578)],[[0],[1],[0,0],[0,1,0,1,0,0,1,1],[1,0,1,0,0,1,0,1],[0,0,1,0,1,0,0,0,1,0,1,0],[1,1],[0,0,0,0]],[0,1,2,3,4,5,6,7,8,12,14,16,30,32,40,46,64,80,128],[]⟩]
def nx8 : List Raw := [
]
theorem ok8 : cs8.all (fun C => step 8 C nx8) = true := by decide +kernel

def satB {G : Type} [Group G] [DecidableEq G] : List G → Raw → Bool
  | [], [] => true
  | g::gs, (q,cs)::R => decide (g*g = ev (fun _ => 1) gs q) &&
      all2 (fun h c => decide (h*g = g*ev (fun _ => 1) gs c)) gs cs && satB gs R
  | _, _ => false
theorem satB_sound {G : Type} [Group G] [DecidableEq G] : ∀ (gs : List G) (R : Raw), satB gs R = true →
    Sat (fun _ => 1) gs R
  | [], [], _ => trivial
  | g::gs, (q,cs)::R, h => by
    simp only [satB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, (all2_sound _ _ _ h.1.2).imp fun _ _ h => of_decide_eq_true h, satB_sound gs R h.2⟩
  | [], _::_, h => by simp [satB] at h
  | _::_, [], h => by simp [satB] at h

/-- generators of a group of order 256 acting on 16 points -/
def xg : List (Equiv.Perm (Fin 16)) := [
⟨fun i => [1,0,14,13,5,4,9,15,10,2,3,12,7,8,6,11][i.1]!, fun i => [1,0,9,10,5,4,14,12,13,6,8,15,11,3,2,7][i.1]!, by decide +kernel, by decide +kernel⟩,
⟨fun i => [0,14,2,8,4,15,11,7,3,13,12,6,10,9,1,5][i.1]!, fun i => [0,14,2,8,4,15,11,7,3,13,12,6,10,9,1,5][i.1]!, by decide +kernel, by decide +kernel⟩,
⟨fun i => [0,1,6,8,4,5,2,11,3,14,13,7,15,10,9,12][i.1]!, fun i => [0,1,6,8,4,5,2,11,3,14,13,7,15,10,9,12][i.1]!, by decide +kernel, by decide +kernel⟩,
⟨fun i => [2,14,0,11,7,15,8,4,6,13,9,3,10,12,5,1][i.1]!, fun i => [2,15,0,11,7,14,8,4,6,10,12,3,13,9,1,5][i.1]!, by decide +kernel, by decide +kernel⟩,
⟨fun i => [0,10,7,3,4,13,11,2,8,15,5,6,14,1,9,12][i.1]!, fun i => [0,13,7,3,4,10,11,2,8,14,1,6,15,5,12,9][i.1]!, by decide +kernel, by decide +kernel⟩,
⟨fun i => [8,13,11,0,3,10,2,6,4,15,1,7,14,5,9,12][i.1]!, fun i => [3,10,6,4,8,13,7,11,0,14,5,2,15,1,12,9][i.1]!, by decide +kernel, by decide +kernel⟩,
⟨fun i => [4,1,7,8,0,5,11,2,3,9,10,6,12,13,14,15][i.1]!, fun i => [4,1,7,8,0,5,11,2,3,9,10,6,12,13,14,15][i.1]!, by decide +kernel, by decide +kernel⟩,
⟨fun i => [4,5,7,8,0,1,11,2,3,12,13,6,9,10,15,14][i.1]!, fun i => [4,5,7,8,0,1,11,2,3,12,13,6,9,10,15,14][i.1]!, by decide +kernel, by decide +kernel⟩]
def xR : Raw := [(2,[5,2,12,24,48,96,64]),(0,[5,50,52,24,16,32]),(0,[29,26,20,8,16]),(12,[5,10,4,8]),(6,[1,2,4]),(2,[1,2]),(0,[1]),(0,[])]
def xdec : ℕ := 0x6d00000000000000890000000000000000000000000000000000000000000000000000000000000000000000000000007f00000000000000000000005b000000000000bd000000000000000099000000ad000000000000004900000000000000000000000000000000000000000000000000006f000000008b00000000000000bf00000000000000000000009b0000000000007d00000000000000005900000000000000000000000000000000000000000000af000000004b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0000000000000000c900000000000000000000000000000000000000000000000000000000000000000000000000003f000000001b00000000000000fd00000000000000d900000000000000000000ed000000000000000009000000000000000000000000000000000000002f0000000000000000000000cb000000000000ff00000000db000000000000003d00000000000000190000000000000000000000000000000000000000000000ef00000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b70000f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5000000000061000000000000000000006700000000e3000000000000000000770000330000000000000000000000000000000000000000000000000000000000f500b1000000000000000000000000250000000000a100000000000000000000a700000000230000000000000000000000000000000000000000000000000000350071000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b900000000000000000000009d0000000000000000000000000000000000000000000000000000000000000000000000000000eb00000000000000000f00000000000069000000008d000000000000007900000000000000000000005d00000000000000000000000000000000000000fb00000000000000df000000000000000000002b0000000000000000cf000000000000a9000000004d00000000000000000000000000000000000000000000003b000000000000001f0000000000000000000000000000000000b800009c0000000000000000000000007800005c00000000000000ea000000000000000e00000000000000680000008c0000000000000000000000000000000000000000000000000000002a00000000000000ce00000000000000a80000004c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000defa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e3a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f700000000b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000a50021000000000000000000000000270000a30000000000000000000000000037000000007300000000000000000000000000000000000000000000000000b50000000000f1000000000000000000006500e1000000000000000000000000e70000630000000000000000000000000000000000000000000000000000000075000000000031000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f900000000dd000000000000000000000000000000000000000000000000000000000000000000000000000000ab000000000000004f00000000000000290000000000000000000000cd00000000000039000000001d0000000000000000000000000000000000000000000000000000bb00000000000000009f0000006b000000000000008f00000000000000e900000000000000000000000d000000000000000000000000000000000000000000007b00000000000000005f00000000000000000000b2000000f600000000000000000000007200000036000000000000200000000000000000a4000000000000a200000026000000000000000000000000000000000000000000000000000000e000000000000000006400000000000062000000e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007430000000000000000000000000000000000000000000000000000000000000000000886c000000000000000000000000000048ac0000000000000000000000000000007e00005a00000000000000bc000000000000009800000000000000000000000000000000000000000000000000000000be00009a000000000000007c0000000000000058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e0000008a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae0000004a000000000000000000000000000000000000000000000000000000f8000000dc0000000000000000000000380000001c0000000000000000000000000000004eaa000000000000000000000000000000280000cc0000000000000000000000000000000000000000000000000000008e6a000000000000000000000000000000e800000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba000000000000009e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a000000000000005e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008300000000008700000000000000000000000000000000000000000000000000000000000000000000000000000000000091000000005500000000000000000000530097000000000000000000000000430000000000470000000000000000000000000000000000000000000000000081000085000000000000000000000000005100000000950000000000000000000093005700000000000000000000000000000000000000000000000000000000410000450000000000000000000000000000000000000000828600000000000000000000000000004246000000000000000000000000000000540000009000000000000096000000000000000052000000000000000000000000000000000000000000000000000000940000005000000000000056000000000000000092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000040000000000000000000000000000000000000000000000000000000f2000000b600000000000000000000003200000076000000000000000000000000000000e460000000000000000000000000000000e200000066000000000000000000000000000000000000000000000000000024a000000000000000000000000000000022000000a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000034000000000000000000000000000000000000000000000000002c00000000000000c800000000000000ec0000000000000008000000000000003e0000001a000000000000000000000000000000d8fc0000000000000000000000000000000000000000000000000000fe000000da000000000000000000000000000000183c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e0000ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee00000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c300c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1000015000000000000000000000000130000000000d7000000000000000000000300070000000000000000000000000000000000000000000000000000000000c100000000c5000000000000000000110000d5000000000000000000000000d3000000000017000000000000000000000000000000000000000000000000000001000000000500000000000000000000000000c60000000000000000c20000000000000600000000000000000200000000000014000000d000000000000000000000000000000012d60000000000000000000000000000000000000000000000000000d400000010000000000000000000000000000000d216000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000
def xcl : ℕ := 0x70a05100302010807060504030e010c07060509030e0108070a05040d0e010f070a05100d0e01080b0605040302010c070605100d0201080b0605040d0201110b0a05090d0201080b0a05040d0e010c0b0605100d0e01080b060504030e010f0b0a0509030e0108070a05040d02010c0b06050903020108070a0504030201120706051003020108070a0504030e010c070a0509030e0108070605040d0e010f070605100d0e01080b0a05040302010c070a05100d0201080b0a05040d0201110b0605090d0201080b0605040d0e010c0b0a05100d0e01080b0a0504030e010f0b060509030e0108070605040d02010c0b0a0509030201080706050403020100
def xw : ℕ := 0x20a0f020d291e11080a081a0b090d0b05030304120632041011140c1427110112121b110220131512222d1204042c02090b2a04062502020a2020100408210104042f1145211a1305050c0e1029090913231a03162412140d08150d10071404070212020a080e0713130d0f40240c0a030d130309270f12200740200c2840000d0f2b0501010303030b2c030701290125061e1419041b060b0e1008172515020101320115280a171503091b0826080815100e1401072f1006092111072020000809020105095a01020c280a03212d0310085a0011261616010111091c0510000b21160506002a05040229020006280000000a0002052b000000000000000000
def xrp : List ℕ := [0,1,2,3,4,5,6,7,8,12,14,15,16,19,26,32,44,64,128]
def by8 (t x : ℕ) : ℕ := (t >>> (8*x)) % 256
/-- number of a permutation in the group -/
def num (g : Equiv.Perm (Fin 16)) : ℕ := by8 xdec ((g 0).1*256 + (g 1).1*16 + (g 2).1)
def xev : ℕ → Equiv.Perm (Fin 16) := ev (fun _ => 1) xg

theorem xsat : Sat (fun _ => 1) xg xR := by
  exact satB_sound _ _ (by decide +kernel)
theorem xnum : allN 256 (fun x => Nat.beq (num (xev x)) x) = true := by decide +kernel
theorem xinv : allN 256 (fun x => allN 8 fun i =>
    Nat.beq (by8 xcl (mul (comp xR) x (2^i) % 256)) (by8 xcl (mul (comp xR) (2^i) x % 256))) = true := by decide +kernel
theorem xcon : allN 256 (fun x => Nat.beq (mul (comp xR) (by8 xw x) (xrp.getD (by8 xcl x) 0)) (mul (comp xR) x (by8 xw x)) &&
    Nat.blt (by8 xcl x) 19) = true := by decide +kernel
theorem xrep : allN 19 (fun c => Nat.beq (by8 xcl (xrp.getD c 0)) c && Nat.blt (xrp.getD c 0) 256) = true := by decide +kernel

theorem xmul (x y : ℕ) : xev (mul (comp xR) x y) = xev x * xev y := mul_sound one_good _ _ xsat x y
theorem xmod (x : ℕ) : xev x = xev (x % 256) := by
  have := ev_split (one_good (G := Equiv.Perm (Fin 16))) xg x
  rw [mul_one] at this; exact this
theorem xnum' (x : ℕ) : num (xev x) = x % 256 := by
  rw [xmod]; exact beqt (allN_sound _ _ xnum _ (Nat.mod_lt _ (by norm_num)))

def xM : Submonoid (Equiv.Perm (Fin 16)) where
  carrier := Set.range xev
  one_mem' := ⟨0, ev_zero one_good _⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, xmul a b⟩
def xH : Subgroup (Equiv.Perm (Fin 16)) where
  toSubmonoid := xM
  inv_mem' := by
    intro g hg
    have h1 : g⁻¹ = g ^ (orderOf g - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    show g⁻¹ ∈ xM
    rw [h1]; exact xM.pow_mem hg _

theorem xcard : Nat.card xH = 256 := by
  have : Function.Bijective (fun x : Fin 256 => (⟨xev x, x, rfl⟩ : xH)) := by
    constructor
    · intro x y h
      have h1 : xev x = xev y := congrArg Subtype.val h
      have h2 := congrArg num h1
      rw [xnum', xnum', Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at h2
      exact Fin.ext h2
    · rintro ⟨_, x, rfl⟩
      exact ⟨⟨x % 256, Nat.mod_lt _ (by norm_num)⟩, Subtype.ext (xmod x).symm⟩
  rw [← Nat.card_eq_of_bijective _ this]; simp

def xlab (g : Equiv.Perm (Fin 16)) : ℕ := by8 xcl (num g)
theorem xlab_ev (x : ℕ) : xlab (xev x) = by8 xcl (x % 256) := by rw [xlab, xnum']

theorem xlab_gen (i : ℕ) (hi : i < 8) (h : Equiv.Perm (Fin 16)) (hh : h ∈ xH) :
    xlab (h * xev (2^i)) = xlab (xev (2^i) * h) := by
  obtain ⟨x, rfl⟩ := hh
  have := allN_sound _ _ (allN_sound _ _ xinv (x % 256) (Nat.mod_lt _ (by norm_num))) i hi
  rw [xmod x, ← xmul, ← xmul, xlab_ev, xlab_ev]; exact beqt this

theorem xlab_conj (g h : Equiv.Perm (Fin 16)) (hg : g ∈ xH) : ∀ h ∈ xH, xlab (h * g) = xlab (g * h) := by
  let A : Submonoid (Equiv.Perm (Fin 16)) :=
    { carrier := {g | g ∈ xH ∧ ∀ h ∈ xH, xlab (h * g) = xlab (g * h)}
      one_mem' := ⟨xH.one_mem, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨xH.mul_mem ha hb, fun h hh => ?_⟩
        rw [← mul_assoc, hb' _ (xH.mul_mem hh ha), ← mul_assoc, ha' _ (xH.mul_mem hb hh), mul_assoc] }
  obtain ⟨x, rfl⟩ := hg
  refine (ev_mem A xg (fun _ => A.one_mem) ?_ x).2
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have h1 : xev (2^i) = xg[i] := ev_basis one_good xg i hi
  rw [← h1]
  exact ⟨⟨_, rfl⟩, fun h hh => xlab_gen i hi h hh⟩

theorem xclasses : Nat.card (ConjClasses xH) = 19 := by
  have hc : ∀ a b : xH, IsConj a b → xlab a = xlab b := by
    intro a b hab
    obtain ⟨c, rfl⟩ := isConj_iff.1 hab
    have := xlab_conj c 1 c.2 (a * c⁻¹ : xH) (a * c⁻¹).2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right] at this
    rw [this]; simp [mul_assoc]
  let f : ConjClasses xH → Fin 19 := Quotient.lift (fun a : xH => (⟨xlab a, by
    obtain ⟨_, x, rfl⟩ := a
    have := allN_sound _ _ xcon (x % 256) (Nat.mod_lt _ (by norm_num))
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    show xlab (xev x) < 19
    rw [xlab_ev]; exact this.2⟩ : Fin 19)) (fun a b hab => Fin.ext (hc a b hab))
  have hrep : ∀ a : xH, IsConj (⟨xev (xrp.getD (xlab a) 0), _, rfl⟩ : xH) a := by
    rintro ⟨_, x, rfl⟩
    have := allN_sound _ _ xcon (x % 256) (Nat.mod_lt _ (by norm_num))
    simp only [Bool.and_eq_true] at this
    refine isConj_iff.2 ⟨⟨xev (by8 xw (x % 256)), _, rfl⟩, Subtype.ext ?_⟩
    show xev (by8 xw (x % 256)) * xev (xrp.getD (xlab (xev x)) 0) * (xev (by8 xw (x % 256)))⁻¹ = xev x
    rw [mul_inv_eq_iff_eq_mul, xlab_ev, ← xmul, beqt this.1, xmul, ← xmod]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h
      have h1 : xlab a = xlab b := congrArg Fin.val h
      have h2 := hrep a; rw [show (⟨xev (xrp.getD (xlab a) 0), _, rfl⟩ : xH) = ⟨xev (xrp.getD (xlab b) 0), _, rfl⟩ from Subtype.ext (by rw [h1])] at h2
      exact Quotient.sound (h2.symm.trans (hrep b))
    · intro c
      refine ⟨ConjClasses.mk ⟨xev (xrp.getD c 0), _, rfl⟩, Fin.ext ?_⟩
      have := allN_sound _ _ xrep c c.2
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      show xlab (xev (xrp.getD c 0)) = c
      rw [xlab_ev, Nat.mod_eq_of_lt this.2]; exact beqt this.1
  rw [Nat.card_eq_of_bijective f hf]; simp
theorem lst0 (G : Type) [Group G] [Finite G] (h : Nat.card G = 2^0) (_ : Nat.card (ConjClasses G) ≤ 11 + 0) :
    Lst G (cs0.map Cert.R) := by
  haveI : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
  exact ⟨[], by simp [cs0], [], one_good, trivial, fun g => ⟨0, Subsingleton.elim _ _⟩⟩
theorem e0 : nx0 = cs1.map Cert.R := by rfl
theorem e1 : nx1 = cs2.map Cert.R := by rfl
theorem e2 : nx2 = cs3.map Cert.R := by rfl
theorem e3 : nx3 = cs4.map Cert.R := by rfl
theorem e4 : nx4 = cs5.map Cert.R := by rfl
theorem e5 : nx5 = cs6.map Cert.R := by rfl
theorem e6 : nx6 = cs7.map Cert.R := by rfl
theorem e7 : nx7 = cs8.map Cert.R := by rfl

/-- a group of order 512 has at least 21 conjugacy classes -/
theorem order512 (G : Type) [Group G] [Finite G] (h : Nat.card G = 2^9) : ¬ Nat.card (ConjClasses G) ≤ 20 := by
  intro hc
  have s1 := descend ok0 lst0
  rw [e0] at s1
  have s2 := descend ok1 s1
  rw [e1] at s2
  have s3 := descend ok2 s2
  rw [e2] at s3
  have s4 := descend ok3 s3
  rw [e3] at s4
  have s5 := descend ok4 s4
  rw [e4] at s5
  have s6 := descend ok5 s5
  rw [e5] at s6
  have s7 := descend ok6 s6
  rw [e6] at s7
  have s8 := descend ok7 s7
  rw [e7] at s8
  obtain ⟨R, hR, _⟩ := descend ok8 s8 G h hc
  exact absurd hR (by simp [nx8])
end OMA.TwoGrp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3589121.main) := by
  intro h
  have fx : Fintype OMA.TwoGrp.xH := Fintype.ofFinite _
  obtain ⟨G, i1, i2, h1, h2⟩ := h 2 4 19 Nat.prime_two
    ⟨OMA.TwoGrp.xH, inferInstance, fx, by
      rw [← Nat.card_eq_fintype_card, OMA.TwoGrp.xcard]; norm_num, OMA.TwoGrp.xclasses⟩ (by norm_num)
  refine OMA.TwoGrp.order512 G ?_ ?_
  · rw [Nat.card_eq_fintype_card, h1]
  · rw [h2]
