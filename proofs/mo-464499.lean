import OMAStatements.S_mo_464499

-- Credit: @agi2029

/-!
Proof for mo-464499. Write `C n` for the set `x^n * y = z * (z - 1)` in `ℂ⁴`, with `w` free.
`A` is the diagonal action on `C 1` with weights `1, -1, 0` on `x, y, z` and weight `1` on `w`.
`B` is the same kind of action on `C 2` (weight `-2` on `y`), carried over to `C 1` by an
explicit polynomial isomorphism `C 1 ≃ C 2` (`fromOne`, `fromTwo`).
* Not conjugate: on `C 2` the point `(0, 1, 0, 1)` has a stabilizer of order two, while on
  `C 1` every nontrivial stabilizer contains a whole copy of `ℂˣ`. This rules out a conjugacy
  even by an arbitrary bijection of points.
* Maximal: a polynomial automorphism that commutes with the action and fixes its two fixed
  points `(0, 0, 0, 0)` and `(0, 0, 1, 0)` is itself an element of the action (compare along
  the section `(1, z(z - 1), z, 1)`, then use density of `x * w ≠ 0`). Every element of a
  connected commutative extension fixes those points, so the map `i` is onto; but the 3-torus
  has eight elements whose square is one, and the 2-torus only four.
-/

namespace OMA.S_mo_464499

def fromOne (p : Ambient) : Ambient :=
  let (x, y, z, t) := p
  let a := -(2 * z - 1) * y + x * t
  (x, -4 * y ^ 2 + (2 * z - 1) * t + a ^ 2, z + x * a, -a)

def fromTwo (p : Ambient) : Ambient :=
  let (x, v, u, s) := p
  (x, x * v + (2 * u - 1) * s + x * s ^ 2, u + x * s,
    (2 * u - 1) * (v + 3 * s ^ 2) + 2 * x * s * (3 * v + s ^ 2))

theorem fromOne_mem (p : Ambient) (h : F 1 p) : F 2 (fromOne p) := by
  rcases p with ⟨x, y, z, t⟩
  dsimp [F, fromOne] at h ⊢
  rw [pow_one] at h
  linear_combination (1 - 4 * x * y) * h

theorem fromTwo_mem (p : Ambient) (h : F 2 p) : F 1 (fromTwo p) := by
  rcases p with ⟨x, v, u, s⟩
  dsimp [F, fromTwo] at h ⊢
  rw [pow_one]
  linear_combination h

theorem fromTwo_fromOne (p : Ambient) (h : F 1 p) : fromTwo (fromOne p) = p := by
  rcases p with ⟨x, y, z, t⟩
  dsimp [F, fromOne, fromTwo] at h ⊢
  rw [pow_one] at h
  refine Prod.ext rfl ?_
  apply Prod.ext
  · dsimp
    linear_combination -4 * y * h
  · apply Prod.ext
    · dsimp
      ring
    · dsimp
      linear_combination 4 * (4 * t * x * y - t - 8 * y ^ 2 * z + 4 * y ^ 2) * h

theorem fromOne_fromTwo (p : Ambient) (h : F 2 p) : fromOne (fromTwo p) = p := by
  rcases p with ⟨x, v, u, s⟩
  dsimp [F, fromOne, fromTwo] at h ⊢
  refine Prod.ext rfl ?_
  apply Prod.ext
  · dsimp
    linear_combination 4 * (-4 * s ^ 2 * u ^ 2 + 4 * s ^ 2 * u + 4 * s ^ 2 * v * x ^ 2 -
      s ^ 2 - v) * h
  · apply Prod.ext
    · dsimp
      linear_combination 4 * x * s * h
    · dsimp
      linear_combination -4 * s * h

noncomputable def cylinderEquiv : Cylinder 1 ≃ Cylinder 2 where
  toFun p := ⟨fromOne p.1, fromOne_mem _ p.2⟩
  invFun p := ⟨fromTwo p.1, fromTwo_mem _ p.2⟩
  left_inv p := Subtype.ext (fromTwo_fromOne _ p.2)
  right_inv p := Subtype.ext (fromOne_fromTwo _ p.2)

def act (n : ℕ) (t : Torus) (p : Ambient) : Ambient :=
  ((t.1 : ℂ) * p.1, (↑(t.1⁻¹) : ℂ) ^ n * p.2.1, p.2.2.1, (t.2 : ℂ) * p.2.2.2)

theorem act_mem {n : ℕ} (t : Torus) (p : Ambient) (hp : F n p) : F n (act n t p) := by
  change ((t.1 : ℂ) * p.1) ^ n * ((↑(t.1⁻¹) : ℂ) ^ n * p.2.1) = _
  rw [mul_pow, mul_mul_mul_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  exact hp

def fixes (n : ℕ) (t : Torus) (p : Ambient) : Prop := act n t p = p

theorem fixes_iff (n : ℕ) (t : Torus) (p : Ambient) :
    fixes n t p ↔
      (p.1 = 0 ∨ t.1 = 1) ∧ (p.2.1 = 0 ∨ t.1 ^ n = 1) ∧
      (p.2.2.2 = 0 ∨ t.2 = 1) := by
  have test (u : ℂˣ) (z : ℂ) :
      (u : ℂ) * z = z ↔ z = 0 ∨ u = 1 := by
    constructor
    · intro h
      by_cases hz : z = 0
      · exact Or.inl hz
      · exact Or.inr (Units.ext (mul_right_cancel₀ hz (by simpa only [Units.val_one, one_mul] using h)))
    · rintro (rfl | rfl) <;> simp
  rcases p with ⟨x, y, z, w⟩
  unfold fixes act
  simp only [Prod.mk.injEq, true_and, ← Units.val_pow_eq_pow_val, test, inv_pow, inv_eq_one]

def action (n : ℕ) (t : Torus) (p : Cylinder n) : Cylinder n :=
  ⟨act n t p.1, act_mem t p.1 p.2⟩

theorem action_faithful (n : ℕ) (t s : Torus)
    (h : ∀ p : Cylinder n, action n t p = action n s p) : t = s := by
  let p : Cylinder n := ⟨(1, 0, 0, 1), by simp [F]⟩
  have he := congrArg Subtype.val (h p)
  apply Prod.ext
  · apply Units.ext
    simpa [action, act, p] using congrArg Prod.fst he
  · apply Units.ext
    simpa [action, act, p] using congrArg (fun z : Ambient => z.2.2.2) he

def exceptional (n : ℕ) (p : Ambient) : Prop :=
  (∃ t : Torus, t ≠ 1 ∧ fixes n t p) ∧ ∀ t : Torus, fixes n t p → t ^ 2 = 1

theorem has_exceptional_two : ∃ p : Cylinder 2, exceptional 2 p.1 := by
  refine ⟨⟨(0, 1, 0, 1), by simp [F]⟩, ?_, ?_⟩
  · refine ⟨(-1, 1), ?_, ?_⟩
    · intro he
      have ha := congrArg (fun t : Torus => (t.1 : ℂ)) he
      norm_num at ha
    · simp [fixes_iff]
  · rintro ⟨a, b⟩ ht
    have hab : a ^ 2 = 1 ∧ b = 1 := by simpa [fixes_iff] using ht
    exact Prod.ext hab.1 (by simp [hab.2])

theorem no_exceptional_one (p : Ambient) : ¬ exceptional 1 p := by
  rintro ⟨⟨t, hne, ht⟩, hall⟩
  let u := Units.mk0 (2 : ℂ) (by norm_num)
  have hsq : u ^ 2 ≠ 1 := by
    intro he
    have he' := congrArg (fun t : ℂˣ => (t : ℂ)) he
    norm_num [u, Units.val_pow_eq_pow_val] at he'
  rw [fixes_iff, pow_one] at ht
  by_cases ha : t.1 = 1
  · have hb : t.2 ≠ 1 := fun hb => hne (Prod.ext ha hb)
    have hw := ht.2.2.resolve_right hb
    have hh := hall (1, u) ((fixes_iff 1 (1, u) p).mpr (by simp [hw]))
    exact hsq (congrArg Prod.snd hh)
  · have hx := ht.1.resolve_right ha
    have hy := ht.2.1.resolve_right ha
    have hh := hall (u, 1) ((fixes_iff 1 (u, 1) p).mpr (by simp [hx, hy]))
    exact hsq (congrArg Prod.fst hh)

/-- There is no conjugacy, even by an arbitrary point bijection. -/
theorem actions_not_conjugate (e : Cylinder 1 ≃ Cylinder 2) (r : Torus ≃* Torus)
    (h : ∀ (t : Torus) (p : Cylinder 1), e (action 1 t p) = action 2 (r t) (e p)) :
    False := by
  obtain ⟨q, hq⟩ := has_exceptional_two
  let p := e.symm q
  have hep : e p = q := e.apply_symm_apply _
  have hfix (t : Torus) : fixes 1 t p.1 ↔ fixes 2 (r t) q.1 := by
    change (action 1 t p).1 = p.1 ↔ (action 2 (r t) q).1 = q.1
    rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← hep, ← h]
    exact e.injective.eq_iff.symm
  apply no_exceptional_one p.1
  constructor
  · obtain ⟨t, ht, htf⟩ := hq.1
    refine ⟨r.symm t, ?_, (hfix _).mpr (by simpa using htf)⟩
    intro he
    apply ht
    simpa using congrArg r he
  · intro t ht
    apply r.injective
    simpa only [map_pow, map_one] using hq.2 _ ((hfix _).mp ht)

def sectionPoint (n : ℕ) (z : ℂ) : Cylinder n :=
  ⟨(1, z * (z - 1), z, 1), by simp [F]⟩

theorem action_one (n : ℕ) (p : Cylinder n) : action n 1 p = p := by
  apply Subtype.ext
  rcases p with ⟨⟨x, y, z, w⟩, hp⟩
  simp [action, act]

theorem action_mul (n : ℕ) (a b : Torus) (p : Cylinder n) :
    action n (a * b) p = action n a (action n b p) := by
  apply Subtype.ext
  simp [action, act, mul_pow, mul_left_comm, mul_assoc]

theorem fixed_coordinates {n : ℕ} (hn : 0 < n) (p : Cylinder n)
    (h : ∀ t : Torus, action n t p = p) :
    p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ p.1.2.2.2 = 0 ∧
      (p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1) := by
  let two := Units.mk0 (2 : ℂ) (by norm_num)
  have htwo : two ^ n ≠ 1 := by
    intro he
    have hc := congrArg (fun u : ℂˣ => (u : ℂ)) he
    change (↑(two ^ n) : ℂ) = 1 at hc
    rw [Units.val_pow_eq_pow_val] at hc
    change (2 : ℂ) ^ n = 1 at hc
    have hr : (2 : ℝ) ^ n = 1 := by exact_mod_cast hc
    exact (ne_of_gt (one_lt_pow₀ (by norm_num) hn.ne')) hr
  have ht1 : two ≠ 1 := by
    intro he
    exact htwo (by simp [he])
  have getFix (t : Torus) : fixes n t p.1 := congrArg Subtype.val (h t)
  have ha := (fixes_iff _ _ _).mp (getFix (two, two))
  have hx : p.1.1 = 0 := ha.1.resolve_right ht1
  have hy : p.1.2.1 = 0 := ha.2.1.resolve_right htwo
  have hw : p.1.2.2.2 = 0 := ha.2.2.resolve_right ht1
  have hp := p.2
  change p.1.1 ^ n * p.1.2.1 = p.1.2.2.1 * (p.1.2.2.1 - 1) at hp
  rw [hy, mul_zero] at hp
  exact ⟨hx, hy, hw, (mul_eq_zero.mp hp.symm).imp id sub_eq_zero.mp⟩

theorem on_section_orbit {n : ℕ} (p : Cylinder n) (hx : p.1.1 ≠ 0) (hw : p.1.2.2.2 ≠ 0) :
    action n (Units.mk0 p.1.1 hx, Units.mk0 p.1.2.2.2 hw) (sectionPoint n p.1.2.2.1) = p := by
  apply Subtype.ext
  rcases p with ⟨⟨x, y, z, w⟩, hp⟩
  refine Prod.ext (mul_one x) (Prod.ext ?_ (Prod.ext rfl (mul_one w)))
  change (x⁻¹) ^ n * (z * (z - 1)) = y
  change x ^ n * y = z * (z - 1) at hp
  rw [← hp, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_mul]

theorem cylinder_dense {n : ℕ} (hn : 0 < n) :
    Dense {p : Cylinder n | p.1.1 ≠ 0 ∧ p.1.2.2.2 ≠ 0} := by
  let good : Set (Cylinder n) := {p | p.1.1 ≠ 0 ∧ p.1.2.2.2 ≠ 0}
  have close (f : ℂ → Cylinder n) (hf : Continuous f)
      (hm : ∀ t : ℂ, t ≠ 0 → f t ∈ good) : f 0 ∈ closure good := by
    have hd : Dense {t : ℂ | t ≠ 0} := by
      change Dense ({0}ᶜ : Set ℂ)
      exact dense_compl_singleton 0
    apply closure_mono _ (mem_closure_image hf.continuousAt (hd 0))
    rintro _ ⟨t, ht, rfl⟩
    exact hm t ht
  rintro ⟨⟨x, y, z, w⟩, h⟩
  have hp : x ^ n * y = z * (z - 1) := h
  let W := if w = 0 then (fun t : ℂ => t) else fun _ => w
  have hW : Continuous W := by
    by_cases hw : w = 0
    · rw [show W = id by simp only [W, if_pos hw]; rfl]
      exact continuous_id
    · simpa [W, hw] using (continuous_const : Continuous (fun _ : ℂ => w))
  have hW0 : W 0 = w := by by_cases hw : w = 0 <;> simp [W, hw]
  have hWne (t : ℂ) (ht : t ≠ 0) : W t ≠ 0 := by
    by_cases hw : w = 0 <;> simp [W, hw, ht]
  by_cases hx : x = 0
  · have hz : z * (z - 1) = 0 := by rw [← hp, hx, zero_pow hn.ne', zero_mul]
    let u := (2 * z - 1) * y
    have hu : (2 * z - 1) * u = y := by
      dsimp [u]
      linear_combination 4 * y * hz
    let f (t : ℂ) : Cylinder n :=
      ⟨(t, y + t ^ n * u ^ 2, z + t ^ n * u, W t), by
        change t ^ n * (y + t ^ n * u ^ 2) =
          (z + t ^ n * u) * (z + t ^ n * u - 1)
        linear_combination -hz - t ^ n * hu⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      change Continuous (fun t : ℂ => (t, y + t ^ n * u ^ 2, z + t ^ n * u, W t))
      fun_prop
    have he : f 0 = ⟨(x, y, z, w), h⟩ := by
      apply Subtype.ext
      simp [f, hx, zero_pow hn.ne', hW0]
    rw [← he]
    exact close f hf (fun t ht => ⟨ht, hWne t ht⟩)
  · let f (t : ℂ) : Cylinder n := ⟨(x, y, z, W t), h⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      change Continuous (fun t : ℂ => (x, y, z, W t))
      fun_prop
    have he : f 0 = ⟨(x, y, z, w), h⟩ := Subtype.ext (by simp [f, hW0])
    rw [← he]
    exact close f hf (fun t ht => ⟨hx, hWne t ht⟩)

theorem coords_cont : Continuous coords := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [coords] <;> fun_prop

theorem poly_coords_cont {n m : ℕ} {f : Cylinder n → Cylinder m}
    (hf : PolyMap f) (i : Fin 4) : Continuous (fun p => coords (f p).1 i) := by
  obtain ⟨P, hP⟩ := hf
  simp_rw [hP]
  have hc : Continuous (fun v : Fin 4 → ℂ => MvPolynomial.eval v (P i)) := by
    continuity
  exact hc.comp (coords_cont.comp continuous_subtype_val)

open Polynomial in
noncomputable def restrictSection (P : Poly4) : ℂ[X] :=
  MvPolynomial.eval₂Hom C ![1, X * (X - 1), X, 1] P

theorem restrictSection_eval (n : ℕ) (P : Poly4) (z : ℂ) :
    (restrictSection P).eval z = MvPolynomial.eval (coords (sectionPoint n z).1) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [restrictSection]
  | add p q hp hq => simp [restrictSection] at hp hq ⊢; simp [hp, hq]
  | mul_X p i hp =>
    simp [restrictSection] at hp ⊢
    rw [hp]
    congr 1
    fin_cases i <;> simp [coords, sectionPoint]

open Polynomial in
theorem equivariant_coords {n : ℕ} (hn : 0 < n) (f : Cylinder n → Cylinder n)
    (hf : PolyMap f) (hc : ∀ t p, f (action n t p) = action n t (f p)) :
    ∃ a c d : ℂ[X], ∀ p,
      (f p).1.1 = p.1.1 * a.eval p.1.2.2.1 ∧
      (f p).1.2.2.1 = c.eval p.1.2.2.1 ∧
      (f p).1.2.2.2 = p.1.2.2.2 * d.eval p.1.2.2.1 := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨restrictSection (P 0), restrictSection (P 2), restrictSection (P 3), ?_⟩
  have good (p : Cylinder n) (hx : p.1.1 ≠ 0) (hw : p.1.2.2.2 ≠ 0) :
      (f p).1.1 = p.1.1 * (restrictSection (P 0)).eval p.1.2.2.1 ∧
      (f p).1.2.2.1 = (restrictSection (P 2)).eval p.1.2.2.1 ∧
      (f p).1.2.2.2 = p.1.2.2.2 * (restrictSection (P 3)).eval p.1.2.2.1 := by
    let s := sectionPoint n p.1.2.2.1
    let t : Torus := (Units.mk0 p.1.1 hx, Units.mk0 p.1.2.2.2 hw)
    have h := hc t s
    rw [on_section_orbit p hx hw] at h
    rw [restrictSection_eval n (P 0), ← hP _ (0 : Fin 4),
      restrictSection_eval n (P 2), ← hP _ (2 : Fin 4),
      restrictSection_eval n (P 3), ← hP _ (3 : Fin 4)]
    exact ⟨congrArg (fun q : Cylinder n => q.1.1) h,
      (congrArg (fun q : Cylinder n => q.1.2.2.1) h :
        (f p).1.2.2.1 = (action n t (f s)).1.2.2.1),
      congrArg (fun q : Cylinder n => q.1.2.2.2) h⟩
  have hl (i : Fin 4) := poly_coords_cont (show PolyMap f from ⟨P, hP⟩) i
  have ha : Continuous (fun p : Cylinder n => (f p).1.1) := hl 0
  have hb : Continuous (fun p : Cylinder n => (f p).1.2.2.1) := hl 2
  have hd : Continuous (fun p : Cylinder n => (f p).1.2.2.2) := hl 3
  have hz : Continuous (fun p : Cylinder n => p.1.2.2.1) := by fun_prop
  refine (cylinder_dense hn).induction (fun p hp => good p hp.1 hp.2) ?_
  exact (isClosed_eq ha ((by fun_prop : Continuous (fun p : Cylinder n => p.1.1)).mul
    ((restrictSection (P 0)).continuous.comp hz))).inter
    ((isClosed_eq hb ((restrictSection (P 2)).continuous.comp hz)).inter
    (isClosed_eq hd ((by fun_prop : Continuous (fun p : Cylinder n => p.1.2.2.2)).mul
    ((restrictSection (P 3)).continuous.comp hz))))

def pole (n : ℕ) (z : ℂ) (hz : z = 0 ∨ z = 1) : Cylinder n :=
  ⟨(0, 0, z, 0), by rcases hz with h | h <;> simp [F, h]⟩

theorem pole_fixed (n : ℕ) (z : ℂ) (hz : z = 0 ∨ z = 1) (t : Torus) :
    action n t (pole n z hz) = pole n z hz :=
  Subtype.ext ((fixes_iff _ _ _).mpr (by simp [pole]))

open Polynomial in
theorem centralizer_fixes_poles {n : ℕ} (hn : 0 < n) (f : Cylinder n ≃ Cylinder n)
    (hf : PolyMap f) (hi : PolyMap f.symm)
    (hc : ∀ t p, f (action n t p) = action n t (f p))
    (h0 : f (pole n 0 (Or.inl rfl)) = pole n 0 (Or.inl rfl))
    (h1 : f (pole n 1 (Or.inr rfl)) = pole n 1 (Or.inr rfl)) :
    ∃ t : Torus, ∀ p : Cylinder n, f p = action n t p := by
  have hci (t : Torus) (p : Cylinder n) :
      f.symm (action n t p) = action n t (f.symm p) := by
    apply f.injective
    simp [hc]
  obtain ⟨a, c, d, h⟩ := equivariant_coords hn f hf hc
  obtain ⟨a', c', d', h'⟩ := equivariant_coords hn f.symm hi hci
  have hl (z : ℂ) := h (f.symm (sectionPoint n z))
  have hr (z : ℂ) := h' (sectionPoint n z)
  have hccomp : c.comp c' = X := by
    apply Polynomial.funext
    intro z
    have he := (hl z).2.1
    rw [f.apply_symm_apply, (hr z).2.1] at he
    simpa [eval_comp, sectionPoint] using he.symm
  have hdegree : c.natDegree ≤ 1 := by
    have he := congrArg natDegree hccomp
    rw [natDegree_comp, natDegree_X] at he
    have hp : 0 < c'.natDegree := by
      by_contra! hle
      simp [Nat.eq_zero_of_le_zero hle] at he
    exact (Nat.le_mul_of_pos_right _ hp).trans he.le
  have hz0 : c.eval 0 = 0 := by
    have hp := (h (pole n 0 (Or.inl rfl))).2.1
    rw [h0] at hp
    exact hp.symm
  have hz1 : c.eval 1 = 1 := by
    have hp := (h (pole n 1 (Or.inr rfl))).2.1
    rw [h1] at hp
    exact hp.symm
  have hec : c = X := by
    obtain ⟨u, v, hc'⟩ := exists_eq_X_add_C_of_natDegree_le_one hdegree
    rw [hc'] at hz0 hz1
    simp at hz0
    simp [hz0] at hz1
    simp [hc', hz0, hz1]
  have hec' : c' = X := by simpa [hec] using hccomp
  have ha : a' * a = 1 := by
    apply Polynomial.funext
    intro z
    have he := (hl z).1
    rw [f.apply_symm_apply, (hr z).1, (hr z).2.1, hec'] at he
    simpa [sectionPoint] using he.symm
  have hd : d' * d = 1 := by
    apply Polynomial.funext
    intro z
    have he := (hl z).2.2
    rw [f.apply_symm_apply, (hr z).2.2, (hr z).2.1, hec'] at he
    simpa [sectionPoint] using he.symm
  have constant_factor (p q : ℂ[X]) (hp : q * p = 1) :
      ∃ (u : ℂ) (hu : u ≠ 0), p = C u := by
    have hq : q ≠ 0 := by intro hz; simp [hz] at hp
    have hp0 : p ≠ 0 := by intro hz; simp [hz] at hp
    have he := congrArg natDegree hp
    rw [natDegree_mul hq hp0, natDegree_one] at he
    have hcp := eq_C_of_natDegree_eq_zero (Nat.add_eq_zero_iff.mp he).2
    refine ⟨p.coeff 0, ?_, hcp⟩
    intro hzero
    rw [hzero, C_0] at hcp
    exact hp0 hcp
  obtain ⟨u, hu, hau⟩ := constant_factor _ _ ha
  obtain ⟨v, hv, hdv⟩ := constant_factor _ _ hd
  let t : Torus := (Units.mk0 u hu, Units.mk0 v hv)
  refine ⟨t, ?_⟩
  have hcoord (p : Cylinder n) :
      (f p).1.1 = p.1.1 * u ∧ (f p).1.2.2.1 = p.1.2.2.1 ∧
        (f p).1.2.2.2 = p.1.2.2.2 * v := by
    simpa [hau, hec, hdv] using h p
  have good (p : Cylinder n) (hp : p.1.1 ≠ 0 ∧ p.1.2.2.2 ≠ 0) :
      (f p).1.2.1 = (action n t p).1.2.1 := by
    have hF : (f p).1.1 ^ n * (f p).1.2.1 = (f p).1.2.2.1 * ((f p).1.2.2.1 - 1) := (f p).2
    have hT : (action n t p).1.1 ^ n * (action n t p).1.2.1 =
        p.1.2.2.1 * (p.1.2.2.1 - 1) := (action n t p).2
    rw [(hcoord p).1, (hcoord p).2.1] at hF
    change (u * p.1.1) ^ n * (action n t p).1.2.1 = _ at hT
    rw [mul_comm u] at hT
    exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero hp.1 hu)) (hF.trans hT.symm)
  have hclosed : IsClosed {p : Cylinder n | (f p).1.2.1 = (action n t p).1.2.1} := by
    have hf' : Continuous (fun p : Cylinder n => (f p).1.2.1) := poly_coords_cont hf 1
    apply isClosed_eq hf'
    change Continuous (fun p : Cylinder n => (↑(t.1⁻¹) : ℂ) ^ n * p.1.2.1)
    fun_prop
  intro p
  apply Subtype.ext
  exact Prod.ext (by simpa [action, act, t, mul_comm] using (hcoord p).1)
    (Prod.ext ((cylinder_dense hn).induction good hclosed p)
      (Prod.ext (hcoord p).2.1 (by simpa [action, act, t, mul_comm] using (hcoord p).2.2)))

theorem max_of_preconnected {n : ℕ} (hn : 0 < n) {S : Type} [CommGroup S]
    [TopologicalSpace S] [PreconnectedSpace S] (i : Torus →* S)
    (A : S →* Equiv.Perm (Cylinder n))
    (hA : Function.Injective A)
    (hpoly : ∀ s, PolyMap (A s))
    (horbit : ∀ p : Cylinder n, Continuous (fun s => A s p))
    (hext : ∀ t p, A (i t) p = action n t p) :
    Function.Surjective i := by
  have commute (s : S) (t : Torus) (p : Cylinder n) :
      A s (action n t p) = action n t (A s p) := by
    rw [← hext, ← hext]
    change (A s * A (i t)) p = (A (i t) * A s) p
    rw [← map_mul, ← map_mul, mul_comm s]
  have poles (s : S) (z : ℂ) (hz : z = 0 ∨ z = 1) :
      A s (pole n z hz) = pole n z hz := by
    let p := pole n z hz
    have hfixed (u : S) : ∀ t, action n t (A u p) = A u p := by
      intro t
      rw [← commute, pole_fixed]
    have hxyz (u : S) := fixed_coordinates hn (A u p) (hfixed u)
    let f (u : S) : ℂ := (A u p).1.2.2.1
    have hproj : Continuous (fun q : Cylinder n => q.1.2.2.1) := by fun_prop
    have hcont : Continuous f := hproj.comp (horbit p)
    have hrange : Set.range f ⊆ ({0, 1} : Set ℂ) := by
      rintro _ ⟨u, rfl⟩
      exact (hxyz u).2.2.2
    have hf' : IsPreconnected (Set.range f) := isPreconnected_range hcont
    have hs : (Set.range f).Subsingleton :=
      hf'.isDiscrete_iff_subsingleton.mp (((Set.finite_singleton (1 : ℂ)).insert 0).subset hrange).isDiscrete
    have hz' : f s = z := by
      have hh := hs (Set.mem_range_self s) (Set.mem_range_self (1 : S))
      simpa [f, p, pole] using hh
    exact Subtype.ext (Prod.ext (hxyz s).1 (Prod.ext (hxyz s).2.1
      (Prod.ext hz' (hxyz s).2.2.1)))
  intro s
  have hi : (A s).symm = A s⁻¹ := (map_inv A s).symm
  obtain ⟨t, ht⟩ := centralizer_fixes_poles hn (A s) (hpoly s) (hi.symm ▸ hpoly s⁻¹)
    (commute s) (poles s 0 (Or.inl rfl)) (poles s 1 (Or.inr rfl))
  refine ⟨t, hA ?_⟩
  apply Equiv.ext
  intro p
  exact (hext t p).trans (ht p).symm

def bitUnit (b : Bool) : ℂˣ := if b then -1 else 1

theorem bitUnit_injective : Function.Injective bitUnit := by
  intro b c h
  have he := congrArg (fun u : ℂˣ => (u : ℂ)) h
  cases b <;> cases c <;> first | rfl | norm_num [bitUnit] at he

theorem bitUnit_sq (b : Bool) : bitUnit b ^ 2 = 1 := by cases b <;> simp [bitUnit]

theorem sq_units_encode {u : ℂˣ} (hu : u ^ 2 = 1) :
    bitUnit (if u = 1 then false else true) = u := by
  classical
  have hu' : u = 1 ∨ u = -1 := Units.sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hu)
  by_cases h : u = 1
  · simp [bitUnit, h]
  · simp [bitUnit, hu'.resolve_left h]

theorem no_torus_three_embedding (j : LargerTorus →* Torus) (hj : Function.Injective j) : False := by
  classical
  let encode (s : Bool × Bool × Bool) : LargerTorus :=
    (bitUnit s.1, bitUnit s.2.1, bitUnit s.2.2)
  have he : Function.Injective encode := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    exact Prod.ext (bitUnit_injective (congrArg Prod.fst h))
      (Prod.ext (bitUnit_injective (congrArg (fun a : LargerTorus => a.2.1) h))
        (bitUnit_injective (congrArg (fun a : LargerTorus => a.2.2) h)))
  let f (s : Bool × Bool × Bool) : Bool × Bool :=
    (if (j (encode s)).1 = 1 then false else true, if (j (encode s)).2 = 1 then false else true)
  have hseq (s : Bool × Bool × Bool) : j (encode s) ^ 2 = 1 := by
    rw [← map_pow]
    have hs : encode s ^ 2 = 1 :=
      Prod.ext (bitUnit_sq s.1) (Prod.ext (bitUnit_sq s.2.1) (bitUnit_sq s.2.2))
    rw [hs, map_one]
  have hdec (s : Bool × Bool × Bool) :
      (bitUnit (f s).1, bitUnit (f s).2) = j (encode s) :=
    Prod.ext (sq_units_encode (congrArg Prod.fst (hseq s)))
      (sq_units_encode (congrArg Prod.snd (hseq s)))
  have hf : Function.Injective f := by
    intro s t h
    apply he
    apply hj
    rw [← hdec s, ← hdec t, h]
  have hcard := Fintype.card_le_of_injective f hf
  norm_num [Fintype.card_prod] at hcard

theorem no_rank_three_extension {n : ℕ} (hn : 0 < n)
    (i : Torus →* LargerTorus) (hi : Function.Injective i)
    (A : LargerTorus →* Equiv.Perm (Cylinder n)) (hA : Function.Injective A)
    (hpoly : ∀ s, PolyMap (A s))
    (horbit : ∀ p : Cylinder n, Continuous (fun s => A s p))
    (hext : ∀ t p, A (i t) p = action n t p) : False := by
  have hs : Function.Surjective i := max_of_preconnected hn i A hA hpoly horbit hext
  let e := MulEquiv.ofBijective i ⟨hi, hs⟩
  exact no_torus_three_embedding e.symm.toMonoidHom e.symm.injective

theorem PolyMap.comp {n m k : ℕ} {f : Cylinder m → Cylinder k} {g : Cylinder n → Cylinder m}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (f ∘ g) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  refine ⟨fun i => MvPolynomial.bind₁ Q (P i), fun p i => ?_⟩
  rw [Function.comp_apply, hP]
  change MvPolynomial.aeval (coords (g p).1) (P i) =
    MvPolynomial.aeval (coords p.1) (MvPolynomial.bind₁ Q (P i))
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext j
  exact hQ p j

theorem poly_cont {n m : ℕ} {f : Cylinder n → Cylinder m} (hf : PolyMap f) :
    Continuous f := by
  apply Continuous.subtype_mk
  exact (poly_coords_cont hf 0).prodMk ((poly_coords_cont hf 1).prodMk
    ((poly_coords_cont hf 2).prodMk (poly_coords_cont hf 3)))

open MvPolynomial in
theorem cylinderEquiv_poly : PolyMap cylinderEquiv := by
  let x : Poly4 := X 0
  let y : Poly4 := X 1
  let z : Poly4 := X 2
  let w : Poly4 := X 3
  let a := -(2 * z - 1) * y + x * w
  refine ⟨![x, -4 * y ^ 2 + (2 * z - 1) * w + a ^ 2, z + x * a, -a], ?_⟩
  intro p i
  fin_cases i <;> simp [cylinderEquiv, fromOne, coords, x, y, z, w, a]

open MvPolynomial in
theorem cylinderEquiv_symm_poly : PolyMap cylinderEquiv.symm := by
  let x : Poly4 := X 0
  let v : Poly4 := X 1
  let u : Poly4 := X 2
  let s : Poly4 := X 3
  refine ⟨![x, x * v + (2 * u - 1) * s + x * s ^ 2, u + x * s,
    (2 * u - 1) * (v + 3 * s ^ 2) + 2 * x * s * (3 * v + s ^ 2)], ?_⟩
  intro p i
  fin_cases i <;> simp [cylinderEquiv, fromTwo, coords, x, v, u, s]

def actionHom (n : ℕ) : Torus →* Equiv.Perm (Cylinder n) where
  toFun t :=
    { toFun := action n t
      invFun := action n t⁻¹
      left_inv := fun p => by rw [← action_mul, inv_mul_cancel, action_one]
      right_inv := fun p => by rw [← action_mul, mul_inv_cancel, action_one] }
  map_one' := Equiv.ext (action_one n)
  map_mul' t s := Equiv.ext (action_mul n t s)

def conjHom {n m : ℕ} (e : Cylinder n ≃ Cylinder m) :
    Equiv.Perm (Cylinder n) →* Equiv.Perm (Cylinder m) where
  toFun := e.permCongr
  map_one' := Equiv.ext (fun p => e.apply_symm_apply p)
  map_mul' a b := Equiv.ext (fun p => by
    change e (a (b (e.symm p))) = e (a (e.symm (e (b (e.symm p)))))
    rw [e.symm_apply_apply])

theorem conj_apply {n m : ℕ} (e : Cylinder n ≃ Cylinder m) (g : Equiv.Perm (Cylinder n))
    (p : Cylinder m) : conjHom e g p = e (g (e.symm p)) := rfl

theorem conj_injective {n m : ℕ} (e : Cylinder n ≃ Cylinder m) :
    Function.Injective (conjHom e) :=
  e.permCongr.injective

open MvPolynomial in
theorem PolynomialFamily.polyMap {G I : Type} {n m : ℕ}
    {ι : G → I → ℂ} {A : G → Cylinder n → Cylinder m}
    (h : PolynomialFamily ι A) (t : G) : PolyMap (A t) := by
  obtain ⟨P, hP⟩ := h
  let Q : I ⊕ Fin 4 → Poly4 := Sum.elim (fun i => C (ι t i)) X
  refine ⟨fun i => bind₁ Q (P i), fun p i => ?_⟩
  rw [hP]
  change aeval (Sum.elim (ι t) (coords p.1)) (P i) = aeval (coords p.1) (bind₁ Q (P i))
  rw [aeval_bind₁]
  congr 2
  funext k
  cases k <;> simp [Q]

open MvPolynomial in
theorem PolynomialFamily.continuous {G I : Type} [TopologicalSpace G] {n m : ℕ}
    {ι : G → I → ℂ} {A : G → Cylinder n → Cylinder m}
    (h : PolynomialFamily ι A) (hi : Continuous ι) (p : Cylinder n) :
    Continuous (fun t => A t p) := by
  obtain ⟨P, hP⟩ := h
  have hc : Continuous (fun t => Sum.elim (ι t) (coords p.1)) := by
    apply continuous_pi
    rintro (i | j)
    · exact (continuous_apply i).comp hi
    · exact continuous_const
  have H (i : Fin 4) : Continuous (fun t => coords (A t p).1 i) := by
    simp_rw [hP]
    exact (MvPolynomial.continuous_eval (P i)).comp hc
  apply Continuous.subtype_mk
  exact (H 0).prodMk ((H 1).prodMk ((H 2).prodMk (H 3)))

open MvPolynomial in
theorem action_polynomial (n : ℕ) : PolynomialFamily torusCoords (fun t => action n t) := by
  let U : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ := fun i => X (Sum.inl i)
  let V : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ := fun i => X (Sum.inr i)
  refine ⟨![U 0 * V 0, (U 1) ^ n * V 1, V 2, U 2 * V 3], ?_⟩
  intro t p i
  fin_cases i <;> simp [U, V, torusCoords, coords, action, act]

open MvPolynomial in
theorem PolynomialFamily.comp_inner {G I : Type} {n m k : ℕ}
    {ι : G → I → ℂ} {A : G → Cylinder m → Cylinder k} {f : Cylinder n → Cylinder m}
    (h : PolynomialFamily ι A) (hf : PolyMap f) :
    PolynomialFamily ι (fun t p => A t (f p)) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := hf
  let R : I ⊕ Fin 4 → MvPolynomial (I ⊕ Fin 4) ℂ :=
    Sum.elim (fun i => X (Sum.inl i)) (fun j => rename Sum.inr (Q j))
  refine ⟨fun i => bind₁ R (P i), fun t p i => ?_⟩
  rw [hP]
  change aeval (Sum.elim (ι t) (coords (f p).1)) (P i) =
    aeval (Sum.elim (ι t) (coords p.1)) (bind₁ R (P i))
  rw [aeval_bind₁]
  congr 2
  funext j
  cases j with
  | inl i => simp [R]
  | inr j =>
    simp [R, aeval_rename]
    exact hQ p j

open MvPolynomial in
theorem PolynomialFamily.comp_outer {G I : Type} {n m k : ℕ}
    {ι : G → I → ℂ} {A : G → Cylinder n → Cylinder m} {f : Cylinder m → Cylinder k}
    (h : PolynomialFamily ι A) (hf : PolyMap f) :
    PolynomialFamily ι (fun t p => f (A t p)) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := hf
  refine ⟨fun i => bind₁ P (Q i), fun t p i => ?_⟩
  rw [hQ]
  change aeval (coords (A t p).1) (Q i) =
    aeval (Sum.elim (ι t) (coords p.1)) (bind₁ P (Q i))
  rw [aeval_bind₁]
  congr 2
  funext j
  exact hP t p j

theorem largerCoords_cont : Continuous largerCoords := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [largerCoords] <;> first
  | exact Units.continuous_val.comp continuous_fst
  | exact Units.continuous_coe_inv.comp continuous_fst
  | exact Units.continuous_val.comp (continuous_fst.comp continuous_snd)
  | exact Units.continuous_coe_inv.comp (continuous_fst.comp continuous_snd)
  | exact Units.continuous_val.comp (continuous_snd.comp continuous_snd)
  | exact Units.continuous_coe_inv.comp (continuous_snd.comp continuous_snd)

open MvPolynomial in
theorem cylinder_equation (p : Ambient) :
    F 1 p ↔ eval (coords p) hypersurfacePolynomial = 0 := by
  simp [F, hypersurfacePolynomial, coords, sub_eq_zero]

open MvPolynomial in
theorem smooth_cylinder_one (p : Cylinder 1) : smoothEquation p := by
  have ha (p : Ambient) :
      eval (coords p) (pderiv (0 : Fin 4) hypersurfacePolynomial) = p.2.1 := by
    simp [hypersurfacePolynomial, pderiv_X, coords]
  have hb (p : Ambient) :
      eval (coords p) (pderiv (1 : Fin 4) hypersurfacePolynomial) = p.1 := by
    simp [hypersurfacePolynomial, pderiv_X, coords]
  have hc (p : Ambient) :
      eval (coords p) (pderiv (2 : Fin 4) hypersurfacePolynomial) = 1 - 2 * p.2.2.1 := by
    simp [hypersurfacePolynomial, pderiv_X, coords]
    ring
  unfold smoothEquation
  by_contra! hzero
  have h0 := hzero 0
  have h1 := hzero 1
  have h2 := hzero 2
  rw [ha] at h0
  rw [hb] at h1
  rw [hc] at h2
  rcases p with ⟨⟨x, y, z, w⟩, h⟩
  change x = 0 at h1
  change y = 0 at h0
  change 1 - 2 * z = 0 at h2
  subst x
  subst y
  have hprod : z * (z - 1) = 0 := by simpa [F] using h.symm
  rcases mul_eq_zero.mp hprod with h0 | h1
  · norm_num [h0] at h2
  · norm_num [sub_eq_zero.mp h1] at h2

def parameterizeOne (v : Fin 3 → ℂ) : Cylinder 1 :=
  ⟨(v 0, v 1 * (1 + v 0 * v 1), 1 + v 0 * v 1, v 2), by
    simp only [F, pow_one]
    ring⟩

theorem parameterizeOne_surj_on_x {p : Cylinder 1} (hx : p.1.1 ≠ 0) :
    ∃ v, parameterizeOne v = p := by
  rcases p with ⟨⟨x, y, z, w⟩, h⟩
  have hz : 1 + x * ((z - 1) / x) = z := by field_simp [hx]; ring
  refine ⟨![x, (z - 1) / x, w], Subtype.ext ?_⟩
  change (x, (z - 1) / x * (1 + x * ((z - 1) / x)), 1 + x * ((z - 1) / x), w) = _
  rw [hz]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  field_simp [hx]
  simpa [F] using h.symm

open MvPolynomial in
theorem cylinderOne_irreducible : irreducibleCylinderOne := by
  refine ⟨⟨sectionPoint 1 0⟩, ?_⟩
  intro P Q h
  let L : Fin 4 → MvPolynomial (Fin 3) ℂ :=
    ![X 0, X 1 * (1 + X 0 * X 1), 1 + X 0 * X 1, X 2]
  let r := bind₁ L
  have he (v : Fin 3 → ℂ) (R : Poly4) :
      eval v (r R) = eval (coords (parameterizeOne v).1) R := by
    change aeval v (bind₁ L R) = aeval (coords (parameterizeOne v).1) R
    rw [aeval_bind₁]
    congr 2
    funext j
    fin_cases j <;> simp [L, coords, parameterizeOne]
  have hzero : r P * r Q = 0 := by
    apply MvPolynomial.funext
    intro v
    simpa [he] using h (parameterizeOne v)
  have extend (R : Poly4) (hz : r R = 0) : ∀ p : Cylinder 1, eval (coords p.1) R = 0 := by
    refine (cylinder_dense (by decide : 0 < 1)).induction ?_ ?_
    · intro p hp
      obtain ⟨v, rfl⟩ := parameterizeOne_surj_on_x hp.1
      rw [← he, hz, map_zero]
    · exact isClosed_eq ((MvPolynomial.continuous_eval R).comp
        (coords_cont.comp continuous_subtype_val)) continuous_const
  exact Or.imp (extend P) (extend Q) (mul_eq_zero.mp hzero)

theorem exists_nonconjugate_maximal :
    ∃ (A B : Torus →* Equiv.Perm (Cylinder 1)),
      Function.Injective A ∧ Function.Injective B ∧
      PolynomialFamily torusCoords (fun t => A t) ∧
      PolynomialFamily torusCoords (fun t => B t) ∧
      IsMaximal A ∧ IsMaximal B ∧ ¬ IsConjugate A B := by
  let e := cylinderEquiv
  let A := actionHom 1
  let B := (conjHom e.symm).comp (actionHom 2)
  have faithful (n : ℕ) : Function.Injective (actionHom n) := by
    intro t s h
    exact action_faithful _ _ _ (fun p => congrArg (fun u : Equiv.Perm (Cylinder n) => u p) h)
  refine ⟨A, B, faithful 1, (conj_injective e.symm).comp (faithful 2), action_polynomial 1,
    ((action_polynomial 2).comp_inner cylinderEquiv_poly).comp_outer cylinderEquiv_symm_poly,
    ?_, ?_, ?_⟩
  · rintro ⟨i, C, hi, hC, hpoly, hext⟩
    exact no_rank_three_extension (by decide : 0 < 1) i hi C hC hpoly.polyMap
      (hpoly.continuous largerCoords_cont)
      (fun t p => congrArg (fun hom : Torus →* Equiv.Perm (Cylinder 1) => hom t p) hext)
  · rintro ⟨i, C, hi, hC, hpoly, hext⟩
    let D := (conjHom e).comp C
    have hD : PolynomialFamily largerCoords (fun t => D t) :=
      (hpoly.comp_inner cylinderEquiv_symm_poly).comp_outer cylinderEquiv_poly
    refine no_rank_three_extension (by decide : 0 < 2) i hi D
      ((conj_injective e).comp hC) hD.polyMap (hD.continuous largerCoords_cont) ?_
    intro t p
    have h := congrArg (fun hom : Torus →* Equiv.Perm (Cylinder 1) => hom t (e.symm p)) hext
    change C (i t) (e.symm p) = e.symm (action 2 t (e (e.symm p))) at h
    change e (C (i t) (e.symm p)) = action 2 t p
    simp [h]
  · rintro ⟨f, r, _, _, h⟩
    apply actions_not_conjugate (f.trans e) r
    intro t p
    have he := congrArg e (h t p)
    change e (f (action 1 t p)) = e (e.symm (action 2 (r t) (e (f p)))) at he
    simpa using he

end OMA.S_mo_464499

theorem OMA.solution : type_of% @OMA.S_mo_464499.main :=
  ⟨OMA.S_mo_464499.cylinder_equation, OMA.S_mo_464499.cylinderOne_irreducible,
    OMA.S_mo_464499.smooth_cylinder_one, OMA.S_mo_464499.exists_nonconjugate_maximal⟩
