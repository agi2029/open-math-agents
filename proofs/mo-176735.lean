import OMAStatements.S_mo_176735

open Finset Matrix
open scoped BigOperators

namespace OMA.S_mo_176735

private abbrev V (m : ℕ) := Fin (16 * m + 9) ⊕ (Bool × Option (Fin m))

private def edge (m : ℕ) : V m → V m → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr a => i = 0 ∧ a.2 = none
  | .inr a, .inl i => i = 0 ∧ a.2 = none
  | .inr a, .inr b => a.1 = b.1 ∧ (a.2 = none ↔ b.2 ≠ none)

private def exampleGraph (m : ℕ) : SimpleGraph (V m) where
  Adj := edge m
  symm := by
    constructor
    rintro (i | ⟨b, i⟩) (j | ⟨c, j⟩) h
    · exact Ne.symm h
    · exact h
    · exact h
    · change b = c ∧ (i = none ↔ j ≠ none) at h
      change c = b ∧ (j = none ↔ i ≠ none)
      exact ⟨h.1.symm, by tauto⟩
  loopless := by
    constructor
    rintro (i | ⟨b, i⟩)
    · exact fun h => h rfl
    · change ¬ (b = b ∧ (i = none ↔ i ≠ none))
      tauto

private instance (m : ℕ) : DecidableRel (edge m) := fun a b => by
  cases a <;> cases b <;> unfold edge <;> infer_instance

private instance (m : ℕ) : DecidableRel (exampleGraph m).Adj :=
  inferInstanceAs (DecidableRel (edge m))

private theorem connected_graph (m : ℕ) : (exampleGraph m).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨Sum.inl 0, ?_⟩
  rintro (i | ⟨b, o⟩)
  · by_cases hi : i = 0
    · subst i
      rfl
    · exact SimpleGraph.Adj.reachable (show (exampleGraph m).Adj (.inl 0) (.inl i) from Ne.symm hi)
  · have hc : (exampleGraph m).Adj (.inl 0) (.inr (b, none)) := ⟨rfl, rfl⟩
    cases o with
    | none => exact hc.reachable
    | some j =>
      have hl : (exampleGraph m).Adj (.inr (b, none)) (.inr (b, some j)) := ⟨rfl, by simp⟩
      exact hc.reachable.trans hl.reachable

private theorem real_degree {α : Type} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) : (G.degree v : ℝ) = ∑ w, G.adjMatrix ℝ v w := by
  simp [SimpleGraph.adjMatrix_apply, ← Finset.sum_filter, ← G.neighborFinset_eq_filter]

private theorem weighted_row {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (f : α → ℝ) (r : ℝ)
    (hdeg : ∀ i, 0 < G.degree i)
    (hf : ∀ i, ∑ j, G.adjMatrix ℝ i j * f j = -r * (G.degree i : ℝ) * f i) :
    (1 - diagonal (fun i => (Real.sqrt (G.degree i))⁻¹) * G.adjMatrix ℝ *
      diagonal (fun i => (Real.sqrt (G.degree i))⁻¹)) *ᵥ
      (fun i => Real.sqrt (G.degree i) * f i) =
        (1 + r) • (fun i => Real.sqrt (G.degree i) * f i) := by
  have hpos (i : α) : 0 < Real.sqrt (G.degree i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hdeg i)
  have hD : diagonal (fun i => (Real.sqrt (G.degree i))⁻¹) *ᵥ
      (fun i => Real.sqrt (G.degree i) * f i) = f := by
    ext i
    rw [mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (hpos i).ne', one_mul]
  have hA : G.adjMatrix ℝ *ᵥ f = fun i => -r * (G.degree i : ℝ) * f i := funext hf
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hD, ← mulVec_mulVec, hA]
  ext i
  simp only [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  have hs : Real.sqrt (G.degree i : ℝ) * Real.sqrt (G.degree i : ℝ) = (G.degree i : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hc : (Real.sqrt (G.degree i : ℝ))⁻¹ * (G.degree i : ℝ) = Real.sqrt (G.degree i : ℝ) := by
    calc
      _ = (Real.sqrt (G.degree i : ℝ))⁻¹ *
          (Real.sqrt (G.degree i : ℝ) * Real.sqrt (G.degree i : ℝ)) := congrArg _ hs.symm
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hpos i).ne', one_mul]
  calc
    _ = Real.sqrt (G.degree i : ℝ) * f i -
      (-r * ((Real.sqrt (G.degree i : ℝ))⁻¹ * (G.degree i : ℝ)) * f i) := by ring
    _ = _ := by rw [hc]; ring

private theorem spectrum_of_vector {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (x : α → ℝ) (hx : x ≠ 0) (t : ℝ)
    (h : A *ᵥ x = t • x) : t ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff]
  intro hu
  have hi := (Matrix.mulVec_injective_iff_isUnit).2 hu
  apply hx
  apply hi
  rw [Matrix.mulVec_zero, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, h, sub_self]

private theorem sum_clique {m : ℕ} (i : Fin (16 * m + 9)) :
    (∑ j : Fin (16 * m + 9), if i ≠ j then (1 : ℝ) else 0) = 16 * (m : ℝ) + 8 := by
  have h (j : Fin (16 * m + 9)) : (if i ≠ j then (1 : ℝ) else 0) =
      1 - (if j = i then 1 else 0) := by
    by_cases hj : j = i <;> simp [hj, Ne.symm]
  simp_rw [h]
  simp [Finset.sum_sub_distrib]
  <;> ring

private theorem degree_outside (m : ℕ) (b : Bool) (o : Option (Fin m)) :
    (exampleGraph m).degree (.inr (b, o)) = (if o = none then m + 1 else 1) := by
  have hd := real_degree (exampleGraph m) (.inr (b, o))
  simp only [SimpleGraph.adjMatrix_apply] at hd
  change (↑((exampleGraph m).degree (.inr (b, o))) : ℝ) =
    ∑ w : V m, if edge m (.inr (b, o)) w then 1 else 0 at hd
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_option] at hd
  cases b <;> cases o <;>
    simp [edge, Finset.sum_ite_eq', add_comm] at hd ⊢ <;> exact_mod_cast hd

private theorem degree_clique (m : ℕ) (i : Fin (16 * m + 9)) :
    16 * m + 8 ≤ (exampleGraph m).degree (.inl i) := by
  have hd := real_degree (exampleGraph m) (.inl i)
  simp only [SimpleGraph.adjMatrix_apply] at hd
  change (↑((exampleGraph m).degree (.inl i)) : ℝ) =
    ∑ w : V m, if edge m (.inl i) w then 1 else 0 at hd
  rw [Fintype.sum_sum_type] at hd
  change _ = (∑ j, if i ≠ j then 1 else 0) + _ at hd
  rw [sum_clique] at hd
  have h : (16 : ℝ) * m + 8 ≤ (exampleGraph m).degree (.inl i) := by
    rw [hd]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by split <;> norm_num)
  exact_mod_cast h

private theorem degree_pos_graph (m : ℕ) (i : V m) : 0 < (exampleGraph m).degree i := by
  cases i with
  | inl a => have h := degree_clique m a; omega
  | inr a => rw [degree_outside]; split <;> omega

private def signs {m : ℕ} (r : ℝ) : V m → ℝ
  | .inl _ => 0
  | .inr (true, none) => r
  | .inr (false, none) => -r
  | .inr (true, some _) => -1
  | .inr (false, some _) => 1

private theorem signs_row (m : ℕ) (r : ℝ) (hr : r ^ 2 * ((m : ℝ) + 1) = m) (i : V m) :
    ∑ j, (exampleGraph m).adjMatrix ℝ i j * signs r j =
      -r * ((exampleGraph m).degree i : ℝ) * signs r i := by
  simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  change (∑ j, if edge m i j then signs r j else 0) = _
  rcases i with i | ⟨b, o⟩
  · by_cases hi : i = 0 <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_option, edge, signs, hi]
  · cases b <;> cases o <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_option, edge, signs, degree_outside] <;> nlinarith only [hr]

private def indicator (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

private theorem cut_cap (m : ℕ) (s : V m → Prop) [DecidablePred s] :
    let t := ∑ x : V m, ∑ y : V m, indicator (s x ∧ ¬ s y ∧ (exampleGraph m).Adj x y)
    (2 : ℝ) * t < (3 / 4 : ℝ) * ∑ x : V m, ((exampleGraph m).degree x : ℝ) := by
  let G := exampleGraph m
  let c (x y : V m) := indicator (s x ∧ ¬ s y ∧ G.Adj x y)
  let a := ∑ i : Fin (16 * m + 9), indicator (s (.inl i))
  let b := ∑ i : Fin (16 * m + 9), indicator (¬ s (.inl i))
  let d := ∑ x : Bool × Option (Fin m), G.degree (.inr x)
  have hab : a + b = 16 * m + 9 := by
    change (∑ i : Fin _, indicator (s (.inl i))) + (∑ i : Fin _, indicator (¬ s (.inl i))) = _
    rw [← Finset.sum_add_distrib]
    have h (i : Fin (16 * m + 9)) : indicator (s (.inl i)) + indicator (¬ s (.inl i)) = 1 := by
      by_cases hi : s (.inl i) <;> simp [indicator, hi]
    simp [h]
  have hd : d = 4 * m + 2 := by
    dsimp [d, G]
    simp [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, degree_outside]
    omega
  have hrow (x : V m) : (∑ y : V m, indicator (G.Adj x y)) = G.degree x := by
    simp [indicator, ← G.neighborFinset_eq_filter]
  have hll : (∑ i : Fin _, ∑ j : Fin _, c (.inl i) (.inl j)) ≤ a * b := by
    dsimp [a, b]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hi : s (.inl i) <;> by_cases hj : s (.inl j) <;> simp [c, indicator, hi, hj] <;> split <;> omega
  have hrest (x : Bool × Option (Fin m)) :
      (∑ i : Fin _, c (.inr x) (.inl i)) ≤ G.degree (.inr x) ∧
      (∑ i : Fin _, c (.inl i) (.inr x)) ≤ G.degree (.inr x) ∧
      (∑ y : Bool × Option (Fin m), c (.inr x) (.inr y)) ≤ G.degree (.inr x) := by
    rw [← hrow, Fintype.sum_sum_type]
    have hle (y : V m) : c (.inr x) y ≤ indicator (G.Adj (.inr x) y) := by
      by_cases h : G.Adj (.inr x) y <;> simp [c, indicator, h] <;> split <;> omega
    have hle' (y : V m) : c y (.inr x) ≤ indicator (G.Adj (.inr x) y) := by
      by_cases h : G.Adj y (.inr x)
      · simp [c, indicator, h.symm, h]
        split <;> omega
      · simp [c, indicator, h]
    exact ⟨le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => hle (.inl i)) (Nat.zero_le _),
      le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => hle' (.inl i)) (Nat.zero_le _),
      le_add_of_nonneg_of_le (Nat.zero_le _) (Finset.sum_le_sum fun y _ => hle (.inr y))⟩
  have hlr : (∑ i : Fin _, ∑ x : Bool × Option (Fin m), c (.inl i) (.inr x)) ≤ d := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => (hrest x).2.1
  have hrl : (∑ x : Bool × Option (Fin m), ∑ j : Fin _, c (.inr x) (.inl j)) ≤ d :=
    Finset.sum_le_sum fun x _ => (hrest x).1
  have hrr : (∑ x : Bool × Option (Fin m), ∑ y : Bool × Option (Fin m), c (.inr x) (.inr y)) ≤ d :=
    Finset.sum_le_sum fun x _ => (hrest x).2.2
  have hcut : (∑ x : V m, ∑ y : V m, c x y) ≤ a * b + 3 * d := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    omega
  have hvol : ((16 * (m : ℝ) + 9) * (16 * (m : ℝ) + 8)) ≤ ∑ x : V m, (G.degree x : ℝ) := by
    rw [Fintype.sum_sum_type]
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => by positivity)
    have hle (i : Fin (16 * m + 9)) : 16 * (m : ℝ) + 8 ≤ (G.degree (.inl i) : ℝ) := by
      exact_mod_cast degree_clique m i
    calc
      _ = ∑ _ : Fin (16 * m + 9), (16 * (m : ℝ) + 8) := by simp <;> ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hle i
  change (2 : ℝ) * ↑(∑ x : V m, ∑ y : V m, c x y) < (3 / 4 : ℝ) * ∑ x : V m, (G.degree x : ℝ)
  have habR : (a : ℝ) + b = 16 * (m : ℝ) + 9 := by exact_mod_cast hab
  have hdR : (d : ℝ) = 4 * (m : ℝ) + 2 := by exact_mod_cast hd
  have hcutR : (↑(∑ x : V m, ∑ y : V m, c x y) : ℝ) ≤ (a : ℝ) * b + 3 * (d : ℝ) := by
    exact_mod_cast hcut
  have hprod : 4 * (a : ℝ) * b ≤ (16 * (m : ℝ) + 9)^2 := by
    rw [← habR]
    nlinarith only [sq_nonneg ((a : ℝ) - (b : ℝ))]
  nlinarith only [hcutR, hvol, hprod, hdR, sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

private theorem cut_as_sum {α : Type} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (S : Finset α) :
    ((S ×ˢ Sᶜ).filter (fun p => H.Adj p.1 p.2)).card =
      ∑ i : α, ∑ j : α, indicator (i ∈ S ∧ j ∉ S ∧ H.Adj i j) := by
  rw [Finset.card_filter, Finset.sum_product]
  conv_lhs =>
    rw [show S = univ.filter (fun i => i ∈ S) by ext; simp]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, if_true, true_and, indicator]
    rw [show (univ.filter (fun i : α => i ∈ S))ᶜ =
      univ.filter (fun j => j ∉ S) by ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [hj]
  · simp [hi, indicator]

end OMA.S_mo_176735

open OMA.S_mo_176735 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176735.main) := by
  intro h
  obtain ⟨δ, hδ, h⟩ := h (1 / 4) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (δ⁻¹ + 1)
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
  let r : ℝ := Real.sqrt ((m : ℝ) / ((m : ℝ) + 1))
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr : r ^ 2 = (m : ℝ) / ((m : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hr' : r ^ 2 * ((m : ℝ) + 1) = m := (eq_div_iff (by positivity)).1 hr
  have hdiv : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hrle : r ≤ 1 := by
    by_contra! hlt
    have hprod : 0 < (r - 1) * (r + 1) := mul_pos (by linarith) (by linarith)
    nlinarith only [hr, hdiv, hprod]
  have hr2 : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hrpos.le (sub_nonneg.mpr hrle)]
  have hsmall : (1 : ℝ) / ((m : ℝ) + 1) < δ := by
    apply (div_lt_iff₀ (by positivity)).2
    have hb : (1 : ℝ) / δ < (m : ℝ) + 1 := by rw [one_div]; linarith
    linarith only [(div_lt_iff₀ hδ).1 hb]
  have hgap : 2 - δ ≤ 1 + r := by
    have e : (1 : ℝ) - r ^ 2 = 1 / ((m : ℝ) + 1) := by
      rw [hr]
      field_simp
      <;> ring
    linarith only [e, hr2, hsmall]
  let G := exampleGraph m
  let e := (Fintype.equivFin (V m)).symm
  let H := G.comap e
  letI : DecidableRel H.Adj := Classical.decRel _
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  have hc : H.Connected := iso.connected_iff.mpr (connected_graph m)
  have hdeg (i : Fin (Fintype.card (V m))) : H.degree i = G.degree (e i) := (iso.degree_eq i).symm
  have hp (i : Fin (Fintype.card (V m))) : 0 < H.degree i := by
    rw [hdeg]
    exact degree_pos_graph m (e i)
  let f (i : Fin (Fintype.card (V m))) := signs r (e i)
  have hf (i : Fin (Fintype.card (V m))) : ∑ j, H.adjMatrix ℝ i j * f j =
      -r * (H.degree i : ℝ) * f i := by
    have he (j : Fin (Fintype.card (V m))) : H.adjMatrix ℝ i j * f j =
        G.adjMatrix ℝ (e i) (e j) * signs r (e j) := by
      simp [SimpleGraph.adjMatrix_apply, H, f]
    calc
      _ = ∑ j : V m, G.adjMatrix ℝ (e i) j * signs r j := Fintype.sum_equiv e _ _ he
      _ = _ := by rw [hdeg]; exact signs_row m r hr' (e i)
  let x (i : Fin (Fintype.card (V m))) := Real.sqrt (H.degree i) * f i
  have hx : x ≠ 0 := by
    intro hx
    let i := e.symm (.inr (true, none))
    have he : x i = 0 := congrFun hx i
    have hfi : f i = r := by simp [f, i, signs]
    have hxi : 0 < x i := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hp i)) (hfi.symm ▸ hrpos)
    exact hxi.ne' he
  have hs : 1 + r ∈ spectrum ℝ (normLap H) :=
    spectrum_of_vector (normLap H) x hx (1 + r) (weighted_row H f r hp hf)
  obtain ⟨S, hS⟩ := h _ H hc hp ⟨1 + r, hs, hgap⟩
  let p (v : V m) : Prop := e.symm v ∈ S
  letI : DecidablePred p := Classical.decPred _
  have hcap := cut_cap m p
  have hb : boundary H S = ∑ i : V m, ∑ j : V m, indicator (p i ∧ ¬ p j ∧ G.Adj i j) := by
    rw [boundary, cut_as_sum]
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    simp [p, H]
  have hv : (vol H : ℝ) = ∑ i : V m, (G.degree i : ℝ) := by
    rw [vol, Nat.cast_sum]
    exact Fintype.sum_equiv e _ _ fun i => by rw [hdeg]
  have hvpos : 0 < (vol H : ℝ) := by
    rw [vol, Nat.cast_sum]
    apply Finset.sum_pos (fun i _ => by exact_mod_cast hp i)
    exact ⟨e.symm (.inl 0), Finset.mem_univ _⟩
  have hS' := (le_div_iff₀ hvpos).1 hS
  rw [hb, hv] at hS'
  exact (not_lt_of_ge (by linarith only [hS'])) hcap
