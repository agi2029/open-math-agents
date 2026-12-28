import OMAStatements.S_kneser_graph_kg_2k_plus_1_k_domination_number_asymptotics

/-!
# The domination number of the Kneser graph `KG(2k+1, k)` is asymptotic to `C(2k+1, k)/(k+2)`

A complete proof that `(k+2) γ_k / C(2k+1, k) → 1`.

The mathematics is not ours. The argument follows Willy Nilsson's working paper (certXiv 2612.00144),
which reduces the question to randomised labellings of products, and Xuda Ye's paper
"Asymptotic Domination in Cartesian Products of Graphs", whose matching and compression steps are
used here for the case that is needed. This file is an independent Lean formalisation written from
the two papers.

Outline.
* Lower bound: a vertex dominates itself and its `k+1` neighbours.
* Upper bound: it is enough to find a family of `k`-sets that meets the shadow of every
  `(k+1)`-set and has density at most `(1+ε)/(k+1)`.
* Compression (`block_step`, `Inv`, `colours`): on a product of many factors there are random
  labels, using about as many labels as there are moves, for which almost every label is seen
  after one move.
* Assembly (`avg_step`, `rec_step`, `boots`): split the ground set at random into cells and a small
  reserve, take one label class, repair the few failures inside the reserve, and recurse.

Credit: @agi2029
-/

namespace KG
open Finset Classical

/-! ### Finite probability by weights -/
def IsP {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : Prop := (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1
def Ex {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω
noncomputable def unif (Ω : Type*) [Fintype Ω] : Ω → ℝ := fun _ => (Fintype.card Ω : ℝ)⁻¹
def pr {Ω Ω' : Type*} (μ : Ω → ℝ) (ν : Ω' → ℝ) : Ω × Ω' → ℝ := fun p => μ p.1 * ν p.2
def pw {I : Type*} [Fintype I] {Ω : I → Type*} (μ : ∀ i, Ω i → ℝ) : (∀ i, Ω i) → ℝ :=
  fun ω => ∏ i, μ i (ω i)
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by simp [ind, h]
lemma sum_ind {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ s, ind (p a) = ((s.filter p).card : ℝ) := by
  rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun a _ => by unfold ind; split_ifs <;> simp_all
lemma ind_all {α : Type*} (s : Finset α) (p : α → Prop) :
    ind (∀ a ∈ s, p a) = ∏ a ∈ s, ind (p a) := by
  by_cases h : ∀ a ∈ s, p a
  · rw [ind_true h, Finset.prod_eq_one]; intro a ha; exact ind_true (h a ha)
  · rw [ind_false h]; push Not at h; obtain ⟨a, ha, hp⟩ := h
    exact (Finset.prod_eq_zero ha (ind_false hp)).symm

section
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {μ : Ω → ℝ} {ν : Ω' → ℝ}

lemma Ex_mono (h : IsP μ) {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) : Ex μ f ≤ Ex μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (h.1 ω)
lemma Ex_nonneg (h : IsP μ) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ Ex μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (h.1 ω) (hf ω)
lemma Ex_add (f g : Ω → ℝ) : Ex μ (fun ω => f ω + g ω) = Ex μ f + Ex μ g := by
  simp [Ex, mul_add, Finset.sum_add_distrib]
lemma Ex_sub (f g : Ω → ℝ) : Ex μ (fun ω => f ω - g ω) = Ex μ f - Ex μ g := by
  simp [Ex, mul_sub, Finset.sum_sub_distrib]
lemma Ex_mul_left (c : ℝ) (f : Ω → ℝ) : Ex μ (fun ω => c * f ω) = c * Ex μ f := by
  simp only [Ex, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma Ex_mul_right (c : ℝ) (f : Ω → ℝ) : Ex μ (fun ω => f ω * c) = Ex μ f * c := by
  simp only [Ex, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma Ex_const (h : IsP μ) (c : ℝ) : Ex μ (fun _ => c) = c := by
  simp [Ex, ← Finset.sum_mul, h.2]
lemma Ex_sum {α : Type*} (s : Finset α) (f : α → Ω → ℝ) :
    Ex μ (fun ω => ∑ a ∈ s, f a ω) = ∑ a ∈ s, Ex μ (f a) := by
  simp only [Ex, Finset.mul_sum]; exact Finset.sum_comm
lemma Ex_pr (f : Ω × Ω' → ℝ) : Ex (pr μ ν) f = Ex μ fun a => Ex ν fun b => f (a, b) := by
  simp only [Ex, pr, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma Ex_comm (f : Ω → Ω' → ℝ) :
    (Ex μ fun a => Ex ν fun b => f a b) = Ex ν fun b => Ex μ fun a => f a b := by
  simp only [Ex, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma Ex_exists (h : IsP μ) {f : Ω → ℝ} {c : ℝ} (hf : Ex μ f ≤ c) : ∃ ω, f ω ≤ c := by
  by_contra hh; push Not at hh
  have h1 : ∃ ω, 0 < μ ω := by
    by_contra h0; push Not at h0
    have : ∑ ω, μ ω ≤ 0 := Finset.sum_nonpos fun ω _ => h0 ω
    rw [h.2] at this; linarith
  obtain ⟨w, hw⟩ := h1
  have : Ex μ (fun _ => c) < Ex μ f :=
    Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hh ω).le (h.1 ω))
      ⟨w, mem_univ _, mul_lt_mul_of_pos_left (hh w) hw⟩
  rw [Ex_const h] at this; linarith
lemma IsP.pr (h : IsP μ) (h' : IsP ν) : IsP (pr μ ν) :=
  ⟨fun p => mul_nonneg (h.1 _) (h'.1 _), by
    simp only [KG.pr, Fintype.sum_prod_type, ← Finset.mul_sum, h'.2, h.2, mul_one]⟩
lemma isP_unif [Nonempty Ω] : IsP (unif Ω) :=
  ⟨fun _ => by unfold unif; positivity, by simp [unif]⟩
lemma Ex_unif (f : Ω → ℝ) : Ex (unif Ω) f = (∑ ω, f ω) / Fintype.card Ω := by
  simp only [Ex, unif, ← Finset.mul_sum]; rw [div_eq_inv_mul]
end

section pi
variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
lemma Ex_pw_prod (g : ∀ i, Ω i → ℝ) :
    Ex (pw μ) (fun ω => ∏ i, g i (ω i)) = ∏ i, Ex (μ i) (g i) := by
  simp only [Ex, pw, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]
lemma isP_pw (h : ∀ i, IsP (μ i)) : IsP (pw μ) := by
  refine ⟨fun ω => Finset.prod_nonneg fun i _ => (h i).1 _, ?_⟩
  have := Ex_pw_prod (μ := μ) (fun _ _ => 1)
  simp only [Finset.prod_const_one, Ex, mul_one] at this
  rw [this]; exact Finset.prod_eq_one fun i _ => (h i).2
lemma Ex_pw_finset (h : ∀ i, IsP (μ i)) (s : Finset I) (g : ∀ i, Ω i → ℝ) :
    Ex (pw μ) (fun ω => ∏ i ∈ s, g i (ω i)) = ∏ i ∈ s, Ex (μ i) (g i) := by
  have := Ex_pw_prod (μ := μ) (fun i x => if i ∈ s then g i x else 1)
  simp only [Finset.prod_ite_mem, Finset.univ_inter] at this
  rw [this, ← Finset.prod_subset (Finset.subset_univ s)]
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · intro i _ hi; simp [hi, Ex_const (h i)]
lemma Ex_pw_one (h : ∀ i, IsP (μ i)) (i : I) (g : Ω i → ℝ) :
    Ex (pw μ) (fun ω => g (ω i)) = Ex (μ i) g := by
  have := Ex_pw_finset h {i} (fun j x => if hj : j = i then g (hj ▸ x) else 1)
  simpa using this
end pi

lemma Ex_unif_succ {E : Type*} [Fintype E] (n : ℕ) (f : (Fin (n+1) → E) → ℝ) :
    Ex (unif (Fin (n+1) → E)) f =
      Ex (unif (Fin n → E)) fun o => Ex (unif E) fun e => f (Fin.cons e o) := by
  simp only [Ex_unif]
  rw [← (Fin.consEquiv (fun _ => E)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_div, div_div]
  congr 1
  simp [pow_succ, mul_comm]
end KG

namespace KG
open Finset Classical

section match_
variable {I X E : Type} [Fintype I] [Fintype X] [Fintype E]
variable (v : E → I → X) (El : E → Prop)

/-- Edge `e` can be accepted when `m` records the edges accepted so far. -/
def acc (m : I × X → Option E) (e : E) : Prop := El e ∧ ∀ i, m (i, v e i) = none
noncomputable def stp (m : I × X → Option E) (e : E) : I × X → Option E :=
  fun u => if acc v El m e ∧ v e u.1 = u.2 then some e else m u
/-- Accepted edge at each vertex after a sequence of offers (`o 0` is the last offer). -/
noncomputable def Mt : ∀ n, (Fin n → E) → I × X → Option E
  | 0, _ => fun _ => none
  | n+1, o => stp v El (Mt n (Fin.tail o)) (o 0)

lemma Mt_spec (n : ℕ) (o : Fin n → E) (u : I × X) (e : E) (h : Mt v El n o u = some e) :
    El e ∧ v e u.1 = u.2 ∧ ∀ i, Mt v El n o (i, v e i) = some e := by
  induction n generalizing u e with
  | zero => simp [Mt] at h
  | succ n ih =>
    simp only [Mt, stp] at h ⊢
    by_cases hc : acc v El (Mt v El n (Fin.tail o)) (o 0) ∧ v (o 0) u.1 = u.2
    · rw [if_pos hc] at h; cases h
      exact ⟨hc.1.1, hc.2, fun i => by simp [hc.1]⟩
    · rw [if_neg hc] at h
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ h
      refine ⟨h1, h2, fun i => ?_⟩
      have := h3 i
      rw [if_neg]; · exact this
      rintro ⟨ha, hb⟩
      have := ha.2 i; change v (o 0) i = v e i at hb; rw [hb, h3 i] at this; cases this

variable (V0 : Finset (I × X))
noncomputable def live (m : I × X → Option E) : Finset (I × X) := V0.filter (fun u => m u = none)
noncomputable def act (m : I × X → Option E) : Finset E := univ.filter (acc v El m)
noncomputable def dg (m : I × X → Option E) (u : I × X) : ℝ :=
  ∑ e ∈ act v El m, ind (v e u.1 = u.2)

variable {v El V0}
lemma mem_live {m : I × X → Option E} {u} : u ∈ live V0 m ↔ u ∈ V0 ∧ m u = none := by
  unfold live; exact mem_filter
lemma card_live_le (m : I × X → Option E) : ((live V0 m).card : ℝ) ≤ V0.card := by
  unfold live; exact_mod_cast Finset.card_filter_le _ _
lemma dg_nonneg (m : I × X → Option E) (u) : 0 ≤ dg v El m u :=
  Finset.sum_nonneg fun _ _ => ind_nonneg _

lemma sum_vertex (hV : ∀ e, El e → ∀ i, (i, v e i) ∈ V0) {m : I × X → Option E} {e : E}
    (he : acc v El m e) (g : I × X → ℝ) :
    ∑ u ∈ live V0 m, ind (v e u.1 = u.2) * g u = ∑ i, g (i, v e i) := by
  have : (univ : Finset I).image (fun i => (i, v e i)) ⊆ live V0 m := by
    intro u hu; simp only [mem_image, mem_univ, true_and] at hu
    obtain ⟨i, rfl⟩ := hu; exact mem_filter.2 ⟨hV e he.1 i, he.2 i⟩
  rw [← Finset.sum_subset this, Finset.sum_image]
  · exact Finset.sum_congr rfl fun i _ => by simp [ind]
  · intro i _ j _ h; exact (Prod.ext_iff.1 h).1
  · intro u _ hu; rw [ind_false, zero_mul]; intro h
    exact hu (mem_image.2 ⟨u.1, mem_univ _, by rw [h]⟩)

lemma sum_live_dg (hV : ∀ e, El e → ∀ i, (i, v e i) ∈ V0) (m : I × X → Option E)
    (g : I × X → ℝ) :
    ∑ u ∈ live V0 m, dg v El m u * g u = ∑ e ∈ act v El m, ∑ i, g (i, v e i) := by
  simp only [dg, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e he => sum_vertex hV (mem_filter.1 he).2 g

/-- counts, for a later offer `e`, the active edges at `u` that meet `e` away from `u` -/
noncomputable def Yc (v : E → I → X) (El : E → Prop) (m : I × X → Option E) (u : I × X) (e : E) : ℝ :=
  ∑ e' ∈ act v El m, ind (v e' u.1 = u.2) *
    ∑ i ∈ univ.erase u.1, ind (acc v El m e) * ind (v e i = v e' i)

lemma Yc_nonneg (m : I × X → Option E) (u e) : 0 ≤ Yc v El m u e :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))

lemma sum_Yc (m : I × X → Option E) (u : I × X) :
    ∑ e, Yc v El m u e = ∑ e' ∈ act v El m, ind (v e' u.1 = u.2) *
      ∑ i ∈ univ.erase u.1, dg v El m (i, v e' i) := by
  unfold Yc; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dg, act, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by by_cases h : acc v El m e <;> simp [h, ind]

variable (hlin : ∀ e e' i j, i ≠ j → v e i = v e' i → v e j = v e' j → e = e')
include hlin
lemma Yc_le (m : I × X → Option E) (u e) : Yc v El m u e ≤ (Fintype.card I : ℝ) - 1 := by
  unfold Yc; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  have hc : (((univ : Finset I).erase u.1).card : ℝ) = (Fintype.card I : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Nat.cast_sub, Finset.card_univ]; · simp
    exact Finset.card_pos.2 ⟨u.1, mem_univ _⟩
  rw [← hc, ← nsmul_one, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : u.1 ≠ i := (Finset.ne_of_mem_erase hi).symm
  calc _ ≤ ∑ e' ∈ act v El m, ind (v e' u.1 = u.2 ∧ v e i = v e' i) := by
        refine Finset.sum_le_sum fun e' _ => ?_
        rw [ind_and]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)) (ind_nonneg _)
    _ = _ := sum_ind _ _
    _ ≤ 1 := by
        have : ((act v El m).filter fun e' => v e' u.1 = u.2 ∧ v e i = v e' i).card ≤ 1 := by
          refine Finset.card_le_one.2 fun a ha b hb => ?_
          simp only [mem_filter] at ha hb
          exact hlin a b u.1 i hi' (ha.2.1.trans hb.2.1.symm) (ha.2.2.symm.trans hb.2.2)
        have h2 : (((act v El m).filter fun e' => v e' u.1 = u.2 ∧ v e i = v e' i).card : ℝ) ≤ 1 := by
          exact_mod_cast this
        convert h2

lemma dg_stp (m : I × X → Option E) (u : I × X) (e : E) (hu : stp v El m e u = none) :
    dg v El (stp v El m e) u = dg v El m u - Yc v El m u e := by
  by_cases ha : acc v El m e
  swap
  · have : stp v El m e = m := by funext w; simp [stp, ha]
    rw [this, Yc]; simp [ind_false ha]
  have hne : v e u.1 ≠ u.2 := by
    intro h; simp [stp, ha, h] at hu
  have hstep : ∀ e', acc v El (stp v El m e) e' ↔ acc v El m e' ∧ ∀ i, v e i ≠ v e' i := by
    intro e'; constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun i => ?_⟩, fun i hi => ?_⟩
      · have := h2 i; simp only [stp] at this; split_ifs at this; exact this
      · have := h2 i; simp [stp, ha, hi] at this
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, fun i => by simp [stp, h2 i, h1.2 i]⟩
  rw [eq_sub_iff_add_eq, dg, dg, Yc, act, act, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases h' : acc v El m e'
  swap
  · simp [hstep, h']
  by_cases hu' : v e' u.1 = u.2
  swap
  · simp [ind_false hu']
  simp only [hstep, h', true_and, ind_true hu', if_true, one_mul, ind_true ha]
  by_cases hs : ∀ i, v e i ≠ v e' i
  · rw [if_pos hs, Finset.sum_eq_zero, add_zero]; intro i _; exact ind_false (hs i)
  · rw [if_neg hs, zero_add]; push Not at hs; obtain ⟨i, hi⟩ := hs
    have hiu : i ≠ u.1 := by rintro rfl; exact hne (hi.trans hu')
    rw [Finset.sum_eq_single i, ind_true hi]
    · intro j _ hj; apply ind_false; intro hj'
      have := hlin e e' i j hj.symm hi hj'; subst this; exact hne hu'
    · intro h; exact absurd (Finset.mem_erase.2 ⟨hiu, mem_univ _⟩) h
omit hlin

/-- one offer: expected number of live vertices -/
lemma drift_L (hV : ∀ e, El e → ∀ i, (i, v e i) ∈ V0) (m : I × X → Option E) :
    ∑ e, ((live V0 (stp v El m e)).card : ℝ) =
      Fintype.card E * ((live V0 m).card : ℝ) - ∑ u ∈ live V0 m, dg v El m u := by
  have h1 : ∀ e, ((live V0 (stp v El m e)).card : ℝ) =
      (live V0 m).card - ∑ u ∈ live V0 m, ind (acc v El m e) * ind (v e u.1 = u.2) := by
    intro e
    have : ∀ m' : I × X → Option E, ((live V0 m').card : ℝ) = ∑ u ∈ V0, ind (m' u = none) := fun m' => by
      rw [sum_ind]; unfold live; congr
    rw [this, this, live, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [stp, ← ind_and]
    by_cases h : acc v El m e ∧ v e u.1 = u.2 <;> by_cases h' : m u = none <;> simp [h, h', ind]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [dg, act, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by by_cases h : acc v El m e <;> simp [h, ind]

noncomputable def Zp (v : E → I → X) (El : E → Prop) (V0 : Finset (I × X))
    (m : I × X → Option E) (D : ℝ) : ℝ := ∑ u ∈ live V0 m, (dg v El m u - D)^2

include hlin in
/-- one offer: expected squared degree error -/
lemma drift_Z (hV : ∀ e, El e → ∀ i, (i, v e i) ∈ V0) (m : I × X → Option E)
    {Δ D k Pn : ℝ} (hΔ : ∀ u : I × X, ∑ e, ind (v e u.1 = u.2) ≤ Δ) (hk : k = Fintype.card I - 1)
    (hk0 : 0 ≤ k) (hD0 : 0 ≤ D) (hD : D ≤ Δ) (hP : Pn = Fintype.card E) (hPn : 0 < Pn) (hΔP : Δ^2 ≤ Pn) :
    ∑ e, Zp v El V0 (stp v El m e) (D - k * D^2 / Pn) ≤
      (Pn + 2 * k * Δ) * Zp v El V0 m D + V0.card * (2 * k^2 * Δ^2) := by
  set u0 := k * D^2 / Pn with hu0
  have hu0' : Pn * u0 = k * D^2 := by rw [hu0]; field_simp
  have hdΔ : ∀ u, dg v El m u ≤ Δ := fun u => le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ind_nonneg _) (hΔ u)
  have hΔ0 : 0 ≤ Δ := hD0.trans hD
  set x : I × X → ℝ := fun u => dg v El m u - D with hx
  have s1 : ∀ e, Zp v El V0 (stp v El m e) (D - u0) ≤
      ∑ u ∈ live V0 m, (x u + (u0 - Yc v El m u e))^2 := by
    intro e
    have hsub : live V0 (stp v El m e) ⊆ live V0 m := by
      intro u hu; rw [mem_live] at hu ⊢; simp only [stp] at hu
      refine ⟨hu.1, ?_⟩; have := hu.2; split_ifs at this; exact this
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [dg_stp hlin m u e (mem_filter.1 hu).2]; simp only [hx]; ring
  -- cross sums
  set S : I × X → ℝ := fun u => ∑ e' ∈ act v El m, ind (v e' u.1 = u.2) *
      ∑ i ∈ univ.erase u.1, x (i, v e' i) with hS
  have hcard : ∀ i : I, (((univ : Finset I).erase i).card : ℝ) = k := by
    intro i; rw [Finset.card_erase_of_mem (mem_univ _), Nat.cast_sub, Finset.card_univ, hk]
    · simp
    exact Finset.card_pos.2 ⟨i, mem_univ _⟩
  have hYs : ∀ u, ∑ e, Yc v El m u e = S u + k * D * dg v El m u := by
    intro u; rw [sum_Yc, hS, dg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [hx, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hYle : ∀ u, ∑ e, Yc v El m u e ≤ k * Δ^2 := by
    intro u; rw [sum_Yc]
    calc _ ≤ ∑ e' ∈ act v El m, ind (v e' u.1 = u.2) * (k * Δ) := by
          refine Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
          refine (Finset.sum_le_sum fun i _ => hdΔ _).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = dg v El m u * (k * Δ) := by rw [dg, Finset.sum_mul]
      _ ≤ Δ * (k * Δ) := mul_le_mul_of_nonneg_right (hdΔ u) (by positivity)
      _ = _ := by ring
  have hsq : ∀ u, ∑ e, (u0 - Yc v El m u e)^2 ≤ 2 * k^2 * Δ^2 := by
    intro u
    have h1 : ∀ e, (u0 - Yc v El m u e)^2 ≤ u0^2 + k * Yc v El m u e := by
      intro e
      have a := Yc_nonneg (v := v) (El := El) m u e
      have b := Yc_le (El := El) hlin m u e
      rw [← hk] at b
      have c : 0 ≤ u0 := by positivity
      nlinarith [mul_nonneg c a, mul_nonneg a (sub_nonneg.2 b)]
    refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hP]
    have h2 : Pn * u0^2 ≤ k^2 * Δ^2 := by
      have hD2 : D^2 ≤ Δ^2 := by gcongr
      have : u0 ≤ k := by
        rw [hu0, div_le_iff₀ hPn]; exact mul_le_mul_of_nonneg_left (hD2.trans hΔP) hk0
      calc Pn * u0^2 = (k * D^2) * u0 := by rw [← hu0']; ring
        _ ≤ (k * D^2) * k := by gcongr
        _ ≤ (k * Δ^2) * k := by gcongr
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left (hYle u) hk0]
  have hcross : ∑ u ∈ live V0 m, -(2 * x u * S u) ≤ 2 * k * ∑ u ∈ live V0 m, dg v El m u * x u^2 := by
    have a1 : ∑ u ∈ live V0 m, dg v El m u * (k * x u^2) =
        ∑ u ∈ live V0 m, ∑ e' ∈ act v El m, ind (v e' u.1 = u.2) * ∑ i ∈ univ.erase u.1, x u^2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [dg, Finset.sum_mul]; refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have a2 : ∑ u ∈ live V0 m, dg v El m u * (k * x u^2) =
        ∑ u ∈ live V0 m, ∑ e' ∈ act v El m, ind (v e' u.1 = u.2) *
          ∑ i ∈ univ.erase u.1, x (i, v e' i)^2 := by
      rw [sum_live_dg hV]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' he' => ?_
      rw [sum_vertex hV (mem_filter.1 he').2 (fun u => ∑ i ∈ univ.erase u.1, x (i, v e' i)^2)]
      simp only [Finset.sum_erase_eq_sub (mem_univ _), Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum]
      rw [hk]; ring
    have a3 : 2 * k * ∑ u ∈ live V0 m, dg v El m u * x u^2 =
        ∑ u ∈ live V0 m, dg v El m u * (k * x u^2) + ∑ u ∈ live V0 m, dg v El m u * (k * x u^2) := by
      rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [a3]; nth_rewrite 1 [a1]; rw [a2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e' _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    calc _ = ind (v e' u.1 = u.2) * ∑ i ∈ univ.erase u.1, -(2 * x u * x (i, v e' i)) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (ind_nonneg _)
          nlinarith [sq_nonneg (x u + x (i, v e' i))]
  have hdx : ∑ u ∈ live V0 m, dg v El m u * x u^2 ≤ Δ * Zp v El V0 m D := by
    rw [Zp, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hdΔ u) (sq_nonneg _)
  have hcv : ((live V0 m).card : ℝ) ≤ V0.card := card_live_le m
  calc _ ≤ ∑ e, ∑ u ∈ live V0 m, (x u + (u0 - Yc v El m u e))^2 := Finset.sum_le_sum fun e _ => s1 e
    _ = ∑ u ∈ live V0 m, (Pn * x u^2 + (-(2 * k * D * x u^2) + -(2 * x u * S u))
          + ∑ e, (u0 - Yc v El m u e)^2) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        have : ∀ e, (x u + (u0 - Yc v El m u e))^2 =
          (x u^2 + 2 * x u * u0) - 2 * x u * Yc v El m u e + (u0 - Yc v El m u e)^2 := fun e => by ring
        simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hYs,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hP]
        have hd : dg v El m u = x u + D := by simp [hx]
        rw [hd]; linear_combination (2 * x u) * hu0'
    _ ≤ ∑ u ∈ live V0 m, (Pn * x u^2 + -(2 * x u * S u) + 2 * k^2 * Δ^2) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have : 0 ≤ 2 * k * D * x u^2 := by positivity
        linarith [hsq u]
    _ = Pn * Zp v El V0 m D + ∑ u ∈ live V0 m, -(2 * x u * S u) + (live V0 m).card * (2*k^2*Δ^2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, Zp]
    _ ≤ _ := by
        have h3 : ((live V0 m).card : ℝ) * (2*k^2*Δ^2) ≤ V0.card * (2*k^2*Δ^2) := by gcongr
        have h4 := mul_le_mul_of_nonneg_left hdx (by positivity : 0 ≤ 2 * k)
        nlinarith

/-- the deterministic degree trajectory, divided by the number of edges -/
noncomputable def tj (k t0 : ℝ) : ℕ → ℝ
  | 0 => t0
  | j+1 => tj k t0 j * (1 - k * tj k t0 j)

lemma tj_bd {k t0 : ℝ} (hk : 1 ≤ k) (h0 : 0 < t0) (h1 : k * t0 ≤ 1/2) (j : ℕ) :
    0 < tj k t0 j ∧ tj k t0 j ≤ t0 ∧ tj k t0 j * (1 + k * j * t0) ≤ t0 := by
  induction j with
  | zero => simp [tj, h0]
  | succ j ih =>
    obtain ⟨a, b, c⟩ := ih
    set t := tj k t0 j
    have kt : k * t ≤ 1/2 := (mul_le_mul_of_nonneg_left b (by linarith)).trans h1
    have kt0 : 0 < k * t := by positivity
    refine ⟨mul_pos a (by linarith), (mul_le_of_le_one_right a.le (by linarith)).trans b, ?_⟩
    simp only [tj]; push_cast
    -- t(1-kt)(1+kjt0+kt0) ≤ t0
    have h2 : t * (1 - k*t) * (1 + k * j * t0) ≤ t0 * (1 - k * t) := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg a.le (by positivity : 0 ≤ k * t0)) kt0.le]

noncomputable def Pj (k t0 : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (1 - tj k t0 j)

lemma Pj_bd {k : ℕ} {t0 : ℝ} (hk : 1 ≤ k) (h0 : 0 < t0) (h1 : k * t0 ≤ 1/2) (n : ℕ) :
    0 ≤ Pj k t0 n ∧ Pj k t0 n ^ (2*k) * (1 + k * n * t0) ≤ 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have key : ∀ n, 0 ≤ Pj k t0 n ∧ Pj k t0 n ^ (2*k) * t0 ≤ tj k t0 n := by
    intro n; induction n with
    | zero => simp [Pj, tj]
    | succ n ih =>
      obtain ⟨a, b, -⟩ := tj_bd hk' h0 h1 n
      have kt : k * tj k t0 n ≤ 1/2 := (mul_le_mul_of_nonneg_left b (by linarith)).trans h1
      have t1 : tj k t0 n ≤ 1/2 := by nlinarith
      have hP : Pj k t0 (n+1) = Pj k t0 n * (1 - tj k t0 n) := by simp [Pj, prod_range_succ]
      refine ⟨by rw [hP]; exact mul_nonneg ih.1 (by linarith), ?_⟩
      have h2 : (1 - tj k t0 n)^(2*k) ≤ 1 - k * tj k t0 n := by
        have hb := one_add_mul_le_pow (a := tj k t0 n) (by linarith) (2*k)
        push_cast at hb
        have h3 : (1 - tj k t0 n)^(2*k) * (1 + tj k t0 n)^(2*k) ≤ 1 := by
          rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
        have h4 : 0 ≤ (1 - tj k t0 n)^(2*k) := by apply pow_nonneg; linarith
        have h5 : (1 - tj k t0 n)^(2*k) * (1 + 2 * k * tj k t0 n) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hb h4).trans h3
        have h6 : 0 < k * tj k t0 n := by positivity
        by_contra hc; push Not at hc
        nlinarith [mul_lt_mul_of_pos_right hc (by linarith : 0 < 1 + 2 * k * tj k t0 n)]
      rw [hP, mul_pow]; simp only [tj]
      have h7 : 0 ≤ 1 - k * tj k t0 n := by linarith
      calc _ = (Pj k t0 n^(2*k) * t0) * (1 - tj k t0 n)^(2*k) := by ring
        _ ≤ tj k t0 n * (1 - tj k t0 n)^(2*k) :=
            mul_le_mul_of_nonneg_right ih.2 (by apply pow_nonneg; linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 a.le
  refine ⟨(key n).1, ?_⟩
  obtain ⟨a, -, c⟩ := tj_bd hk' h0 h1 n
  have hpos : (0:ℝ) < 1 + k * n * t0 := by positivity
  have := (mul_le_mul_of_nonneg_right (key n).2 hpos.le).trans c
  have h8 : (Pj k t0 n ^ (2*k) * (1 + k * n * t0)) * t0 ≤ 1 * t0 := by linarith
  exact le_of_mul_le_mul_right h8 h0

include hlin in
set_option maxHeartbeats 1600000 in
/-- Greedy matching, deterministic start. `N * Δ` is the number of edges. -/
lemma match_det [Nonempty E] (hV : ∀ e, El e → ∀ i, (i, v e i) ∈ V0)
    {k N Δ s : ℕ} {c lam : ℝ} (hΔ : ∀ u : I × X, ∑ e, ind (v e u.1 = u.2) ≤ (Δ:ℝ))
    (hk : Fintype.card I = k + 1) (hk1 : 1 ≤ k) (hE : Fintype.card E = N * Δ) (hN : Δ ≤ N)
    (hc : 0 < c) (hc1 : c ≤ 1) (hkN : 2 * k ≤ N) (hl : 0 < lam) :
    Ex (unif (Fin (s*N) → E)) (fun o => ((live V0 (Mt v El _ o)).card : ℝ)) ≤
      Pj k (c / N) (s*N) * V0.card + s / Δ * (lam * (Real.exp (2 * k * s) *
        (Zp v El V0 (fun _ => none) (c * Δ) + 2 * k^2 * s * V0.card * Δ)) + V0.card / lam) := by
  have hE0 : 0 < N * Δ := by rw [← hE]; exact Fintype.card_pos
  have hN0 : 0 < N := Nat.pos_of_mul_pos_right hE0
  have hD0 : 0 < Δ := Nat.pos_of_mul_pos_left hE0
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  have hDr : (0:ℝ) < Δ := by exact_mod_cast hD0
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  set Pn : ℝ := N * Δ with hPn
  have hPn0 : 0 < Pn := by positivity
  have hEr : (Fintype.card E : ℝ) = Pn := by rw [hE]; push_cast; rfl
  set t0 : ℝ := c / N with ht0
  have t0pos : 0 < t0 := by positivity
  have hkt : k * t0 ≤ 1/2 := by
    rw [ht0, ← mul_div_assoc, div_le_iff₀ hNr]
    have : (2*k:ℝ) ≤ N := by exact_mod_cast hkN
    nlinarith
  set W : ℝ := (V0.card : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  set Dj : ℕ → ℝ := fun j => Pn * tj k t0 j with hDj
  have hDΔ : ∀ j, Dj j ≤ Δ := by
    intro j; have := (tj_bd hk' t0pos hkt j).2.1
    calc Dj j ≤ Pn * t0 := mul_le_mul_of_nonneg_left this hPn0.le
      _ = c * Δ := by rw [hPn, ht0]; field_simp
      _ ≤ _ := by nlinarith
  have hD0' : Dj 0 = c * Δ := by simp only [hDj, tj, hPn, ht0]; field_simp
  have hstep : ∀ j, Dj (j+1) = Dj j - k * Dj j^2 / Pn := by
    intro j; simp only [hDj, tj]; field_simp
  set a : ℝ := 1 + 2 * k / N with ha
  have ha1 : 1 ≤ a := by rw [ha]; have : (0:ℝ) ≤ 2 * k / N := by positivity
                         linarith
  set Z0 := Zp v El V0 (fun _ => none) (c * Δ) with hZ0
  have hZ00 : 0 ≤ Z0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set g : ℝ := 2 * k^2 * W * Δ / N with hg
  have hg0 : 0 ≤ g := by positivity
  have hZ : ∀ j, Ex (unif (Fin j → E)) (fun o => Zp v El V0 (Mt v El j o) (Dj j)) ≤
      a^j * (Z0 + j * g) := by
    intro j; induction j with
    | zero => rw [hD0']; simp only [Mt]; rw [Ex_const isP_unif]; simp [hZ0]
    | succ j ih =>
      rw [Ex_unif_succ]
      have h1 : ∀ o : Fin j → E, Ex (unif E) (fun e => Zp v El V0 (Mt v El (j+1) (Fin.cons e o)) (Dj (j+1)))
          ≤ a * Zp v El V0 (Mt v El j o) (Dj j) + g := by
        intro o; rw [Ex_unif, hEr, div_le_iff₀ hPn0, hstep]
        simp only [Mt, Fin.tail_cons, Fin.cons_zero]
        refine (drift_Z hlin hV (Mt v El j o) (Δ := Δ) (k := k) hΔ (by rw [hk]; push_cast; ring) (by positivity)
          (mul_nonneg hPn0.le (tj_bd hk' t0pos hkt j).1.le) (hDΔ j) hEr.symm hPn0 ?_).trans (le_of_eq ?_)
        · rw [hPn]; have : (Δ:ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
        · have e : ∀ zz : ℝ, (Pn + 2 * k * Δ) * zz + W * (2 * k^2 * Δ^2) = (a * zz + g) * Pn := by
            intro zz; rw [ha, hg, hPn]; field_simp
          exact e _
      refine (Ex_mono isP_unif h1).trans ?_
      rw [Ex_add, Ex_mul_left, Ex_const isP_unif]
      have h2 : 1 ≤ a^(j+1) := one_le_pow₀ ha1
      push_cast
      calc _ ≤ a * (a^j * (Z0 + j*g)) + a^(j+1) * g := by gcongr; nlinarith
        _ = _ := by ring
  set Zm : ℝ := Real.exp (2 * k * s) * (Z0 + 2 * k^2 * s * W * Δ) with hZm
  have hZm' : ∀ j ≤ s * N, Ex (unif (Fin j → E)) (fun o => Zp v El V0 (Mt v El j o) (Dj j)) ≤ Zm := by
    intro j hj; refine (hZ j).trans ?_
    have hjr : (j:ℝ) ≤ s * N := by exact_mod_cast hj
    have h1 : a^j ≤ Real.exp (2 * k * s) := by
      calc a^j ≤ (Real.exp (2 * k / N))^j := by
            gcongr; rw [ha, add_comm]; exact Real.add_one_le_exp _
        _ = Real.exp (j * (2 * k / N)) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [← mul_div_assoc, div_le_iff₀ hNr]; nlinarith
    have h2 : j * g ≤ 2 * k^2 * s * W * Δ := by
      calc j * g ≤ (s * N) * g := by gcongr
        _ = _ := by rw [hg]; field_simp
    rw [hZm]; gcongr
  have hZm0 : 0 ≤ Zm := by positivity
  set q : ℝ := (lam * Zm + W / lam) / Pn with hq
  have hq0 : 0 ≤ q := by positivity
  have hL : ∀ j ≤ s * N, Ex (unif (Fin j → E)) (fun o => ((live V0 (Mt v El j o)).card : ℝ)) ≤
      Pj k t0 j * W + j * q := by
    intro j; induction j with
    | zero => intro _; rw [Ex_unif]; simp [Mt, live, Pj, hW]
    | succ j ih =>
      intro hj; have ih := ih (by omega); have hz := hZm' j (by omega)
      rw [Ex_unif_succ]
      obtain ⟨tp, tle, -⟩ := tj_bd hk' t0pos hkt j
      have ht1 : tj k t0 j ≤ 1 := by nlinarith
      have h1 : ∀ o : Fin j → E, Ex (unif E) (fun e => ((live V0 (Mt v El (j+1) (Fin.cons e o))).card:ℝ))
          ≤ (1 - tj k t0 j) * ((live V0 (Mt v El j o)).card:ℝ) +
            ((lam / Pn) * Zp v El V0 (Mt v El j o) (Dj j) + W / lam / Pn) := by
        intro o; rw [Ex_unif, hEr, div_le_iff₀ hPn0]
        simp only [Mt, Fin.tail_cons, Fin.cons_zero]
        rw [drift_L hV, hEr]
        set m := Mt v El j o
        have h3 : ∑ u ∈ live V0 m, (Dj j - dg v El m u) ≤ lam * Zp v El V0 m (Dj j) + W / lam := by
          have hcv : ((live V0 m).card : ℝ) ≤ W := card_live_le m
          calc _ ≤ ∑ u ∈ live V0 m, (lam * (dg v El m u - Dj j)^2 + 1 / lam) := by
                refine Finset.sum_le_sum fun u _ => ?_
                have : 0 ≤ (lam * (dg v El m u - Dj j) + 1)^2 / lam + lam * (dg v El m u - Dj j)^2 + 1/lam := by positivity
                have e : (lam * (dg v El m u - Dj j) + 1)^2 / lam =
                  lam * (dg v El m u - Dj j)^2 + 2 * (dg v El m u - Dj j) + 1/lam := by field_simp; ring
                rw [e] at this; linarith
            _ = lam * Zp v El V0 m (Dj j) + (live V0 m).card / lam := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Zp, Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ _ := by gcongr
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h3
        have e2 : ∀ l z : ℝ, ((1 - tj k t0 j) * l + ((lam / Pn) * z + W / lam / Pn)) * Pn =
            Pn * l - l * Dj j + (lam * z + W / lam) := by
          intro l z; simp only [hDj]; field_simp
        rw [e2]; linarith
      refine (Ex_mono isP_unif h1).trans ?_
      rw [Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_const isP_unif]
      have hP : Pj k t0 (j+1) = Pj k t0 j * (1 - tj k t0 j) := by simp [Pj, prod_range_succ]
      have h4 : lam / Pn * Ex (unif (Fin j → E)) (fun o => Zp v El V0 (Mt v El j o) (Dj j)) + W / lam / Pn ≤ q := by
        rw [hq, add_div]
        have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ lam / Pn)
        have e : lam / Pn * Zm = lam * Zm / Pn := by ring
        linarith
      have h5 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - tj k t0 j)
      have h6 : (1 - tj k t0 j) * (j * q) ≤ j * q :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      rw [hP]; push_cast
      have e3 : (1 - tj k t0 j) * (Pj k t0 j * W + j * q) = Pj k t0 j * (1 - tj k t0 j) * W + (1 - tj k t0 j) * (j*q) := by ring
      rw [e3] at h5; linarith
  refine (hL (s*N) le_rfl).trans (le_of_eq ?_)
  congr 1; rw [hq, hPn]; push_cast; field_simp

/-- Blocks consulted when deciding the edge at `u`. -/
noncomputable def Qy {B : Type} (v : E → I → X) (q : E → Finset B) : ∀ n, (Fin n → E) → I × X → Finset B
  | 0, _ => fun _ => ∅
  | n+1, o => fun u => Qy v q n (Fin.tail o) u ∪
      (if v (o 0) u.1 = u.2 then q (o 0) ∪ univ.biUnion (fun i => Qy v q n (Fin.tail o) (i, v (o 0) i)) else ∅)

lemma Qy_spec {B : Type} {q : E → Finset B} {agr : B → Prop} {El El' : E → Prop}
    (h : ∀ e, (∀ b ∈ q e, agr b) → (El e ↔ El' e)) (n : ℕ) (o : Fin n → E) (u : I × X)
    (hu : ∀ b ∈ Qy v q n o u, agr b) : Mt v El n o u = Mt v El' n o u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Qy, mem_union] at hu
    simp only [Mt, stp]
    rw [ih _ u fun b hb => hu b (Or.inl hb)]
    by_cases hc : v (o 0) u.1 = u.2
    · simp only [hc, if_true, mem_union, mem_biUnion, mem_univ, true_and] at hu
      have : acc v El (Mt v El n (Fin.tail o)) (o 0) ↔ acc v El' (Mt v El' n (Fin.tail o)) (o 0) := by
        unfold acc
        rw [h _ fun b hb => hu b (Or.inr (Or.inl hb))]
        refine and_congr_right fun _ => forall_congr' fun i => ?_
        rw [ih _ (i, v (o 0) i) fun b hb => hu b (Or.inr (Or.inr ⟨i, hb⟩))]
      simp [this]
    · simp [hc]

lemma Qy_card [Nonempty E] {B : Type} {q : E → Finset B} {r N Δ : ℕ} (hr : ∀ e, (q e).card ≤ r)
    (hr0 : 0 < r) (hΔ : ∀ u : I × X, ∑ e, ind (v e u.1 = u.2) ≤ (Δ:ℝ))
    (hE : Fintype.card E = N * Δ) (s : ℕ) (u : I × X) :
    Ex (unif (Fin (s*N) → E)) (fun o => ((Qy v q _ o u).card : ℝ)) ≤
      r * Real.exp (s * (Fintype.card I + 1)) := by
  have hE0 : 0 < N * Δ := by rw [← hE]; exact Fintype.card_pos
  have hNr : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_mul_pos_right hE0
  have hDr : (0:ℝ) < Δ := by exact_mod_cast Nat.pos_of_mul_pos_left hE0
  have hr' : (0:ℝ) < r := by exact_mod_cast hr0
  set k : ℝ := (Fintype.card I : ℝ)
  have hk : 0 ≤ k := by positivity
  set a : ℝ := 1 + (k + 1) / N with ha
  have ha1 : 1 ≤ a := by rw [ha]; have : (0:ℝ) ≤ (k+1) / N := by positivity
                         linarith
  have key : ∀ n, ∀ u : I × X, Ex (unif (Fin n → E)) (fun o => ((Qy v q n o u).card : ℝ)) ≤ r * a^n - r := by
    intro n; induction n with
    | zero => intro u; rw [Ex_unif]; simp [Qy]
    | succ n ih =>
      intro u
      rw [Ex_unif_succ, Ex_comm]
      have h1 : ∀ e, Ex (unif (Fin n → E)) (fun o => ((Qy v q (n+1) (Fin.cons e o) u).card : ℝ)) ≤
          (r * a^n - r) + ind (v e u.1 = u.2) * (r + k * (r * a^n - r)) := by
        intro e
        have h2 : ∀ o : Fin n → E, ((Qy v q (n+1) (Fin.cons e o) u).card : ℝ) ≤ (Qy v q n o u).card +
            ind (v e u.1 = u.2) * (r + ∑ i, ((Qy v q n o (i, v e i)).card : ℝ)) := by
          intro o; simp only [Qy, Fin.tail_cons, Fin.cons_zero]
          refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
          push_cast; gcongr
          by_cases hc : v e u.1 = u.2
          · rw [if_pos hc, ind_true hc, one_mul]
            refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
            push_cast; gcongr
            · exact hr e
            · exact_mod_cast Finset.card_biUnion_le
          · simp [hc, ind]
        refine (Ex_mono isP_unif h2).trans ?_
        rw [Ex_add, Ex_mul_left, Ex_add, Ex_const isP_unif, Ex_sum]
        gcongr
        · exact ih u
        · exact ind_nonneg _
        · refine (Finset.sum_le_sum fun i _ => ih (i, v e i)).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      refine (Ex_mono isP_unif h1).trans ?_
      rw [Ex_add, Ex_const isP_unif, Ex_mul_right, Ex_unif, hE]
      have h3 : (∑ e, ind (v e u.1 = u.2)) / ((N * Δ : ℕ):ℝ) ≤ 1 / N := by
        rw [div_le_div_iff₀ (by exact_mod_cast hE0) hNr]; push_cast; nlinarith [hΔ u]
      have h4 : 1 ≤ a^n := one_le_pow₀ ha1
      have h5 : 0 ≤ r * a^n - r := by nlinarith
      have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ r + k * (r * a^n - r))
      have h7 : r * a^(n+1) - r = (r * a^n - r) + 1 / N * ((k+1) * (r * a^n)) := by
        rw [pow_succ, ha]; ring
      rw [h7]
      have h8 : 1 / (N:ℝ) * (r + k * (r * a^n - r)) ≤ 1 / N * ((k+1) * (r * a^n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      linarith
  refine (key _ u).trans ?_
  have : a^(s*N) ≤ Real.exp (s * (k + 1)) := by
    calc a^(s*N) ≤ (Real.exp ((k+1)/N))^(s*N) := by
          gcongr; rw [ha, add_comm]; exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  nlinarith
end match_
end KG

namespace KG
open Finset Classical

/-! ### Independent coins and a second moment bound -/
lemma Ex_pr_mul {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {μ : Ω → ℝ} {ν : Ω' → ℝ}
    (f : Ω → ℝ) (g : Ω' → ℝ) : Ex (pr μ ν) (fun p => f p.1 * g p.2) = Ex μ f * Ex ν g := by
  rw [Ex_pr]; simp only [Ex_mul_left]; rw [Ex_mul_right]

lemma Ex_events {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (h : ∀ i, IsP (μ i)) (s : Finset I) (ev : ∀ i, Ω i → Prop) {q : ℝ}
    (hq : ∀ i ∈ s, Ex (μ i) (fun x => ind (ev i x)) = q) :
    Ex (pw μ) (fun ω => ind (∀ i ∈ s, ev i (ω i))) = q ^ s.card := by
  simp only [ind_all]
  rw [Ex_pw_finset h s (fun i x => ind (ev i x)), Finset.prod_congr rfl hq, Finset.prod_const]

lemma Ex_events2 {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (h : ∀ i, IsP (μ i)) (s s' : Finset I) (hd : Disjoint s s') (ev ev' : ∀ i, Ω i → Prop) {q : ℝ}
    (hq : ∀ i ∈ s, Ex (μ i) (fun x => ind (ev i x)) = q)
    (hq' : ∀ i ∈ s', Ex (μ i) (fun x => ind (ev' i x)) = q) :
    Ex (pw μ) (fun ω => ind (∀ i ∈ s, ev i (ω i)) * ind (∀ i ∈ s', ev' i (ω i))) =
      q ^ s.card * q ^ s'.card := by
  have := Ex_events h (s ∪ s') (fun i x => if i ∈ s then ev i x else ev' i x) (q := q) (by
    intro i hi
    by_cases hs : i ∈ s
    · simp only [hs, if_true]; exact hq i hs
    · simp only [hs, if_false]; exact hq' i ((mem_union.1 hi).resolve_left hs))
  rw [Finset.card_union_of_disjoint hd, pow_add] at this
  rw [← this]; congr 1; funext ω; rw [← ind_and]; apply ind_congr
  constructor
  · rintro ⟨a, b⟩ i hi
    by_cases hs : i ∈ s
    · simp only [hs, if_true]; exact a i hs
    · simp only [hs, if_false]; exact b i ((mem_union.1 hi).resolve_left hs)
  · intro a
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [hi] using a i (mem_union_left _ hi)
    · have := a i (mem_union_right _ hi)
      simpa [Finset.disjoint_right.1 hd hi] using this

lemma var_bd {Ω α : Type*} [Fintype Ω] [DecidableEq α] {μ : Ω → ℝ} (h : IsP μ) (s G : Finset α) (hG : G ⊆ s)
    (R : α → Ω → ℝ) (h0 : ∀ x ω, 0 ≤ R x ω) (h1 : ∀ x ω, R x ω ≤ 1) {q D c c2 c3 : ℝ}
    (hq : ∀ x ∈ G, Ex μ (R x) = q)
    (hdep : ∀ x ∈ G, ((G.filter fun x' => Ex μ (fun ω => R x ω * R x' ω) ≠ q^2).card : ℝ) ≤ c)
    (hD : |(G.card : ℝ) * q - D| ≤ c2) (h3 : ((s \ G).card : ℝ) ≤ c3) :
    Ex μ (fun ω => (∑ x ∈ s, R x ω - D)^2) ≤ 2 * c * G.card + 2 * (c2 + c3)^2 := by
  have e1 : ∀ ω, (∑ x ∈ s, R x ω - D)^2 ≤ 2 * (∑ x ∈ G, (R x ω - q))^2 + 2 * (c2 + c3)^2 := by
    intro ω
    have a1 : ∑ x ∈ s, R x ω = ∑ x ∈ s \ G, R x ω + ∑ x ∈ G, R x ω := (Finset.sum_sdiff hG).symm
    have a2 : ∑ x ∈ s \ G, R x ω ≤ c3 := by
      refine (Finset.sum_le_sum fun x _ => h1 x ω).trans ?_; simpa using h3
    have a3 : 0 ≤ ∑ x ∈ s \ G, R x ω := Finset.sum_nonneg fun x _ => h0 x ω
    have a4 : ∑ x ∈ G, (R x ω - q) = ∑ x ∈ G, R x ω - G.card * q := by
      rw [Finset.sum_sub_distrib]; simp
    set y := ((G.card : ℝ) * q - D) + ∑ x ∈ s \ G, R x ω with hy
    have a5 : y^2 ≤ (c2 + c3)^2 := by
      apply sq_le_sq'
      · linarith [(abs_le.1 hD).1]
      · linarith [(abs_le.1 hD).2]
    have a6 : ∑ x ∈ s, R x ω - D = ∑ x ∈ G, (R x ω - q) + y := by rw [a1, a4, hy]; ring
    rw [a6]; nlinarith [sq_nonneg (∑ x ∈ G, (R x ω - q) - y)]
  refine (Ex_mono h e1).trans ?_
  rw [Ex_add, Ex_mul_left, Ex_const h]
  have e2 : Ex μ (fun ω => (∑ x ∈ G, (R x ω - q))^2) =
      ∑ x ∈ G, ∑ x' ∈ G, (Ex μ (fun ω => R x ω * R x' ω) - q^2) := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Ex_sum]; refine Finset.sum_congr rfl fun x hx => ?_
    rw [Ex_sum]; refine Finset.sum_congr rfl fun x' hx' => ?_
    have : (fun ω => (R x ω - q) * (R x' ω - q)) =
      fun ω => (R x ω * R x' ω - q * R x ω) - (q * R x' ω - q * q) := by funext ω; ring
    rw [this, Ex_sub, Ex_sub, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_const h, hq x hx, hq x' hx']; ring
  have e3 : ∑ x ∈ G, ∑ x' ∈ G, (Ex μ (fun ω => R x ω * R x' ω) - q^2) ≤ ∑ x ∈ G, c := by
    refine Finset.sum_le_sum fun x hx => le_trans ?_ (hdep x hx)
    rw [← sum_ind]; refine Finset.sum_le_sum fun x' _ => ?_
    by_cases hh : Ex μ (fun ω => R x ω * R x' ω) = q^2
    · rw [hh, sub_self]; exact ind_nonneg _
    · rw [ind_true hh]
      have : Ex μ (fun ω => R x ω * R x' ω) ≤ 1 := by
        rw [← Ex_const h 1]; exact Ex_mono h fun ω => mul_le_one₀ (h1 _ _) (h0 _ _) (h1 _ _)
      nlinarith [sq_nonneg q]
  rw [Finset.sum_const, nsmul_eq_mul] at e3
  rw [e2]; linarith

/-- a finite set covered by few "at most one" conditions is small -/
lemma card_le_of_cover {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    (h1 : ∀ x ∈ s, ∃ b ∈ t, P x b) (h2 : ∀ b ∈ t, ∀ x ∈ s, ∀ y ∈ s, P x b → P y b → x = y) :
    s.card ≤ t.card := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hβ.elim (h1 x hx).choose
    simp [this]
  choose! f hf hP using h1
  exact Finset.card_le_card_of_injOn f hf fun x hx y hy he =>
    h2 (f x) (hf x hx) x hx y hy (hP x hx) (he ▸ hP y hy)

/-- fibres of a surjective homomorphism -/
lemma card_fib {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (S : Finset H) :
    (univ.filter fun g => φ g ∈ S).card * Fintype.card H = Fintype.card G * S.card := by
  have key : ∀ y : H, (univ.filter fun g => φ g = y).card = (univ.filter fun g => φ g = 0).card := by
    intro y; obtain ⟨g0, rfl⟩ := hφ y
    refine Finset.card_bij (fun g _ => g - g0) ?_ ?_ ?_
    · intro g hg; simp only [mem_filter, mem_univ, true_and] at hg ⊢; simp [hg]
    · intro a _ b _ h; exact sub_left_injective h
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨b + g0, by simp [hb], by simp⟩
  set k := (univ.filter fun g => φ g = 0).card
  have a : ∀ T : Finset H, (univ.filter fun g => φ g ∈ T).card = T.card * k := by
    intro T
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := T) (by intro x hx; simpa using hx),
      Finset.sum_congr rfl (g := fun _ => k), Finset.sum_const, smul_eq_mul]
    intro y hy; rw [← key y, Finset.filter_filter]; congr 1; ext g; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
  have b := a univ
  simp only [mem_univ, Finset.filter_true, Finset.card_univ] at b
  rw [a, b]; ring

/-! ### Lines over a finite field -/
section geom
variable {F L K V : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2]
variable (j : K →ₗ[F] L) (ζ : L)

noncomputable section
abbrev Dir (F K : Type) [Field F] := K × Fˣ
def lam (a : Dir F K) : L := j a.1 + (a.2 : F) • ζ
def Az (a : Dir F K) (x : V) : K → V × V := Pi.single a.1 (x, lam j ζ a • x)
def S1 (z : K → V × V) : V := ∑ i, (z i).1
def S2 (z : K → V × V) : V := ∑ i, (z i).2
def ff (a : Dir F K) (z : K → V × V) : V := S2 z - lam j ζ a • S1 z
def Ca (a : Dir F K) (z : K → V × V) : K → V × V := z + Az j ζ a (-S1 z)
def Cp (a b : Dir F K) (z : K → V × V) (w : V) : K → V × V :=
  z + Az j ζ a ((lam j ζ a - lam j ζ b)⁻¹ • (w - ff j ζ b z))
    + Az j ζ b ((lam j ζ b - lam j ζ a)⁻¹ • (w - ff j ζ a z))

lemma S1_add (z z' : K → V × V) : S1 (z + z') = S1 z + S1 z' := by simp [S1, sum_add_distrib]
lemma S2_add (z z' : K → V × V) : S2 (z + z') = S2 z + S2 z' := by simp [S2, sum_add_distrib]
@[simp] lemma S1_Az (a : Dir F K) (x : V) : S1 (Az j ζ a x) = x := by
  rw [S1, Finset.sum_eq_single a.1]
  · simp [Az]
  · intro b _ hb; simp [Az, hb]
  · simp
@[simp] lemma S2_Az (a : Dir F K) (x : V) : S2 (Az j ζ a x) = lam j ζ a • x := by
  rw [S2, Finset.sum_eq_single a.1]
  · simp [Az]
  · intro b _ hb; simp [Az, hb]
  · simp
lemma Az_add (a : Dir F K) (x y : V) : Az j ζ a (x + y) = Az j ζ a x + Az j ζ a y := by
  simp only [Az, ← Pi.single_add, Prod.mk_add_mk, smul_add]
lemma Az_neg (a : Dir F K) (x : V) : Az j ζ a (-x) = - Az j ζ a x := by
  simp only [Az, ← Pi.single_neg, Prod.neg_mk, smul_neg]
lemma Az_zero (a : Dir F K) : Az j ζ a (0:V) = 0 := by simp [Az]
lemma ff_line (a b : Dir F K) (z : K → V × V) (x : V) :
    ff j ζ b (z + Az j ζ a x) = ff j ζ b z + (lam j ζ a - lam j ζ b) • x := by
  simp only [ff, S1_add, S2_add, S1_Az, S2_Az, smul_add, sub_smul]; abel
lemma ff_line_same (a : Dir F K) (z : K → V × V) (x : V) :
    ff j ζ a (z + Az j ζ a x) = ff j ζ a z := by rw [ff_line]; simp
lemma S1_Ca (a : Dir F K) (z : K → V × V) : S1 (Ca j ζ a z) = 0 := by simp [Ca, S1_add]
lemma S2_Ca (a : Dir F K) (z : K → V × V) : S2 (Ca j ζ a z) = ff j ζ a z := by
  simp [Ca, S2_add, ff, sub_eq_add_neg]
lemma Ca_line (a : Dir F K) (z : K → V × V) (x : V) : Ca j ζ a (z + Az j ζ a x) = Ca j ζ a z := by
  simp only [Ca, S1_add, S1_Az, neg_add, Az_add, Az_neg]; abel
lemma Ca_of_S1 (a : Dir F K) {z : K → V × V} (h : S1 z = 0) : Ca j ζ a z = z := by
  simp [Ca, h, Az_zero]
lemma Cp_comm (a b : Dir F K) (z : K → V × V) (w : V) : Cp j ζ a b z w = Cp j ζ b a z w := by
  simp only [Cp]; abel
lemma Cp_line {a b : Dir F K} (h : lam j ζ a ≠ lam j ζ b) (z : K → V × V) (x w : V) :
    Cp j ζ a b (z + Az j ζ a x) w = Cp j ζ a b z w := by
  have h' : lam j ζ a - lam j ζ b ≠ 0 := sub_ne_zero.2 h
  have e : (lam j ζ a - lam j ζ b)⁻¹ • (w - ff j ζ b (z + Az j ζ a x)) =
      (lam j ζ a - lam j ζ b)⁻¹ • (w - ff j ζ b z) + -x := by
    rw [ff_line, ← sub_sub, smul_sub _ (w - ff j ζ b z), smul_smul, inv_mul_cancel₀ h', one_smul, sub_eq_add_neg]
  rw [Cp, e, ff_line_same, Az_add, Az_neg, Cp]; abel
lemma S2_Cp {a b : Dir F K} (h : lam j ζ a ≠ lam j ζ b) (z : K → V × V) (w : V) :
    S2 (Cp j ζ a b z w) = w := by
  have h' : lam j ζ a - lam j ζ b ≠ 0 := sub_ne_zero.2 h
  have e : (lam j ζ b - lam j ζ a)⁻¹ = -(lam j ζ a - lam j ζ b)⁻¹ := by rw [← neg_sub, inv_neg]
  simp only [Cp, S2_add, S2_Az, e, ff]
  have : lam j ζ a = (lam j ζ a - lam j ζ b) + lam j ζ b := by ring
  set d := lam j ζ a - lam j ζ b
  set l := lam j ζ b
  rw [this]
  match_scalars <;> field_simp <;> ring

variable {j ζ}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz
lemma lam_inj : Function.Injective (lam (F := F) j ζ) := by
  rintro ⟨i, d⟩ ⟨i', d'⟩ h
  simp only [lam] at h
  have hd : (d : F) = d' := by
    by_contra hd
    have h0 : (d' : F) - d ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
    apply hz (((d' : F) - d)⁻¹ • (i - i'))
    rw [map_smul, map_sub]
    have : j i - j i' = ((d':F) - d) • ζ := by rw [sub_smul]; linear_combination h
    rw [this, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have hd' : d = d' := Units.ext hd
  subst hd'
  have : i = i' := hj (add_right_cancel h)
  rw [this]

/-- all unordered pairs of directions that are equal or in distinct rows -/
def TT (F K : Type) [Field F] [Fintype F] [Fintype K] : Finset (Sym2 (Dir F K)) :=
  univ.filter fun e => ∃ a b : Dir F K, e = s(a, b) ∧ (a = b ∨ a.1 ≠ b.1)
omit hj hz in
variable (j ζ) in
def cs (e : Sym2 (Dir F K)) (z : K → V × V) (w : V) : K → V × V :=
  Sym2.lift ⟨fun a b => if a = b then Ca j ζ a z else Cp j ζ a b z w, fun a b => by
    by_cases h : a = b
    · simp [h]
    · simp only [h, Ne.symm h, if_false]; exact Cp_comm _ _ _ _ _ _⟩ e
omit hj hz in
lemma cs_diag (a : Dir F K) (z : K → V × V) (w : V) : cs j ζ s(a, a) z w = Ca j ζ a z := by simp [cs]
omit hj hz in
lemma cs_pair {a b : Dir F K} (h : a ≠ b) (z : K → V × V) (w : V) :
    cs j ζ s(a, b) z w = Cp j ζ a b z w := by simp [cs, h]
variable (j ζ) in
omit hj hz in
def Reg (z : K → V × V) (w : V) : Prop := S1 z ≠ 0 ∧ ∀ g, w ≠ ff j ζ g z
omit hj hz in
lemma mem_TT_diag (a : Dir F K) : s(a, a) ∈ TT F K :=
  mem_filter.2 ⟨mem_univ _, a, a, rfl, Or.inl rfl⟩
omit hj hz in
lemma mem_TT_pair {a b : Dir F K} (h : a.1 ≠ b.1) : s(a, b) ∈ TT F K :=
  mem_filter.2 ⟨mem_univ _, a, b, rfl, Or.inr h⟩

lemma cs_mem {z : K → V × V} {w : V} (hr : Reg j ζ z w) {e : Sym2 (Dir F K)} (he : e ∈ TT F K)
    (g : Dir F K) : g ∈ e ↔ ((cs j ζ e z w - z) g.1).1 ≠ 0 ∧
      ((cs j ζ e z w - z) g.1).2 = lam j ζ g • ((cs j ζ e z w - z) g.1).1 := by
  have li := lam_inj hj hz
  have sm : ∀ {a : Dir F K} {y : V}, y ≠ 0 → lam j ζ a • y = lam j ζ g • y → g = a := by
    intro a y hy h
    have : (lam j ζ a - lam j ζ g) • y = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (li (sub_eq_zero.1 h)).symm
    · exact absurd h hy
  obtain ⟨a, b, rfl, hab⟩ := (mem_filter.1 he).2
  by_cases h : a = b
  · subst h; rw [cs_diag]
    have : Ca j ζ a z - z = Az j ζ a (-S1 z) := by simp [Ca]
    rw [this]; have hs : -S1 z ≠ 0 := neg_ne_zero.2 hr.1
    simp only [Sym2.mem_iff, or_self]
    constructor
    · rintro rfl; simp [Az, hr.1]
    · rintro ⟨h1, h2⟩
      by_cases hg : g.1 = a.1
      · simp only [Az, hg, Pi.single_eq_same] at h1 h2; exact sm h1 h2
      · simp [Az, hg] at h1
  · have hab := hab.resolve_left h
    rw [cs_pair h]
    have hl : lam j ζ a - lam j ζ b ≠ 0 := sub_ne_zero.2 (li.ne h)
    have hl' : lam j ζ b - lam j ζ a ≠ 0 := sub_ne_zero.2 (li.ne (Ne.symm h))
    set ya := (lam j ζ a - lam j ζ b)⁻¹ • (w - ff j ζ b z) with hya
    set yb := (lam j ζ b - lam j ζ a)⁻¹ • (w - ff j ζ a z) with hyb
    have ha0 : ya ≠ 0 := smul_ne_zero (inv_ne_zero hl) (sub_ne_zero.2 (hr.2 b))
    have hb0 : yb ≠ 0 := smul_ne_zero (inv_ne_zero hl') (sub_ne_zero.2 (hr.2 a))
    have : Cp j ζ a b z w - z = Az j ζ a ya + Az j ζ b yb := by simp only [Cp]; abel
    rw [this, Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · simp [Az, hab, ha0]
      · simp [Az, Ne.symm hab, hb0]
    · rintro ⟨h1, h2⟩
      by_cases hg : g.1 = a.1
      · left; simp [Az, hg, hab] at h1 h2; exact sm h1 h2
      · by_cases hg' : g.1 = b.1
        · right; simp [Az, hg', Ne.symm hab] at h1 h2; exact sm h1 h2
        · simp [Az, hg, hg'] at h1

lemma cs_injOn {z : K → V × V} {w : V} (hr : Reg j ζ z w) :
    Set.InjOn (fun e => cs j ζ e z w) (TT F K : Set (Sym2 (Dir F K))) := by
  intro e he e' he' h
  apply Sym2.ext; intro g
  rw [cs_mem hj hz hr he, cs_mem hj hz hr he']; simp only at h; rw [h]

/-- moving along the direction `a` moves every mark not involving `a` injectively -/
lemma cs_line_inj {a : Dir F K} {e : Sym2 (Dir F K)} (he : e ∈ TT F K) (ha : a ∉ e)
    (z : K → V × V) (w : V) : Function.Injective fun x : V => cs j ζ e (z + Az j ζ a x) w := by
  have li := lam_inj hj hz
  have sm : ∀ {b : Dir F K} {x y : V}, b ≠ a → (lam j ζ a - lam j ζ b) • x = (lam j ζ a - lam j ζ b) • y → x = y :=
    fun hb h => (smul_right_injective V (sub_ne_zero.2 (li.ne hb.symm))) h
  intro x y h
  obtain ⟨b, c, rfl, hbc⟩ := (mem_filter.1 he).2
  simp only [Sym2.mem_iff, not_or] at ha
  by_cases hb : b = c
  · subst hb; simp only [cs_diag] at h
    have := congrArg S2 h; rw [S2_Ca, S2_Ca, ff_line, ff_line] at this
    exact sm (Ne.symm ha.1) (add_left_cancel this)
  · have hbc := hbc.resolve_left hb
    simp only [cs_pair hb] at h
    have hl : lam j ζ b - lam j ζ c ≠ 0 := sub_ne_zero.2 (li.ne hb)
    have hl' : lam j ζ c - lam j ζ b ≠ 0 := sub_ne_zero.2 (li.ne (Ne.symm hb))
    by_cases hc : c.1 = a.1
    · have h1 := congrArg Prod.fst (congrFun h b.1)
      have hba : b.1 ≠ a.1 := fun h => hbc (h.trans hc.symm)
      simp only [Cp, Az, Pi.add_apply, Pi.single_eq_same, Prod.fst_add, Pi.single_eq_of_ne hbc,
        Pi.single_eq_of_ne hba, Prod.fst_zero, add_zero] at h1
      have h2 := smul_right_injective V (inv_ne_zero hl) (add_left_cancel h1)
      have h3 := sub_right_injective h2
      change ff j ζ c (z + Az j ζ a x) = ff j ζ c (z + Az j ζ a y) at h3
      rw [ff_line, ff_line] at h3; exact sm (Ne.symm ha.2) (add_left_cancel h3)
    · have h1 := congrArg Prod.fst (congrFun h c.1)
      simp only [Cp, Az, Pi.add_apply, Pi.single_eq_same, Prod.fst_add, Pi.single_eq_of_ne (Ne.symm hbc),
        Pi.single_eq_of_ne hc, Prod.fst_zero, add_zero] at h1
      have h2 := smul_right_injective V (inv_ne_zero hl') (add_left_cancel h1)
      have h3 := sub_right_injective h2
      change ff j ζ b (z + Az j ζ a x) = ff j ζ b (z + Az j ζ a y) at h3
      rw [ff_line, ff_line] at h3; exact sm (Ne.symm ha.1) (add_left_cancel h3)

/-- marks of the line `a` are unchanged along it -/
lemma cs_line_eq {a : Dir F K} {e : Sym2 (Dir F K)} (ha : a ∈ e)
    (z : K → V × V) (x w : V) : cs j ζ e (z + Az j ζ a x) w = cs j ζ e z w := by
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 ha
  by_cases h : a = b
  · subst h; rw [cs_diag, cs_diag, Ca_line]
  · rw [cs_pair h, cs_pair h, Cp_line _ _ ((lam_inj hj hz).ne h)]

lemma S2_cs {a b : Dir F K} (h : a ≠ b) (z : K → V × V) (w : V) : S2 (cs j ζ s(a,b) z w) = w := by
  rw [cs_pair h, S2_Cp _ _ ((lam_inj hj hz).ne h)]

/-- few points of a line are irregular -/
lemma irreg_line (a : Dir F K) (z : K → V × V) (hz0 : S1 z = 0) (w : V) (hw : w ≠ ff j ζ a z) :
    (univ.filter fun x : V => ¬ Reg j ζ (z + Az j ζ a x) w).card ≤ Fintype.card (Dir F K) := by
  rw [← Finset.card_univ (α := Dir F K)]
  refine card_le_of_cover _ _ (fun x g => (g = a ∧ x = 0) ∨ (g ≠ a ∧ w = ff j ζ g (z + Az j ζ a x))) ?_ ?_
  · intro x hx
    simp only [Reg, not_and_or, not_not, mem_filter, mem_univ, true_and, not_forall, S1_add, hz0, S1_Az, zero_add] at hx
    rcases hx with h | ⟨g, hg⟩
    · exact ⟨a, mem_univ _, Or.inl ⟨rfl, h⟩⟩
    · refine ⟨g, mem_univ _, Or.inr ⟨?_, hg⟩⟩
      rintro rfl; rw [ff_line_same] at hg; exact hw hg
  · rintro g _ x _ y _ (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · rw [h2, h4]
    · exact absurd h1 h3
    · exact absurd h3 h1
    · rw [ff_line] at h2 h4
      have := add_left_cancel (h2.symm.trans h4)
      exact smul_right_injective V (sub_ne_zero.2 ((lam_inj hj hz).ne h1.symm)) this
end
end geom
end KG

namespace KG
open Finset Classical

lemma match_const (k mm : ℕ) (hk : 1 ≤ k) (hmm : 1 ≤ mm) {c b z ξ : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hz : 0 ≤ z) (hξ : 0 < ξ) : ∃ s M0 : ℕ, 0 < s ∧ ∀ M N : ℕ, M0 ≤ M → 0 < N → 0 < M →
      Pj k (c / N) (s*N) * (b*N) + s / ((mm * M : ℕ) : ℝ) * ((1/√M) * (Real.exp (2 * k * s) *
        (z*N*M + 2 * k^2 * s * (b*N) * ((mm*M:ℕ):ℝ))) + (b*N) / (1/√M)) ≤ ξ * N ∨ (N < 2 * k * (⌈c⌉₊+1)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ mm := by exact_mod_cast hmm
  set y := ξ / (2 * b) with hy
  have hy0 : 0 < y := by positivity
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / (y^(2*k) * (k * c)))
  have hs0 : 0 < s := by
    have : (0:ℝ) < s := lt_trans (by positivity) hs
    exact_mod_cast this
  set A : ℝ := s * (Real.exp (2*k*s) * (z + 2*k^2*s*b*mm) + b) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((2 * A / ξ)^2)
  refine ⟨s, M0, hs0, fun M N hM hN hM' => ?_⟩
  by_cases hNk : N < 2 * k * (⌈c⌉₊+1)
  · exact Or.inr hNk
  left; push Not at hNk
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hMr : (0:ℝ) < M := by exact_mod_cast hM'
  have hcN : 2 * k * c ≤ N := by
    have h1 : ((2 * k * (⌈c⌉₊+1) : ℕ):ℝ) ≤ N := by exact_mod_cast hNk
    push_cast at h1
    have h2 := Nat.le_ceil c
    nlinarith
  have hkt : k * (c/N) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hNr]; linarith
  obtain ⟨P0, P1⟩ := Pj_bd hk (by positivity : 0 < c/N) hkt (s*N)
  have hP : Pj k (c/N) (s*N) ≤ y := by
    by_contra h; push Not at h
    have e : (k:ℝ) * ((s*N:ℕ):ℝ) * (c/N) = k * s * c := by push_cast; field_simp
    rw [e] at P1
    have h3 : y^(2*k) < Pj k (c/N) (s*N) ^ (2*k) := pow_lt_pow_left₀ h hy0.le (by omega)
    have h4 : 1 < y^(2*k) * (k*c) * s := by
      rwa [div_lt_iff₀ (by positivity), mul_comm] at hs
    have h5 : 0 < y^(2*k) := by positivity
    have h6 : (0:ℝ) < 1 + k*s*c := by positivity
    nlinarith [mul_lt_mul_of_pos_right h3 h6]
  have hsq : 0 < √(M:ℝ) := Real.sqrt_pos.2 hMr
  have hsq2 : √(M:ℝ) * √M = M := Real.mul_self_sqrt hMr.le
  have hAs : A / √M ≤ ξ / 2 := by
    rw [div_le_iff₀ hsq]
    have : 2 * A / ξ < √M := by
      rw [Real.lt_sqrt (by positivity)]; exact hM0.trans_le (by exact_mod_cast hM)
    rw [div_lt_iff₀ hξ] at this; linarith
  have e2 : s / ((mm * M : ℕ) : ℝ) * ((1/√M) * (Real.exp (2 * k * s) *
        (z*N*M + 2 * k^2 * s * (b*N) * ((mm*M:ℕ):ℝ))) + (b*N) / (1/√M)) = (A / √M) * (N / mm) := by
    have hq : (M:ℝ) = √(M:ℝ)^2 := by rw [sq]; exact hsq2.symm
    rw [hA]; push_cast
    generalize Real.exp (2 * k * s) = ee
    generalize √(M:ℝ) = q at hsq hq ⊢
    rw [hq]; field_simp
  rw [e2]
  have h7 : (N:ℝ) / mm ≤ N := div_le_self hNr.le hm'
  have h8 : Pj k (c/N) (s*N) * (b*N) ≤ y * (b*N) := by gcongr
  have h9 : y * (b*N) = ξ/2 * N := by rw [hy]; field_simp
  have h10 : A / √M * (N / mm) ≤ ξ/2 * N := by gcongr
  linarith

section gen
variable {F L K V H Kp : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2]
  [Fintype H] [Fintype Kp]
variable (j : K →ₗ[F] L) (ζ : L) (κ0 : Kp)

/-- vertices of the two point-line hypergraphs -/
noncomputable def vv : H × (K → V × V) × Kp × V → Option (Dir F K) → H × (K → V × V) × Kp × V
  | (η, z, _, _), none => (η, z, κ0, 0)
  | (η, z, κ, w), some a => (η, Ca j ζ a z, κ, w)

variable {j ζ κ0}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz
lemma Ca_inj2 {a b : Dir F K} (hab : a ≠ b) {z z' : K → V × V} (h1 : Ca j ζ a z = Ca j ζ a z')
    (h2 : Ca j ζ b z = Ca j ζ b z') : z = z' := by
  have e1 : ff j ζ a z = ff j ζ a z' := by rw [← S2_Ca, ← S2_Ca, h1]
  have e2 : ff j ζ b z = ff j ζ b z' := by rw [← S2_Ca, ← S2_Ca, h2]
  have e3 : S1 z = S1 z' := by
    have : (lam j ζ b - lam j ζ a) • S1 z = (lam j ζ b - lam j ζ a) • S1 z' := by
      simp only [ff] at e1 e2; rw [sub_smul, sub_smul]
      have := congrArg₂ (· - ·) e1 e2; simp only [sub_sub_sub_cancel_left] at this; exact this
    exact smul_right_injective V (sub_ne_zero.2 ((lam_inj hj hz).ne hab.symm)) this
  simp only [Ca, e3] at h1; exact add_right_cancel h1

lemma vv_lin (e e' : H × (K → V × V) × Kp × V) (i i' : Option (Dir F K)) (hii : i ≠ i')
    (h1 : vv j ζ κ0 e i = vv j ζ κ0 e' i) (h2 : vv j ζ κ0 e i' = vv j ζ κ0 e' i') : e = e' := by
  obtain ⟨η, z, κ, w⟩ := e; obtain ⟨η', z', κ', w'⟩ := e'
  rcases i with _ | a <;> rcases i' with _ | b <;> simp only [vv, Prod.mk.injEq] at h1 h2 ⊢
  · exact absurd rfl hii
  · exact ⟨h1.1, h1.2.1, h2.2.2⟩
  · exact ⟨h1.1, h2.2.1, h1.2.2⟩
  · exact ⟨h1.1, Ca_inj2 hj hz (fun h => hii (by rw [h])) h1.2.1 h2.2.1, h1.2.2⟩
omit hj hz

lemma sum_line (a : Dir F K) (g : (K → V × V) → ℝ) (z0 : K → V × V) (h0 : S1 z0 = 0) :
    ∑ z, g z * ind (Ca j ζ a z = z0) = ∑ x : V, g (z0 + Az j ζ a x) := by
  have : ∀ z, g z * ind (Ca j ζ a z = z0) = if Ca j ζ a z = z0 then g z else 0 := by
    intro z; unfold ind; split_ifs <;> simp
  simp only [this]; rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun x _ => z0 + Az j ζ a x) ?_ ?_ ?_ ?_
  · intro x _; rw [mem_filter]; exact ⟨mem_univ _, by rw [Ca_line, Ca_of_S1 _ _ _ h0]⟩
  · intro x _ y _ h; have := congrArg S1 (add_left_cancel h); simpa using this
  · intro z hz; refine ⟨S1 z, mem_univ _, ?_⟩
    rw [← (mem_filter.1 hz).2, Ca, Az_neg]; abel
  · intro _ _; rfl

/-- edges at a point vertex and at a line vertex -/
lemma sum_vv_none (g : H × (K → V × V) × Kp × V → ℝ) (η : H) (z : K → V × V) :
    ∑ e, g e * ind (vv j ζ κ0 e none = (η, z, κ0, 0)) = ∑ κ, ∑ w, g (η, z, κ, w) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single η, Finset.sum_eq_single z]
  · simp [vv, ind]
  · intro z' _ h; simp [vv, ind, h]
  · simp
  · intro z' _ h; simp [vv, ind, h]
  · simp
lemma sum_vv_some (g : H × (K → V × V) × Kp × V → ℝ) (a : Dir F K) (η : H) (z0 : K → V × V)
    (κ : Kp) (w : V) (h0 : S1 z0 = 0) :
    ∑ e, g e * ind (vv j ζ κ0 e (some a) = (η, z0, κ, w)) = ∑ x : V, g (η, z0 + Az j ζ a x, κ, w) := by
  rw [← sum_line a (fun z => g (η, z, κ, w)) z0 h0]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single η]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single κ, Finset.sum_eq_single w]
    · simp [vv, ind]
    · intro z' _ h; simp [vv, ind, h]
    · simp
    · intro z' _ h; simp [vv, ind, h]
    · simp
  · intro z' _ h; simp [vv, ind, h]
  · simp

lemma S1_surj : Function.Surjective (S1 : (K → V × V) → V) := by
  intro x; exact ⟨Pi.single 0 (x, 0), by rw [S1, Finset.sum_eq_single 0]; · simp
                                         · intro b _ hb; simp [hb]
                                         · simp⟩
def S1h : (K → V × V) →+ V := ⟨⟨S1, by simp [S1]⟩, fun a b => S1_add a b⟩

/-- the number of points on the hyperplane `S1 = 0` -/
lemma card_ker : ((univ.filter fun z : K → V × V => S1 z = 0).card : ℝ) * Fintype.card V =
    Fintype.card (K → V × V) := by
  have := card_fib (S1h (K := K) (V := V)) S1_surj {0}
  simp only [mem_singleton, Finset.card_singleton, mul_one] at this
  exact_mod_cast this

end gen

/-- Number of offers (divided by `N`) and threshold on `M`. -/
def GoodPar (k mm : ℕ) (c C ξ : ℝ) (s M0 : ℕ) : Prop :=
  ∀ M N : ℕ, M0 ≤ M → 0 < N → 0 < M →
      Pj k (c / N) (s*N) * ((1 + k*mm)*N) + s / ((mm * M : ℕ) : ℝ) * ((1/√M) * (Real.exp (2 * k * s) *
        (((1+k*mm)*(C+mm^2))*N*M + 2 * k^2 * s * ((1+k*mm)*N) * ((mm*M:ℕ):ℝ))) + ((1+k*mm)*N) / (1/√M)) ≤ ξ * N
        ∨ (N < 2 * k * (⌈c⌉₊+1))
lemma exists_goodPar (k mm : ℕ) (hk : 1 ≤ k) (hmm : 1 ≤ mm) {c C ξ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hξ : 0 < ξ) : ∃ s M0, 0 < s ∧ GoodPar k mm c C ξ s M0 :=
  match_const k mm hk hmm hc (by positivity) (by positivity) hξ

section gen2
variable {F L K V H Kp : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2]
  [Fintype H] [Fintype Kp] [Nonempty H] [Nonempty Kp]
variable {j : K →ₗ[F] L} {ζ : L} {κ0 : Kp}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz

set_option maxHeartbeats 1000000 in
lemma match_ex {k mm s M0 : ℕ} {c C ξ : ℝ} (hk : Fintype.card (Dir F K) = k) (hk1 : 1 ≤ k)
    (hmm : Fintype.card Kp = mm) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 ≤ C)
    (hpar : GoodPar k mm c C ξ s M0) (hM : M0 ≤ Fintype.card V) (hM4 : 4 * k ≤ Fintype.card V)
    (hN : mm * Fintype.card V ≤ Fintype.card H * Fintype.card (K → V × V))
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsP μ)
    (El : Ω → H × (K → V × V) × Kp × V → Prop)
    (V0 : Ω → Finset (Option (Dir F K) × (H × (K → V × V) × Kp × V)))
    (hV : ∀ ω e, El ω e → ∀ i, (i, vv j ζ κ0 e i) ∈ V0 ω)
    (h0 : ∀ ω x, (none, x) ∈ V0 ω → x.2.2 = (κ0, 0))
    (h1 : ∀ ω a x, (some a, x) ∈ V0 ω → S1 x.2.1 = 0)
    (hp : ∀ η z, S1 z ≠ 0 → Ex μ (fun ω => ind ((none, (η, z, κ0, 0)) ∈ V0 ω) *
        (∑ κ, ∑ w, ind (El ω (η, z, κ, w)) - c * (mm * Fintype.card V))^2) ≤ C * Fintype.card V)
    (hl : ∀ a η z κ w, S1 z = 0 → w ≠ ff j ζ a z → Ex μ (fun ω => ind ((some a, (η, z, κ, w)) ∈ V0 ω) *
        (∑ x : V, ind (El ω (η, z + Az j ζ a x, κ, w)) - c * (mm * Fintype.card V))^2) ≤ C * Fintype.card V) :
    Ex μ (fun ω => Ex (unif (Fin (s * (Fintype.card H * Fintype.card (K → V × V))) → H × (K → V × V) × Kp × V))
      (fun o => ((live (V0 ω) (Mt (vv j ζ κ0) (El ω) _ o)).card : ℝ))) ≤
      ξ * (Fintype.card H * Fintype.card (K → V × V) : ℕ) := by
  set M := Fintype.card V with hMd
  set nZ := Fintype.card (K → V × V) with hnZ
  set N := Fintype.card H * nZ with hNd
  have hM0 : 0 < M := Fintype.card_pos
  have hmm1 : 1 ≤ mm := by rw [← hmm]; exact Fintype.card_pos
  have hN0 : 0 < N := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  have hmr : (1:ℝ) ≤ mm := by exact_mod_cast hmm1
  have hE : Fintype.card (H × (K → V × V) × Kp × V) = N * (mm * M) := by
    simp only [Fintype.card_prod, hmm, hNd, ← hMd, ← hnZ]; ring
  have hker := card_ker (K := K) (V := V)
  rw [← hMd, ← hnZ] at hker
  set kr : ℝ := ((univ.filter fun z : K → V × V => S1 z = 0).card : ℝ) with hkr
  have hNr' : (N:ℝ) = Fintype.card H * (kr * M) := by rw [hker, hNd]; push_cast; rfl
  have hsumker : ∑ z : K → V × V, ind (S1 z = 0) = kr := by rw [sum_ind]
  -- degree bound
  have hΔ : ∀ u : Option (Dir F K) × (H × (K → V × V) × Kp × V),
      ∑ e, ind (vv j ζ κ0 e u.1 = u.2) ≤ ((mm * M : ℕ) : ℝ) := by
    rintro ⟨i, η, z, κ, w⟩; push_cast
    rcases i with _ | a
    · by_cases h : κ = κ0 ∧ w = 0
      · obtain ⟨rfl, rfl⟩ := h
        have := sum_vv_none (j := j) (ζ := ζ) (κ0 := κ) (fun _ => (1:ℝ)) η z
        simp only [one_mul] at this
        rw [this]; simp [hmm, hMd]
      · rw [Finset.sum_eq_zero]; · positivity
        rintro ⟨η', z', κ', w'⟩ _; apply ind_false; simp only [vv, Prod.mk.injEq]; tauto
    · by_cases h : S1 z = 0
      · have := sum_vv_some (j := j) (ζ := ζ) (κ0 := κ0) (fun _ => (1:ℝ)) a η z κ w h
        simp only [one_mul] at this
        rw [this]; simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← hMd]; nlinarith
      · rw [Finset.sum_eq_zero]; · positivity
        rintro ⟨η', z', κ', w'⟩ _; apply ind_false; simp only [vv, Prod.mk.injEq]
        rintro ⟨-, h', -⟩; exact h (h' ▸ S1_Ca _ _ _ _)
  -- summing a bound over possible vertices
  have hsum : ∀ (Q : Ω → Option (Dir F K) × (H × (K → V × V) × Kp × V) → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ η z, Ex μ (fun ω => ind ((none, (η, z, κ0, 0)) ∈ V0 ω) * Q ω (none, (η, z, κ0, 0))) ≤ A + B * ind (S1 z = 0)) →
      (∀ a η z κ w, S1 z = 0 → Ex μ (fun ω => ind ((some a, (η, z, κ, w)) ∈ V0 ω) * Q ω (some a, (η, z, κ, w)))
        ≤ A + B * ind (w = ff j ζ a z)) →
      Ex μ (fun ω => ∑ u ∈ V0 ω, Q ω u) ≤ (1 + k * mm) * N * (A + B / M) := by
    intro Q A B hA hB hq0 hq1
    have e1 : ∀ ω, ∑ u ∈ V0 ω, Q ω u = ∑ u, ind (u ∈ V0 ω) * Q ω u := by
      intro ω; simp [ind, Finset.sum_ite_mem]
    simp only [e1]
    rw [Ex_sum, Fintype.sum_prod_type, Fintype.sum_option]
    have b0 : ∑ x : H × (K → V × V) × Kp × V, Ex μ (fun ω => ind ((none, x) ∈ V0 ω) * Q ω (none, x)) ≤
        N * (A + B / M) := by
      calc _ ≤ ∑ x : H × (K → V × V) × Kp × V, (A + B * ind (S1 x.2.1 = 0)) * ind (vv j ζ κ0 x none = x) := by
            refine Finset.sum_le_sum ?_
            rintro ⟨η, z, κ, w⟩ _
            by_cases h : κ = κ0 ∧ w = 0
            · obtain ⟨rfl, rfl⟩ := h
              have hvv : vv j ζ κ (η, z, κ, 0) none = (η, z, κ, 0) := rfl
              rw [ind_true hvv, mul_one]; exact hq0 η z
            · have : ∀ ω, ind ((none, (η, z, κ, w)) ∈ V0 ω) = 0 := fun ω => ind_false fun h' =>
                h (by have := h0 ω _ h'; simpa [Prod.ext_iff] using this)
              simp only [this, zero_mul]
              rw [Ex_const hμ]
              exact mul_nonneg (add_nonneg hA (mul_nonneg hB (ind_nonneg _))) (ind_nonneg _)
        _ = ∑ η : H, ∑ z : K → V × V, (A + B * ind (S1 z = 0)) := by
            simp only [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_eq_single κ0, Finset.sum_eq_single 0]
            · simp [vv, ind]
            · intro w _ h; simp [vv, ind, Ne.symm h]
            · simp
            · intro w _ h; simp [vv, ind, Ne.symm h]
            · simp
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsumker, sum_const, card_univ, nsmul_eq_mul]
            rw [hNr', ← hnZ, ← hker]; field_simp
    have b1 : ∀ a, ∑ x : H × (K → V × V) × Kp × V, Ex μ (fun ω => ind ((some a, x) ∈ V0 ω) * Q ω (some a, x)) ≤
        mm * (N * (A + B / M)) := by
      intro a
      calc _ ≤ ∑ x : H × (K → V × V) × Kp × V, ind (S1 x.2.1 = 0) * (A + B * ind (x.2.2.2 = ff j ζ a x.2.1)) := by
            refine Finset.sum_le_sum ?_
            rintro ⟨η, z, κ, w⟩ _
            by_cases h : S1 z = 0
            · simp only [ind_true h, one_mul]; exact hq1 a η z κ w h
            · have : ∀ ω, ind ((some a, (η, z, κ, w)) ∈ V0 ω) = 0 := fun ω => ind_false fun h' => h (h1 ω a _ h')
              simp only [this, zero_mul, ind_false h]; rw [Ex_const hμ]
        _ = ∑ η : H, ∑ z : K → V × V, ind (S1 z = 0) * (mm * (M * A + B)) := by
            simp only [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun z _ => ?_
            simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hmm, ← hMd]
            have : ∑ i : V, ind (i = ff j ζ a z) = 1 := by simp [ind]
            rw [this, mul_one]; try ring
        _ = _ := by
            simp only [← Finset.sum_mul, hsumker, sum_const, card_univ, nsmul_eq_mul]
            rw [hNr']; field_simp
    have b2 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Dir F K))) => b1 a
    rw [sum_const, card_univ, hk, nsmul_eq_mul] at b2
    calc _ ≤ N * (A + B/M) + k * (mm * (N * (A + B / M))) := add_le_add b0 b2
      _ = _ := by ring
  -- number of vertices
  have hcard : Ex μ (fun ω => ((V0 ω).card : ℝ)) ≤ (1 + k * mm) * N := by
    have := hsum (fun _ _ => 1) 1 0 zero_le_one le_rfl (fun η z => by
        simp only [mul_one, zero_mul, add_zero]
        calc _ ≤ Ex μ (fun _ => (1:ℝ)) := Ex_mono hμ fun ω => ind_le_one _
          _ = 1 := Ex_const hμ _) (fun a η z κ w _ => by
        simp only [mul_one, zero_mul, add_zero]
        calc _ ≤ Ex μ (fun _ => (1:ℝ)) := Ex_mono hμ fun ω => ind_le_one _
          _ = 1 := Ex_const hμ _)
    simpa using this
  have dg0 : ∀ ω u, dg (vv j ζ κ0) (El ω) (fun _ => none) u =
      ∑ e, ind (El ω e) * ind (vv j ζ κ0 e u.1 = u.2) := by
    intro ω u; rw [dg, act, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by by_cases h : El ω e <;> simp [acc, h, ind]
  set D : ℝ := c * ((mm * M : ℕ):ℝ) with hD
  have hDe : D = c * (mm * M) := by rw [hD]; push_cast; rfl
  have hbig : ∀ ω u, (dg (vv j ζ κ0) (El ω) (fun _ => none) u - D)^2 ≤ (mm * M)^2 := by
    intro ω u
    have a1 : 0 ≤ dg (vv j ζ κ0) (El ω) (fun _ => none) u := dg_nonneg _ _
    have a2 : dg (vv j ζ κ0) (El ω) (fun _ => none) u ≤ mm * M := by
      rw [dg0]
      refine le_trans (Finset.sum_le_sum fun e _ => mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)) ?_
      have := hΔ u; push_cast at this; exact this
    have a3 : 0 ≤ D := by positivity
    have a4 : D ≤ mm * M := by rw [hDe]; exact mul_le_of_le_one_left (by positivity) hc1
    apply sq_le_sq'  <;> linarith
  have hZ : Ex μ (fun ω => Zp (vv j ζ κ0) (El ω) (V0 ω) (fun _ => none) D) ≤
      ((1 + k * mm) * (C + mm^2)) * N * M := by
    have := hsum (fun ω u => (dg (vv j ζ κ0) (El ω) (fun _ => none) u - D)^2) (C * M) ((mm*M)^2)
      (by positivity) (by positivity) (fun η z => by
        by_cases h : S1 z = 0
        · rw [ind_true h, mul_one]
          calc _ ≤ Ex μ (fun _ => ((mm:ℝ)*M)^2) := Ex_mono hμ fun ω =>
                (mul_le_of_le_one_left (sq_nonneg _) (ind_le_one _)).trans (hbig ω _)
            _ = (mm*M)^2 := Ex_const hμ _
            _ ≤ _ := le_add_of_nonneg_left (by positivity)
        · rw [ind_false h, mul_zero, add_zero]
          refine le_trans (le_of_eq ?_) (hp η z h)
          congr 1; funext ω; rw [dg0, sum_vv_none, hDe]) (fun a η z κ w h => by
        by_cases h' : w = ff j ζ a z
        · rw [ind_true h', mul_one]
          calc _ ≤ Ex μ (fun _ => ((mm:ℝ)*M)^2) := Ex_mono hμ fun ω =>
                (mul_le_of_le_one_left (sq_nonneg _) (ind_le_one _)).trans (hbig ω _)
            _ = (mm*M)^2 := Ex_const hμ _
            _ ≤ _ := le_add_of_nonneg_left (by positivity)
        · rw [ind_false h', mul_zero, add_zero]
          refine le_trans (le_of_eq ?_) (hl a η z κ w h h')
          congr 1; funext ω; rw [dg0, sum_vv_some _ _ _ _ _ _ h, hDe])
    have e : ∀ ω, Zp (vv j ζ κ0) (El ω) (V0 ω) (fun _ => none) D =
        ∑ u ∈ V0 ω, (dg (vv j ζ κ0) (El ω) (fun _ => none) u - D)^2 := by
      intro ω; unfold Zp live; rw [Finset.filter_true_of_mem fun _ _ => rfl]
    simp only [e]; refine this.trans (le_of_eq ?_); field_simp
  have hkN : 2 * k ≤ N := by nlinarith
  haveI : Nonempty (H × (K → V × V) × Kp × V) := inferInstance
  have hdet : ∀ ω, _ := fun ω => match_det (vv_lin hj hz) (hV ω) (k := k) (N := N) (Δ := mm * M) (s := s) (c := c)
    (lam := 1/√M) hΔ (by rw [Fintype.card_option, hk]) hk1 hE hN hc hc1 hkN
    (by have := Real.sqrt_pos.2 hMr; positivity)
  refine (Ex_mono hμ hdet).trans ?_
  rw [Ex_add, Ex_mul_left, Ex_mul_left, Ex_add, Ex_mul_left, Ex_mul_left, Ex_add]
  have r1 : (fun ω => 2 * (k:ℝ)^2 * s * ((V0 ω).card:ℝ) * ((mm*M:ℕ):ℝ)) =
      fun ω => (2 * (k:ℝ)^2 * s * ((mm*M:ℕ):ℝ)) * ((V0 ω).card:ℝ) := by funext ω; ring
  have r2 : (fun ω => ((V0 ω).card:ℝ) / (1/√M)) = fun ω => (1/(1/√M)) * ((V0 ω).card:ℝ) := by
    funext ω; ring
  rw [r1, r2, Ex_mul_left, Ex_mul_left]
  have hkc : (k:ℝ) * (c/N) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hNr]
    have : (2*k:ℝ) ≤ N := by exact_mod_cast hkN
    have : (1:ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hP0 := (Pj_bd hk1 (by positivity : 0 < c/N) hkc (s*N)).1
  rcases hpar M N hM hN0 hM0 with h | h
  · refine le_trans ?_ h
    have hsq : 0 < √(M:ℝ) := Real.sqrt_pos.2 hMr
    set vc := Ex μ (fun ω => ((V0 ω).card : ℝ))
    set zc := Ex μ (fun ω => Zp (vv j ζ κ0) (El ω) (V0 ω) (fun _ => none) (c * ((mm * M : ℕ):ℝ)))
    have t1 : 2 * (k:ℝ)^2 * s * ((mm*M:ℕ):ℝ) * vc ≤ 2 * k^2 * s * ((1+k*mm)*N) * ((mm*M:ℕ):ℝ) := by
      calc _ ≤ 2 * (k:ℝ)^2 * s * ((mm*M:ℕ):ℝ) * ((1+k*mm)*N) := by gcongr
        _ = _ := by ring
    have t2 : 1/(1/√(M:ℝ)) * vc ≤ ((1+k*mm)*N) / (1/√M) := by
      rw [div_eq_mul_one_div ((1+(k:ℝ)*mm)*N), mul_comm]; gcongr
    gcongr
  · exfalso
    have : ⌈c⌉₊ ≤ 1 := Nat.ceil_le.2 (by simpa using hc1)
    have h3 : 2 * k * (⌈c⌉₊ + 1) ≤ 2 * k * 2 := by gcongr; omega
    nlinarith
end gen2
end KG

namespace KG
open Finset Classical

def bern (q : ℝ) : Bool → ℝ := fun b => if b then q else 1 - q
lemma isP_bern {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsP (bern q) :=
  ⟨fun b => by cases b <;> simp [bern] <;> linarith, by simp [bern]⟩
lemma Ex_bern (q : ℝ) (b : Bool) : Ex (bern q) (fun x => ind (x = b)) = bern q b := by
  cases b <;> simp [Ex, bern, ind]

section tests
variable {P Blk Υ : Type} [Fintype P] [Fintype Blk] [Fintype Υ] [DecidableEq P] [DecidableEq Blk]
abbrev Base (P Blk Υ : Type) := (P → Bool) × ((P → Bool) × (Blk → Υ))
def μb (p α : ℝ) (wt : Blk → Υ → ℝ) : Base P Blk Υ → ℝ :=
  pr (pw fun _ => bern p) (pr (pw fun _ => bern α) (pw wt))
noncomputable def tst (b1 b2 : Bool) (A C : Finset P) (B : Finset Blk) (ev : Blk → Υ → Prop) :
    Base P Blk Υ → ℝ := fun ω =>
  ind (∀ i ∈ A, ω.1 i = b1) * (ind (∀ i ∈ C, ω.2.1 i = b2) * ind (∀ i ∈ B, ev i (ω.2.2 i)))
variable {p α β : ℝ} {wt : Blk → Υ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
  (hw : ∀ i, IsP (wt i))
include hp0 hp1 ha0 ha1 hw
lemma isP_μb : IsP (μb (P := P) p α wt) :=
  (isP_pw fun _ => isP_bern hp0 hp1).pr ((isP_pw fun _ => isP_bern ha0 ha1).pr (isP_pw hw))
omit hp0 hp1 ha0 ha1 hw in
lemma tst_nonneg (b1 b2 : Bool) (A C : Finset P) (B : Finset Blk) (ev : Blk → Υ → Prop) (ω) :
    0 ≤ tst b1 b2 A C B ev ω := mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
omit hp0 hp1 ha0 ha1 hw in
lemma tst_le (b1 b2 : Bool) (A C : Finset P) (B : Finset Blk) (ev : Blk → Υ → Prop) (ω) :
    tst b1 b2 A C B ev ω ≤ 1 :=
  mul_le_one₀ (ind_le_one _) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
    (mul_le_one₀ (ind_le_one _) (ind_nonneg _) (ind_le_one _))
lemma Ex_tst (b1 b2 : Bool) (A C : Finset P) (B : Finset Blk) (ev : Blk → Υ → Prop)
    (hev : ∀ i ∈ B, Ex (wt i) (fun x => ind (ev i x)) = β) :
    Ex (μb p α wt) (tst b1 b2 A C B ev) = bern p b1 ^ A.card * (bern α b2 ^ C.card * β ^ B.card) := by
  unfold tst μb
  rw [Ex_pr_mul (fun m : P → Bool => ind (∀ i ∈ A, m i = b1))
    (fun q : (P → Bool) × (Blk → Υ) => ind (∀ i ∈ C, q.1 i = b2) * ind (∀ i ∈ B, ev i (q.2 i))),
    Ex_pr_mul (fun m : P → Bool => ind (∀ i ∈ C, m i = b2)) (fun q : Blk → Υ => ind (∀ i ∈ B, ev i (q i))),
    Ex_events (fun _ => isP_bern hp0 hp1) A (fun _ x => x = b1) (fun _ _ => Ex_bern _ _),
    Ex_events (fun _ => isP_bern ha0 ha1) C (fun _ x => x = b2) (fun _ _ => Ex_bern _ _),
    Ex_events hw B ev hev]
lemma Ex_tst2 (b1 b2 : Bool) (A C A' C' : Finset P) (B B' : Finset Blk) (ev ev' : Blk → Υ → Prop)
    (hA : Disjoint A A') (hC : Disjoint C C') (hB : Disjoint B B')
    (hev : ∀ i ∈ B, Ex (wt i) (fun x => ind (ev i x)) = β)
    (hev' : ∀ i ∈ B', Ex (wt i) (fun x => ind (ev' i x)) = β) :
    Ex (μb p α wt) (fun ω => tst b1 b2 A C B ev ω * tst b1 b2 A' C' B' ev' ω) =
      (bern p b1 ^ A.card * (bern α b2 ^ C.card * β ^ B.card)) *
      (bern p b1 ^ A'.card * (bern α b2 ^ C'.card * β ^ B'.card)) := by
  have e : (fun ω : Base P Blk Υ => tst b1 b2 A C B ev ω * tst b1 b2 A' C' B' ev' ω) = fun ω =>
      (ind (∀ i ∈ A, ω.1 i = b1) * ind (∀ i ∈ A', ω.1 i = b1)) *
      ((ind (∀ i ∈ C, ω.2.1 i = b2) * ind (∀ i ∈ C', ω.2.1 i = b2)) *
        (ind (∀ i ∈ B, ev i (ω.2.2 i)) * ind (∀ i ∈ B', ev' i (ω.2.2 i)))) := by
    funext ω; unfold tst; ring
  rw [e]; unfold μb
  rw [Ex_pr_mul (fun m : P → Bool => ind (∀ i ∈ A, m i = b1) * ind (∀ i ∈ A', m i = b1))
    (fun q : (P → Bool) × (Blk → Υ) => (ind (∀ i ∈ C, q.1 i = b2) * ind (∀ i ∈ C', q.1 i = b2)) *
      (ind (∀ i ∈ B, ev i (q.2 i)) * ind (∀ i ∈ B', ev' i (q.2 i)))),
    Ex_pr_mul (fun m : P → Bool => ind (∀ i ∈ C, m i = b2) * ind (∀ i ∈ C', m i = b2))
      (fun q : Blk → Υ => ind (∀ i ∈ B, ev i (q i)) * ind (∀ i ∈ B', ev' i (q i))),
    Ex_events2 (fun _ => isP_bern hp0 hp1) A A' hA (fun _ x => x = b1) (fun _ x => x = b1)
      (fun _ _ => Ex_bern _ _) (fun _ _ => Ex_bern _ _),
    Ex_events2 (fun _ => isP_bern ha0 ha1) C C' hC (fun _ x => x = b2) (fun _ x => x = b2)
      (fun _ _ => Ex_bern _ _) (fun _ _ => Ex_bern _ _),
    Ex_events2 hw B B' hB ev ev' hev hev']
  ring
end tests

lemma sq_ind_le {a x y : ℝ} {p : Prop} (h : p → x = y) (ha : 0 ≤ (y - a)^2) :
    ind p * (x - a)^2 ≤ (y - a)^2 := by
  by_cases hp : p
  · rw [ind_true hp, one_mul, h hp]
  · rw [ind_false hp, zero_mul]; exact ha

section m1
variable {F L K V Υ : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [Fintype Υ]
variable (j : K →ₗ[F] L) (ζ : L)

abbrev Pt (K V : Type) := K × (K → V × V)
/-- the first matching: unreserved points without any mark in sight -/
noncomputable def El1 (W0 : Finset V) (ω : Base (Pt K V) (K × V) Υ) (e : K × (K → V × V) × Unit × V) : Prop :=
  e.2.2.2 ∈ W0 ∧ ω.2.1 (e.1, e.2.1) = false ∧ ∀ s ∈ TT F K, ω.1 (e.1, cs j ζ s e.2.1 e.2.2.2) = false
noncomputable def PV1 (W0 : Finset V) (ω : Base (Pt K V) (K × V) Υ) :
    Option (Dir F K) × (K × (K → V × V) × Unit × V) → Prop
  | (none, (h, z, _, w)) => w = 0 ∧ ω.2.1 (h, z) = false ∧ ∀ a : Dir F K, ω.1 (h, Ca j ζ a z) = false
  | (some a, (h, z, _, w)) => S1 z = 0 ∧ w ∈ W0 ∧ ∀ s ∈ TT F K, a ∈ s → ω.1 (h, cs j ζ s z w) = false
noncomputable def V01 (W0 : Finset V) (ω : Base (Pt K V) (K × V) Υ) :=
  univ.filter (PV1 (F := F) j ζ W0 ω)

variable (F K) in
noncomputable def nPr : ℕ := ((TT F K).filter fun e => ¬ e.IsDiag).card
variable (F K) in
noncomputable def nSt : ℕ := 1 + (Fintype.card K - 1) * Fintype.card Fˣ
variable (F K) in
noncomputable def nLn : ℕ := (TT F K).card - nSt F K

lemma card_star (a : Dir F K) : ((TT F K).filter fun e => a ∈ e).card = nSt F K := by
  have h1 : ((TT F K).filter fun e => a ∈ e) =
      (insert a ((univ.erase a.1) ×ˢ (univ : Finset Fˣ))).image (fun b => s(a, b)) := by
    ext e; simp only [mem_filter, mem_image, mem_insert, mem_product, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 h'
      refine ⟨b, ?_, rfl⟩
      obtain ⟨c, d, h2, h3⟩ := (mem_filter.1 h).2
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h3 with h3 | h3
        · exact Or.inl h3.symm
        · exact Or.inr (Ne.symm h3)
      · rcases h3 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr h3
    · rintro ⟨b, h | h, rfl⟩
      · subst h; exact ⟨mem_TT_diag _, by simp⟩
      · exact ⟨mem_TT_pair (Ne.symm h), by simp⟩
  rw [h1, Finset.card_image_of_injective _ (fun b c h => Sym2.congr_right.1 h), Finset.card_insert_of_notMem (by simp),
    Finset.card_product, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Finset.card_univ, nSt]; ring
lemma card_nstar (a : Dir F K) : ((TT F K).filter fun e => a ∉ e).card = nLn F K := by
  have := Finset.card_filter_add_card_filter_not (s := TT F K) (fun e => a ∈ e)
  rw [card_star] at this; unfold nLn; omega
lemma nPr_le [Nonempty K] : nPr F K ≤ nLn F K := by
  have hF : 0 < Fintype.card Fˣ := Fintype.card_pos
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have h1 := Finset.card_filter_add_card_filter_not (s := TT F K) (fun e => e.IsDiag)
  have h2 : ((TT F K).filter fun e => e.IsDiag).card = Fintype.card K * Fintype.card Fˣ := by
    have : ((TT F K).filter fun e => e.IsDiag) = (univ : Finset (Dir F K)).image fun a => s(a, a) := by
      ext e; simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩; induction e with | _ a b => exact ⟨a, by rw [Sym2.mk_isDiag_iff.1 h]⟩
      · rintro ⟨a, rfl⟩; exact ⟨mem_TT_diag a, by simp⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), card_univ, Fintype.card_prod]
  have h3 : nSt F K ≤ Fintype.card K * Fintype.card Fˣ := by
    unfold nSt; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hK; rw [hk]; simp; nlinarith
  unfold nPr nLn; omega

variable {j ζ}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz
lemma irreg_W (z : K → V × V) (h : S1 z ≠ 0) (W : Finset V) :
    (W \ W.filter fun w => Reg j ζ z w).card ≤ Fintype.card (Dir F K) := by
  rw [← Finset.card_univ (α := Dir F K)]
  refine card_le_of_cover _ _ (fun w g => w = ff j ζ g z) ?_ ?_
  · intro w hw
    rw [mem_sdiff] at hw
    by_contra hno; push Not at hno
    exact hw.2 (mem_filter.2 ⟨hw.1, h, fun g => hno g (mem_univ _)⟩)
  · intro g _ x _ y _ h1 h2; rw [h1, h2]

lemma card_marks {z : K → V × V} {w : V} (hr : Reg j ζ z w) (h : K) (T : Finset (Sym2 (Dir F K)))
    (hT : T ⊆ TT F K) : (T.image fun s => (h, cs j ζ s z w)).card = T.card :=
  Finset.card_image_of_injOn fun a ha b hb hab =>
    cs_injOn hj hz hr (hT ha) (hT hb) (Prod.ext_iff.1 hab).2

variable {p α β : ℝ} {wt : K × V → Υ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
  (hw : ∀ i, IsP (wt i))
include hp0 hp1 ha0 ha1 hw

omit hp0 hp1 ha0 ha1 hw

lemma hV_1 (W0 : Finset V) (ω : Base (Pt K V) (K × V) Υ) (e) (he : El1 (F := F) j ζ W0 ω e) (i) :
    (i, vv j ζ () e i) ∈ V01 (F := F) j ζ W0 ω := by
  obtain ⟨h, z, κ, w⟩ := e
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases i with _ | a
  · exact ⟨rfl, he.2.1, fun a => by have := he.2.2 _ (mem_TT_diag a); rwa [cs_diag] at this⟩
  · refine ⟨S1_Ca _ _ _ _, he.1, fun s hs ha => ?_⟩
    simp only [Ca]; rw [cs_line_eq hj hz ha]; exact he.2.2 s hs
end m1
end KG

namespace KG
open Finset Classical
section m1
variable {F L K V Υ : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [Fintype Υ]
variable {j : K →ₗ[F] L} {ζ : L}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz
variable {p α β : ℝ} {wt : K × V → Υ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
  (hw : ∀ i, IsP (wt i))
include hp0 hp1 ha0 ha1 hw
set_option maxHeartbeats 600000 in
lemma hp_1 (W0 : Finset V) (cc : ℝ) (hW1 : (W0.card:ℝ) * (1-p)^(nPr F K) ≤ cc * Fintype.card V)
    (hW2 : cc * Fintype.card V ≤ (W0.card + 1 : ℝ) * (1-p)^(nPr F K))
    (η : K) (z : K → V × V) (h : S1 z ≠ 0) :
    Ex (μb p α wt) (fun ω => ind ((none, (η, z, (), 0)) ∈ V01 (F := F) j ζ W0 ω) *
        (∑ κ : Unit, ∑ w, ind (El1 (F := F) j ζ W0 ω (η, z, κ, w)) - cc * ((1:ℕ) * Fintype.card V))^2) ≤
      (2 + 2 * (2 * Fintype.card (Dir F K) + 1)^2) * Fintype.card V := by
  set r := Fintype.card (Dir F K)
  have hμ : IsP (μb (P := Pt K V) p α wt) := isP_μb hp0 hp1 ha0 ha1 hw
  have hM : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  set T := (TT F K).filter fun e => ¬ e.IsDiag with hT
  set S : V → Finset (Pt K V) := fun w => T.image fun s => (η, cs j ζ s z w) with hS
  set R : V → Base (Pt K V) (K × V) Υ → ℝ := fun w => tst false false (S w) ∅ ∅ (fun _ _ => True) with hR
  set G := W0.filter fun w => Reg j ζ z w with hG
  have hq0 : 0 ≤ (1-p)^(nPr F K) := pow_nonneg (by linarith) _
  have hq1 : (1-p)^(nPr F K) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hGc : ((W0 \ G).card : ℝ) ≤ r := by exact_mod_cast irreg_W hj hz z h W0
  have hGc' : (G.card : ℝ) + ((W0 \ G).card : ℝ) = W0.card := by
    rw [add_comm]; exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W0)
  have hvar := var_bd hμ W0 G (Finset.filter_subset _ _) R (fun _ _ => tst_nonneg _ _ _ _ _ _ _)
    (fun _ _ => tst_le _ _ _ _ _ _ _) (q := (1-p)^(nPr F K)) (D := cc * Fintype.card V) (c := 1)
    (c2 := r + 1) (c3 := r) (by
      intro w hw'
      rw [hR, Ex_tst (β := 1) hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ (by simp),
        card_marks hj hz (mem_filter.1 hw').2 η T (Finset.filter_subset _ _)]
      simp [bern, nPr, hT]) (by
      intro w hw'
      have : (G.filter fun x' => Ex (μb p α wt) (fun ω => R w ω * R x' ω) ≠ ((1-p)^(nPr F K))^2) ⊆ {w} := by
        intro w' hh; rw [mem_filter] at hh; rw [mem_singleton]; by_contra hne; apply hh.2
        rw [hR, Ex_tst2 (β := 1) hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp),
          card_marks hj hz (mem_filter.1 hw').2 η T (Finset.filter_subset _ _),
          card_marks hj hz (mem_filter.1 hh.1).2 η T (Finset.filter_subset _ _)]
        · simp [bern, nPr, hT, sq]
        · rw [Finset.disjoint_left]; intro x hx hx'
          obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
          obtain ⟨s', hs', he⟩ := mem_image.1 hx'
          have e := congrArg S2 (Prod.ext_iff.1 he).2
          simp only [hT, mem_filter] at hs hs'
          induction s with | _ a b => induction s' with | _ a' b' =>
          have n1 : a ≠ b := fun h => hs.2 (Sym2.mk_isDiag_iff.2 h)
          have n2 : a' ≠ b' := fun h => hs'.2 (Sym2.mk_isDiag_iff.2 h)
          rw [S2_cs hj hz n1, S2_cs hj hz n2] at e
          exact hne e
      exact_mod_cast (Finset.card_le_card this)) (by
      rw [abs_le]; constructor <;> nlinarith) hGc
  refine (Ex_mono hμ (g := fun ω => (∑ w ∈ W0, R w ω - cc * Fintype.card V)^2) fun ω => ?_).trans
    (hvar.trans ?_)
  · rw [Nat.cast_one, one_mul]
    refine sq_ind_le ?_ (sq_nonneg _)
    intro hv
    have hv := (mem_filter.1 hv).2; simp only [PV1] at hv
    simp only [Finset.univ_unique, sum_singleton]
    rw [← Finset.sum_subset (Finset.subset_univ W0)]
    · refine Finset.sum_congr rfl fun w hw' => ?_
      simp only [hR, tst, Finset.notMem_empty, false_imp_iff, implies_true, ind_true trivial, mul_one]
      apply ind_congr
      simp only [El1, hw', hv.2.1, true_and, hS, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · intro hh s hs; exact hh s (mem_filter.1 hs).1
      · intro hh s hs
        by_cases hd : s.IsDiag
        · induction s with | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hd; subst hd; rw [cs_diag]; exact hv.2.2 a
        · exact hh s (mem_filter.2 ⟨hs, hd⟩)
    · intro w _ hw'; exact ind_false fun hh => hw' hh.1
  · have : (G.card:ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    have h2 : ((r:ℝ) + 1 + r)^2 ≤ (2*r+1)^2 * Fintype.card V := by
      have e : ((r:ℝ) + 1 + r) = 2*r+1 := by ring
      rw [e]; exact le_mul_of_one_le_right (sq_nonneg _) hM
    nlinarith

end m1
end KG

namespace KG
open Finset Classical
section m1
variable {F L K V Υ : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [Fintype Υ]
variable {j : K →ₗ[F] L} {ζ : L}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz
variable {p α β : ℝ} {wt : K × V → Υ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
  (hw : ∀ i, IsP (wt i))
include hp0 hp1 ha0 ha1 hw
set_option maxHeartbeats 600000 in
lemma hl_1 (W0 : Finset V) (cc : ℝ) (hcc : cc = (1-α) * (1-p)^(nLn F K))
    (a : Dir F K) (η : K) (z : K → V × V) (κ : Unit) (w : V) (h : S1 z = 0) (hne : w ≠ ff j ζ a z) :
    Ex (μb p α wt) (fun ω => ind ((some a, (η, z, κ, w)) ∈ V01 (F := F) j ζ W0 ω) *
        (∑ x : V, ind (El1 (F := F) j ζ W0 ω (η, z + Az j ζ a x, κ, w)) - cc * ((1:ℕ) * Fintype.card V))^2) ≤
      (2 * (1 + (TT F K).card^2) + 2 * (2 * Fintype.card (Dir F K))^2) * Fintype.card V := by
  set r := Fintype.card (Dir F K)
  have hμ : IsP (μb (P := Pt K V) p α wt) := isP_μb hp0 hp1 ha0 ha1 hw
  have hM : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  set T := (TT F K).filter fun e => a ∉ e with hT
  have hTc : T.card = nLn F K := card_nstar a
  set S : V → Finset (Pt K V) := fun x => T.image fun s => (η, cs j ζ s (z + Az j ζ a x) w) with hS
  set R : V → Base (Pt K V) (K × V) Υ → ℝ :=
    fun x => tst false false (S x) {(η, z + Az j ζ a x)} ∅ (fun _ _ => True) with hR
  set G := univ.filter fun x => Reg j ζ (z + Az j ζ a x) w with hG
  have hc0 : 0 ≤ cc := by rw [hcc]; exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hc1 : cc ≤ 1 := by
    rw [hcc]; exact mul_le_one₀ (by linarith) (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith) (by linarith))
  have hGc : (((univ : Finset V) \ G).card : ℝ) ≤ r := by
    have := irreg_line hj hz a z h w hne
    rw [hG, ← Finset.filter_not]; exact_mod_cast this
  have hGc' : (G.card : ℝ) + ((univ \ G).card : ℝ) = Fintype.card V := by
    rw [add_comm, ← Finset.card_univ]; exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hvar := var_bd hμ univ G (Finset.filter_subset _ _) R (fun _ _ => tst_nonneg _ _ _ _ _ _ _)
    (fun _ _ => tst_le _ _ _ _ _ _ _) (q := cc) (D := cc * Fintype.card V) (c := 1 + (TT F K).card^2)
    (c2 := r) (c3 := r) (by
      intro x hx
      rw [hR, Ex_tst (β := 1) hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ (by simp),
        card_marks hj hz (mem_filter.1 hx).2 η T (Finset.filter_subset _ _), hTc, hcc]
      simp [bern, mul_comm]) (by
      intro x hx
      have : (G.filter fun x' => Ex (μb p α wt) (fun ω => R x ω * R x' ω) ≠ cc^2).card ≤
          (Finset.insertNone (TT F K ×ˢ TT F K)).card := by
        refine card_le_of_cover _ _ (fun x' o => match o with
          | none => x' = x
          | some (s, s') => s' ∈ T ∧ cs j ζ s (z + Az j ζ a x) w = cs j ζ s' (z + Az j ζ a x') w) ?_ ?_
        · intro x' hh; rw [mem_filter] at hh
          by_contra hno; push Not at hno; apply hh.2
          have hxx : x' ≠ x := hno none (by simp)
          rw [hR, Ex_tst2 (β := 1) hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp),
            card_marks hj hz (mem_filter.1 hx).2 η T (Finset.filter_subset _ _),
            card_marks hj hz (mem_filter.1 hh.1).2 η T (Finset.filter_subset _ _), hTc, hcc]
          · simp [bern]; ring
          · rw [Finset.disjoint_left]; intro y hy hy'
            obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
            obtain ⟨s', hs', he⟩ := mem_image.1 hy'
            exact hno (some (s, s')) (by simp [(mem_filter.1 hs).1, (mem_filter.1 hs').1])
              ⟨hs', (Prod.ext_iff.1 he).2.symm⟩
          · rw [Finset.disjoint_singleton]; intro he
            have := congrArg S1 (add_left_cancel (Prod.ext_iff.1 he).2)
            simp only [S1_Az] at this; exact hxx this.symm
        · rintro (_ | ⟨s, s'⟩) _ x1 _ x2 _ h1 h2
          · exact h1.trans h2.symm
          · exact cs_line_inj hj hz (mem_filter.1 h1.1).1 (mem_filter.1 h1.1).2 z w (h1.2.symm.trans h2.2)
      rw [Finset.card_insertNone, Finset.card_product] at this
      have h3 : ((G.filter fun x' => Ex (μb p α wt) (fun ω => R x ω * R x' ω) ≠ cc^2).card : ℝ) ≤
        (((TT F K).card * (TT F K).card + 1 : ℕ):ℝ) := by exact_mod_cast this
      push_cast at h3; linarith) (by
      rw [abs_le]; constructor <;> nlinarith) hGc
  refine (Ex_mono hμ (g := fun ω => (∑ x, R x ω - cc * Fintype.card V)^2) fun ω => ?_).trans
    (hvar.trans ?_)
  · rw [Nat.cast_one, one_mul]
    refine sq_ind_le ?_ (sq_nonneg _)
    intro hv
    have hv := (mem_filter.1 hv).2; simp only [PV1] at hv
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hR, tst, Finset.notMem_empty, false_imp_iff, implies_true, ind_true trivial, mul_one]
    rw [← ind_and]
    apply ind_congr
    simp only [El1, hv.2.1, true_and, hS, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      mem_singleton, forall_eq]
    rw [and_comm]; refine and_congr_left fun _ => ?_
    constructor
    · intro hh s hs; exact hh s (mem_filter.1 hs).1
    · intro hh s hs
      by_cases hd : a ∈ s
      · rw [cs_line_eq hj hz hd]; exact hv.2.2 s hs hd
      · exact hh s (mem_filter.2 ⟨hs, hd⟩)
  · have : (G.card:ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    have h2 : ((r:ℝ) + r)^2 ≤ (2*r)^2 * Fintype.card V := by
      have e : ((r:ℝ) + r) = 2*r := by ring
      rw [e]; exact le_mul_of_one_le_right (sq_nonneg _) hM
    have h3 : 2 * (1 + ((TT F K).card:ℝ)^2) * G.card ≤ 2 * (1 + ((TT F K).card:ℝ)^2) * Fintype.card V := by gcongr
    nlinarith
end m1
end KG

namespace KG
open Finset Classical
section m2
variable {F L K V U Υ : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [Fintype Υ]
  [AddCommGroup U] [Fintype U]
variable (j : K →ₗ[F] L) (ζ : L)

/-- the mated direction, and the block tested by direction `a` -/
def bk (a : Dir F K) (κ : K) : Dir F K := (a.1 + ((a.2⁻¹ : Fˣ) : F) • κ, a.2)
noncomputable def blk (a : Dir F K) (κ : K) (z : K → V × V) (w : V) : K × V :=
  (a.1 + ((a.2⁻¹ : Fˣ) : F) • κ, (j κ)⁻¹ • (w - ff j ζ a z))
noncomputable def Ek (F : Type) [Field F] [Fintype F] {K : Type} [AddCommGroup K] [Module F K] [Fintype K] (κ : K) :
    Finset (Sym2 (Dir F K)) := univ.image fun a => s(a, bk a κ)
def evB (tb : K × V → Υ → Finset (Fˣ × U)) (c : K → U) (κ : K) (z : K → V × V) (w : V) (i : K × V) (u : Υ) : Prop :=
  ∀ a : Dir F K, blk j ζ a κ z w = i → (a.2, c a.1) ∈ tb i u

abbrev Pt2 (K V U : Type) := (K × (K → U)) × (K → V × V) × K × V
def El2 (tb : K × V → Υ → Finset (Fˣ × U)) (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) (e : Pt2 K V U) : Prop :=
  e.2.2.1 ≠ 0 ∧ e.2.2.2 ∈ W ∧ ω.2.1 (e.1.1, e.2.1) = true ∧
  (∀ s ∈ Ek F e.2.2.1, ω.1 (e.1.1 + e.2.2.1, cs j ζ s e.2.1 e.2.2.2) = true) ∧
  ∀ a : Dir F K, (a.2, e.1.2 a.1) ∈ tb (blk j ζ a e.2.2.1 e.2.1 e.2.2.2) (ω.2.2 (blk j ζ a e.2.2.1 e.2.1 e.2.2.2))
def PV2 (tb : K × V → Υ → Finset (Fˣ × U)) (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) :
    Option (Dir F K) × Pt2 K V U → Prop
  | (none, (h, z, κ, w)) => κ = 0 ∧ w = 0 ∧ ω.2.1 (h.1, z) = true
  | (some a, (h, z, κ, w)) => S1 z = 0 ∧ κ ≠ 0 ∧ w ∈ W ∧ ω.1 (h.1 + κ, cs j ζ s(a, bk a κ) z w) = true ∧
      (a.2, h.2 a.1) ∈ tb (blk j ζ a κ z w) (ω.2.2 (blk j ζ a κ z w))
noncomputable def V02 (tb : K × V → Υ → Finset (Fˣ × U)) (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) :
    Finset (Option (Dir F K) × Pt2 K V U) := univ.filter (PV2 j ζ tb W ω)

variable {j ζ}
lemma char2K (F : Type) [Field F] [CharP F 2] {K : Type} [AddCommGroup K] [Module F K] (x : K) : x + x = 0 := by
  have : (2:F) • x = 0 := by rw [CharTwo.two_eq_zero, zero_smul]
  rwa [two_smul] at this
lemma bk_row {κ : K} (hκ : κ ≠ 0) (a : Dir F K) : a.1 ≠ (bk a κ).1 := by
  intro h; simp only [bk] at h
  have := left_eq_add.1 h
  exact hκ ((smul_eq_zero.1 this).resolve_left (Units.ne_zero _))
lemma bk_ne {κ : K} (hκ : κ ≠ 0) (a : Dir F K) : a ≠ bk a κ := fun h => bk_row hκ a (congrArg Prod.fst h)
lemma bk_bk (κ : K) (a : Dir F K) : bk (bk a κ) κ = a := by
  simp only [bk, add_assoc, char2K F, add_zero]
lemma mem_mate {κ : K} {a g : Dir F K} : a ∈ s(g, bk g κ) ↔ g = a ∨ g = bk a κ := by
  rw [Sym2.mem_iff]; constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, bk_bk]
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, bk_bk]
lemma mate_eq {κ : K} {a g : Dir F K} (h : a ∈ s(g, bk g κ)) : s(g, bk g κ) = s(a, bk a κ) := by
  rcases mem_mate.1 h with rfl | rfl
  · rfl
  · rw [bk_bk, Sym2.eq_swap]
lemma Ek_sub {κ : K} (hκ : κ ≠ 0) : Ek F κ ⊆ TT F K := by
  intro e he; obtain ⟨a, -, rfl⟩ := mem_image.1 he; exact mem_TT_pair (bk_row hκ a)
lemma Ek_card {κ : K} (hκ : κ ≠ 0) : 2 * (Ek F κ).card = Fintype.card (Dir F K) := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun a : Dir F K => s(a, bk a κ)) (t := Ek F κ)
    (fun a _ => mem_image_of_mem _ (mem_univ a)), Finset.sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
  intro e he; obtain ⟨a, -, rfl⟩ := mem_image.1 he
  rw [← Finset.card_pair (bk_ne hκ a)]; congr 1; ext g
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h; have : a ∈ s(g, bk g κ) := by rw [h]; simp
    exact mem_mate.1 this
  · intro h; exact mate_eq (mem_mate.2 h)

variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz
omit hz in
lemma jne {κ : K} (hκ : κ ≠ 0) : j κ ≠ 0 := fun h => hκ (hj (by rw [h, map_zero]))
lemma blk_inj {κ : K} (hκ : κ ≠ 0) {z : K → V × V} (h : S1 z ≠ 0) (w : V) :
    Function.Injective fun a => blk j ζ a κ z w := by
  intro a g hag
  have h2 := smul_right_injective V (inv_ne_zero (jne hj hκ)) (Prod.ext_iff.1 hag).2
  have h3 : ff j ζ a z = ff j ζ g z := sub_right_injective h2
  have h4 : (lam j ζ a - lam j ζ g) • S1 z = 0 := by
    simp only [ff] at h3; rw [sub_smul, sub_eq_zero]; exact sub_right_injective h3
  exact lam_inj hj hz (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h))

variable {p α β : ℝ} {wt : K × V → Υ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
  (hw : ∀ i, IsP (wt i)) (tb : K × V → Υ → Finset (Fˣ × U)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
  (htb : ∀ i x, Ex (wt i) (fun u => ind (x ∈ tb i u)) = β)
lemma evB_iff {κ : K} (hκ : κ ≠ 0) {z : K → V × V} (h : S1 z ≠ 0) (w : V) (c : K → U) (a : Dir F K) (u : Υ) :
    evB j ζ tb c κ z w (blk j ζ a κ z w) u ↔ (a.2, c a.1) ∈ tb (blk j ζ a κ z w) u := by
  constructor
  · intro hh; exact hh a rfl
  · intro hh g hg; have := blk_inj hj hz hκ h w hg; subst this; exact hh
include htb in
lemma evB_prob {κ : K} (hκ : κ ≠ 0) {z : K → V × V} (h : S1 z ≠ 0) (w : V) (c : K → U) (A : Finset (Dir F K)) :
    ∀ i ∈ A.image (fun a => blk j ζ a κ z w), Ex (wt i) (fun u => ind (evB j ζ tb c κ z w i u)) = β := by
  intro i hi; obtain ⟨a, -, rfl⟩ := mem_image.1 hi
  rw [← htb (blk j ζ a κ z w) (a.2, c a.1)]
  congr 1; funext u; exact ind_congr (evB_iff hj hz tb hκ h w c a u)

lemma hV_2 (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) (e : Pt2 K V U) (he : El2 j ζ tb W ω e) (i) :
    (i, vv j ζ 0 e i) ∈ V02 j ζ tb W ω := by
  obtain ⟨h, z, κ, w⟩ := e
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases i with _ | a
  · exact ⟨rfl, rfl, h3⟩
  · have hb : blk j ζ a κ (Ca j ζ a z) w = blk j ζ a κ z w := by
      simp only [blk, Ca, ff_line_same]
    refine ⟨S1_Ca _ _ _ _, h1, h2, ?_, ?_⟩
    · simp only [Ca]; rw [cs_line_eq hj hz (by simp)]
      exact h4 _ (mem_image_of_mem _ (mem_univ a))
    · rw [hb]; exact h5 a
include hp0 hp1 ha0 ha1 hw hβ0 hβ1 htb

set_option maxHeartbeats 1000000 in
lemma hp_2 (W : Finset V) {t : ℕ} (ht : 2 * t = Fintype.card (Dir F K)) {cc θ : ℝ}
    (hD : cc * (Fintype.card K * Fintype.card V) =
      (Fintype.card K - 1) * θ * (p^t * β^(Fintype.card (Dir F K))))
    (hW1 : (W.card : ℝ) ≤ θ) (hW2 : θ ≤ W.card + 1)
    (η : K × (K → U)) (z : K → V × V) (h : S1 z ≠ 0) :
    Ex (μb p α wt) (fun ω => ind ((none, (η, z, 0, 0)) ∈ V02 (F := F) j ζ tb W ω) *
        (∑ κ : K, ∑ w, ind (El2 (F := F) j ζ tb W ω (η, z, κ, w)) - cc * (Fintype.card K * Fintype.card V))^2) ≤
      (2 * (1 + Fintype.card (Dir F K)^2 * Fintype.card K) * Fintype.card K +
        2 * (2 * Fintype.card K * Fintype.card (Dir F K) + Fintype.card K)^2) * Fintype.card V := by
  set r := Fintype.card (Dir F K) with hr
  set m := Fintype.card K with hm
  have hμ : IsP (μb (P := Pt K V) p α wt) := isP_μb hp0 hp1 ha0 ha1 hw
  have hM : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Fintype.card_pos
  have hr0 : (0:ℝ) ≤ r := by positivity
  have ht' : ∀ κ : K, κ ≠ 0 → (Ek F κ).card = t := fun κ hκ => by have := Ek_card (F := F) hκ; omega
  set Sm : K × V → Finset (Pt K V) := fun x => (Ek F x.1).image fun s => (η.1 + x.1, cs j ζ s z x.2) with hSm
  set Sb : K × V → Finset (K × V) := fun x => (univ : Finset (Dir F K)).image fun a => blk j ζ a x.1 z x.2 with hSb
  set R : K × V → Base (Pt K V) (K × V) Υ → ℝ :=
    fun x => tst true true (Sm x) ∅ (Sb x) (evB (F := F) j ζ tb η.2 x.1 z x.2) with hR
  set s0 : Finset (K × V) := (univ.erase 0) ×ˢ W with hs0
  set G := s0.filter fun x => Reg j ζ z x.2 with hG
  set q := p^t * β^r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := mul_le_one₀ (pow_le_one₀ hp0 hp1) (by positivity) (pow_le_one₀ hβ0 hβ1)
  have hGm : ∀ x ∈ G, x.1 ≠ 0 ∧ x.2 ∈ W ∧ Reg j ζ z x.2 := by
    intro x hx; simp only [hG, hs0, mem_filter, mem_product, mem_erase, mem_univ, and_true] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have cm : ∀ x ∈ G, (Sm x).card = t := fun x hx => by
    obtain ⟨a, b, c⟩ := hGm x hx
    rw [← ht' x.1 a]; exact card_marks hj hz c _ _ (Ek_sub a)
  have cb : ∀ x ∈ G, (Sb x).card = r := fun x hx => by
    obtain ⟨a, b, c⟩ := hGm x hx
    simp only [hSb]; rw [Finset.card_image_of_injective _ (blk_inj hj hz a h x.2), card_univ]
  have hGc : ((s0 \ G).card : ℝ) ≤ m * r := by
    have : (s0 \ G).card ≤ (univ : Finset (K × Dir F K)).card := by
      refine card_le_of_cover _ _ (fun x g => x.1 = g.1 ∧ x.2 = ff j ζ g.2 z) ?_ ?_
      · intro x hx; rw [mem_sdiff] at hx; by_contra hno; push Not at hno
        exact hx.2 (mem_filter.2 ⟨hx.1, h, fun g => hno (x.1, g) (mem_univ _) rfl⟩)
      · intro g _ x _ y _ h1 h2; exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    rw [card_univ, Fintype.card_prod] at this; exact_mod_cast this
  have hs0c : (s0.card : ℝ) = (m - 1) * W.card := by
    rw [hs0, card_product, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_mul, Nat.cast_sub Fintype.card_pos]; simp [hm]
  have hGc' : (G.card : ℝ) + ((s0 \ G).card : ℝ) = (m - 1) * W.card := by
    rw [← hs0c, add_comm]; exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ s0)
  have hvar := var_bd hμ s0 G (Finset.filter_subset _ _) R (fun _ _ => tst_nonneg _ _ _ _ _ _ _)
    (fun _ _ => tst_le _ _ _ _ _ _ _) (q := q) (D := cc * (m * Fintype.card V)) (c := 1 + r^2 * m)
    (c2 := m * r + m) (c3 := m * r) (by
      intro x hx
      rw [hR, Ex_tst hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ (evB_prob hj hz tb htb (hGm x hx).1 h _ _ _), cm x hx, cb x hx]
      simp [bern, hq]) (by
      intro x hx
      have : (G.filter fun x' => Ex (μb p α wt) (fun ω => R x ω * R x' ω) ≠ q^2).card ≤
          (Finset.insertNone (univ : Finset ((Dir F K × Dir F K) × K))).card := by
        refine card_le_of_cover _ _ (fun x' o => match o with
          | none => x' = x
          | some ((a, a'), κ) => x'.1 = κ ∧ blk j ζ a x.1 z x.2 = blk j ζ a' x'.1 z x'.2) ?_ ?_
        · intro x' hh; rw [mem_filter] at hh
          by_contra hno; push Not at hno; apply hh.2
          have hxx : x' ≠ x := hno none (by simp)
          have a0 := (hGm x hx).1
          have a1 := (hGm x' hh.1).1
          rw [hR, Ex_tst2 hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ _ _ _ _ ?_ (by simp) ?_
            (evB_prob hj hz tb htb a0 h _ _ _) (evB_prob hj hz tb htb a1 h _ _ _), cm x hx, cb x hx, cm x' hh.1, cb x' hh.1]
          · simp [bern, hq]; ring
          · rw [Finset.disjoint_left]; intro y hy hy'
            obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
            obtain ⟨s', hs', he⟩ := mem_image.1 hy'
            obtain ⟨a, -, rfl⟩ := mem_image.1 hs
            obtain ⟨a', -, rfl⟩ := mem_image.1 hs'
            have e1 := (Prod.ext_iff.1 he).1
            have e2 := congrArg S2 (Prod.ext_iff.1 he).2
            rw [S2_cs hj hz (bk_ne a1 a'), S2_cs hj hz (bk_ne a0 a)] at e2
            exact hxx (Prod.ext (add_left_cancel e1) e2)
          · rw [Finset.disjoint_left]; intro y hy hy'
            obtain ⟨a, -, rfl⟩ := mem_image.1 hy
            obtain ⟨a', -, he⟩ := mem_image.1 hy'
            exact hno (some ((a, a'), x'.1)) (by simp) ⟨rfl, he.symm⟩
        · rintro (_ | ⟨⟨a, a'⟩, κ⟩) _ x1 hx1 x2 hx2 h1 h2
          · exact h1.trans h2.symm
          · obtain ⟨h1a, h1b⟩ := h1; obtain ⟨h2a, h2b⟩ := h2
            have hκ : κ ≠ 0 := h1a ▸ (hGm x1 (mem_filter.1 hx1).1).1
            rw [h1a] at h1b; rw [h2a] at h2b
            have h3 := (Prod.ext_iff.1 (h1b.symm.trans h2b)).2
            have h4 := smul_right_injective V (inv_ne_zero (jne hj hκ)) h3
            exact Prod.ext (h1a.trans h2a.symm) (sub_left_injective h4)
      rw [Finset.card_insertNone, Finset.card_univ, Fintype.card_prod, Fintype.card_prod] at this
      have h3 : ((G.filter fun x' => Ex (μb p α wt) (fun ω => R x ω * R x' ω) ≠ q^2).card : ℝ) ≤
        ((r * r * m + 1 : ℕ):ℝ) := by exact_mod_cast this
      push_cast at h3; linarith) (by
      rw [hD]
      have e : (G.card : ℝ) * q - (m-1) * θ * q = -((s0 \ G).card * q) - (m-1) * (θ - W.card) * q := by
        have : (G.card : ℝ) = (m - 1) * W.card - (s0 \ G).card := by linarith
        rw [this]; ring
      rw [e]
      have b1 : ((s0 \ G).card:ℝ) * q ≤ m * r := (mul_le_of_le_one_right (by positivity) hq1).trans hGc
      have b2 : ((m:ℝ)-1) * (θ - W.card) * q ≤ m := by
        have : ((m:ℝ)-1) * (θ - W.card) ≤ m := by nlinarith
        exact (mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith)) hq1).trans this
      have b3 : 0 ≤ ((s0 \ G).card:ℝ) * q := by positivity
      have b4 : 0 ≤ ((m:ℝ)-1) * (θ - W.card) * q := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hq0
      rw [abs_le]; constructor <;> linarith) hGc
  refine (Ex_mono hμ (g := fun ω => (∑ x ∈ s0, R x ω - cc * (m * Fintype.card V))^2) fun ω => ?_).trans
    (hvar.trans ?_)
  · refine sq_ind_le ?_ (sq_nonneg _)
    intro hv
    have hv := (mem_filter.1 hv).2; simp only [PV2] at hv
    rw [← Fintype.sum_prod_type' (f := fun κ w => ind (El2 (F := F) j ζ tb W ω (η, z, κ, w))),
      ← Finset.sum_subset (Finset.subset_univ s0)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hs0, mem_product, mem_erase, mem_univ, and_true] at hx
      simp only [hR, tst, Finset.notMem_empty, false_imp_iff, implies_true, ind_true trivial, one_mul]
      rw [← ind_and]
      apply ind_congr
      simp only [El2, hx.2, hv.2.2, true_and, hSm, hSb, mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, mem_univ, forall_true_left, forall_apply_eq_imp_iff]
      rw [and_iff_right (show x.1 ≠ 0 from hx.1)]
      refine and_congr Iff.rfl (forall_congr' fun a => ?_)
      exact (evB_iff hj hz tb hx.1 h x.2 η.2 a _).symm
    · intro x _ hx; apply ind_false; intro hh
      exact hx (mem_product.2 ⟨mem_erase.2 ⟨hh.1, mem_univ _⟩, hh.2.1⟩)
  · have : (G.card:ℝ) ≤ m * Fintype.card V := by
      have := Finset.card_le_univ G; rw [Fintype.card_prod] at this; exact_mod_cast this
    have h2 : ((m:ℝ) * r + m + m * r)^2 ≤ (2*m*r+m)^2 * Fintype.card V := by
      have e : ((m:ℝ) * r + m + m * r) = 2*m*r+m := by ring
      rw [e]; exact le_mul_of_one_le_right (sq_nonneg _) hM
    have h3 : 2 * (1 + (r:ℝ)^2 * m) * G.card ≤ 2 * (1 + (r:ℝ)^2*m) * (m * Fintype.card V) := by gcongr
    nlinarith

set_option maxHeartbeats 1000000 in
lemma hl_2 (W : Finset V) {t : ℕ} (ht : 2 * t = Fintype.card (Dir F K)) {cc : ℝ}
    (hcc : cc * Fintype.card K = α * (p^(t-1) * β^(Fintype.card (Dir F K) - 1)))
    (a : Dir F K) (η : K × (K → U)) (z : K → V × V) (κ : K) (w : V) (h : S1 z = 0) (hne : w ≠ ff j ζ a z) :
    Ex (μb p α wt) (fun ω => ind ((some a, (η, z, κ, w)) ∈ V02 (F := F) j ζ tb W ω) *
        (∑ x : V, ind (El2 (F := F) j ζ tb W ω (η, z + Az j ζ a x, κ, w)) - cc * (Fintype.card K * Fintype.card V))^2) ≤
      (2 * (1 + (TT F K).card^2 + Fintype.card (Dir F K)^2) + 2 * (2 * Fintype.card (Dir F K))^2) * Fintype.card V := by
  set r := Fintype.card (Dir F K) with hr
  set m := Fintype.card K with hm
  have hμ : IsP (μb (P := Pt K V) p α wt) := isP_μb hp0 hp1 ha0 ha1 hw
  have hM : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  by_cases hκ : κ = 0
  · have : ∀ ω, ind ((some a, (η, z, κ, w)) ∈ V02 (F := F) j ζ tb W ω) = 0 := fun ω =>
      ind_false fun hh => ((mem_filter.1 hh).2).2.1 hκ
    simp only [this, zero_mul]; rw [Ex_const hμ]; positivity
  have htc : (Ek F κ).card = t := by have := Ek_card (F := F) hκ; omega
  set ea := s(a, bk a κ) with hea
  have hea' : ea ∈ Ek F κ := mem_image_of_mem _ (mem_univ a)
  set T := (Ek F κ).erase ea with hT
  have hTs : T ⊆ TT F K := (Finset.erase_subset _ _).trans (Ek_sub hκ)
  have hTa : ∀ s ∈ T, a ∉ s := by
    intro s hs ha; rw [hT, mem_erase] at hs
    obtain ⟨g, -, rfl⟩ := mem_image.1 hs.2; exact hs.1 (mate_eq ha)
  set zz : V → K → V × V := fun x => z + Az j ζ a x with hzz
  set Sm : V → Finset (Pt K V) := fun x => T.image fun s => (η.1 + κ, cs j ζ s (zz x) w) with hSm
  set Sb : V → Finset (K × V) := fun x => (univ.erase a).image fun g => blk j ζ g κ (zz x) w with hSb
  set G := univ.filter fun x => Reg j ζ (zz x) w with hG
  set R : V → Base (Pt K V) (K × V) Υ → ℝ :=
    fun x ω => if x ∈ G then tst true true (Sm x) {(η.1, zz x)} (Sb x) (evB (F := F) j ζ tb η.2 κ (zz x) w) ω
      else ind (El2 (F := F) j ζ tb W ω (η, zz x, κ, w)) with hR
  have hRG : ∀ x ∈ G, R x = tst true true (Sm x) {(η.1, zz x)} (Sb x) (evB (F := F) j ζ tb η.2 κ (zz x) w) := by
    intro x hx; funext ω; simp only [hR, hx, if_true]
  set q := p^(t-1) * (α * β^(r-1)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := mul_le_one₀ (pow_le_one₀ hp0 hp1) (by positivity)
    (mul_le_one₀ ha1 (by positivity) (pow_le_one₀ hβ0 hβ1))
  have hGm : ∀ x ∈ G, Reg j ζ (zz x) w := fun x hx => (mem_filter.1 hx).2
  have cm : ∀ x ∈ G, (Sm x).card = t - 1 := fun x hx => by
    rw [← htc, ← Finset.card_erase_of_mem hea']; exact card_marks hj hz (hGm x hx) _ _ hTs
  have cb : ∀ x ∈ G, (Sb x).card = r - 1 := fun x hx => by
    simp only [hSb]; rw [Finset.card_image_of_injective _ (blk_inj hj hz hκ (hGm x hx).1 w), card_erase_of_mem (mem_univ _), card_univ]
  have hGc : (((univ : Finset V) \ G).card : ℝ) ≤ r := by
    have := irreg_line hj hz a z h w hne
    rw [hG, ← Finset.filter_not]; exact_mod_cast this
  have hGc' : (G.card : ℝ) + ((univ \ G).card : ℝ) = Fintype.card V := by
    rw [add_comm, ← Finset.card_univ]; exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hDq : cc * (m * Fintype.card V) = q * Fintype.card V := by rw [← mul_assoc, hcc, hq]; ring
  have hvar := var_bd hμ univ G (Finset.filter_subset _ _) R
    (fun x ω => by simp only [hR]; split_ifs; exacts [tst_nonneg _ _ _ _ _ _ _, ind_nonneg _])
    (fun x ω => by simp only [hR]; split_ifs; exacts [tst_le _ _ _ _ _ _ _, ind_le_one _]) (q := q) (D := cc * (m * Fintype.card V)) (c := 1 + (TT F K).card^2 + r^2)
    (c2 := r) (c3 := r) (by
      intro x hx
      rw [hRG x hx, Ex_tst hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ (evB_prob hj hz tb htb hκ (hGm x hx).1 _ _ _), cm x hx, cb x hx]
      simp [bern, hq]) (by
      intro x hx
      have : (G.filter fun x' => Ex (μb p α wt) (fun ω => R x ω * R x' ω) ≠ q^2).card ≤
          (Finset.insertNone ((TT F K ×ˢ TT F K).disjSum (univ : Finset (Dir F K × Dir F K)))).card := by
        refine card_le_of_cover _ _ (fun x' o => match o with
          | none => x' = x
          | some (Sum.inl (s, s')) => s' ∈ T ∧ cs j ζ s (zz x) w = cs j ζ s' (zz x') w
          | some (Sum.inr (g, g')) => g' ≠ a ∧ blk j ζ g κ (zz x) w = blk j ζ g' κ (zz x') w) ?_ ?_
        · intro x' hh; rw [mem_filter] at hh
          by_contra hno; push Not at hno; apply hh.2
          have hxx : x' ≠ x := hno none (by simp)
          rw [hRG x hx, hRG x' hh.1, Ex_tst2 hp0 hp1 ha0 ha1 hw _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
            (evB_prob hj hz tb htb hκ (hGm x hx).1 _ _ _) (evB_prob hj hz tb htb hκ (hGm x' hh.1).1 _ _ _),
            cm x hx, cb x hx, cm x' hh.1, cb x' hh.1]
          · simp [bern, hq]; ring
          · rw [Finset.disjoint_left]; intro y hy hy'
            obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
            obtain ⟨s', hs', he⟩ := mem_image.1 hy'
            exact hno (some (Sum.inl (s, s'))) (by simp [hTs hs, hTs hs']) ⟨hs', (Prod.ext_iff.1 he).2.symm⟩
          · rw [Finset.disjoint_singleton]; intro he
            have := congrArg S1 (add_left_cancel (Prod.ext_iff.1 he).2)
            simp only [S1_Az] at this; exact hxx this.symm
          · rw [Finset.disjoint_left]; intro y hy hy'
            obtain ⟨g, -, rfl⟩ := mem_image.1 hy
            obtain ⟨g', hg', he⟩ := mem_image.1 hy'
            exact hno (some (Sum.inr (g, g'))) (by simp) ⟨(mem_erase.1 hg').1, he.symm⟩
        · rintro (_ | ⟨s, s'⟩ | ⟨g, g'⟩) _ x1 _ x2 _ h1 h2
          · exact h1.trans h2.symm
          · exact cs_line_inj hj hz (hTs h1.1) (hTa _ h1.1) z w (h1.2.symm.trans h2.2)
          · have h3 := (Prod.ext_iff.1 (h1.2.symm.trans h2.2)).2
            have h4 := sub_right_injective (smul_right_injective V (inv_ne_zero (jne hj hκ)) h3)
            simp only [hzz] at h4
            change ff j ζ g' _ = ff j ζ g' _ at h4
            rw [ff_line, ff_line] at h4
            exact smul_right_injective V (sub_ne_zero.2 ((lam_inj hj hz).ne h1.1.symm)) (add_left_cancel h4)
      rw [Finset.card_insertNone, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_prod] at this
      have h3 : ((G.filter fun x' => Ex (μb p α wt) (fun ω => R x ω * R x' ω) ≠ q^2).card : ℝ) ≤
        (((TT F K).card * (TT F K).card + r * r + 1 : ℕ):ℝ) := by exact_mod_cast this
      push_cast at h3; linarith) (by
      rw [hDq, abs_le]; constructor <;> nlinarith) hGc
  refine (Ex_mono hμ (g := fun ω => (∑ x, R x ω - cc * (m * Fintype.card V))^2) fun ω => ?_).trans
    (hvar.trans ?_)
  · by_cases hx0 : ((some a, (η, z, κ, w)) ∈ V02 (F := F) j ζ tb W ω)
    swap
    · rw [ind_false hx0, zero_mul]; exact sq_nonneg _
    rw [ind_true hx0, one_mul]
    have hv := (mem_filter.1 hx0).2; simp only [PV2] at hv
    refine le_of_eq ?_; congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ G
    swap
    · simp only [hR, hx, if_false, hzz]
    rw [hRG x hx]
    simp only [tst]
    rw [← ind_and, ← ind_and]
    apply ind_congr
    have hreg := (hGm x hx).1
    have hbl : blk j ζ a κ (zz x) w = blk j ζ a κ z w := by simp only [blk, hzz, ff_line_same]
    have hmk : cs j ζ ea (zz x) w = cs j ζ ea z w := cs_line_eq hj hz (by simp [hea]) _ _ _
    constructor
    · rintro ⟨-, -, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i hi; obtain ⟨s, hs, rfl⟩ := mem_image.1 hi; exact h4 s (mem_erase.1 hs).2
      · intro i hi; rw [mem_singleton.1 hi]; exact h3
      · intro i hi; obtain ⟨g, -, rfl⟩ := mem_image.1 hi
        exact (evB_iff hj hz tb hκ hreg w η.2 g _).2 (h5 g)
    · rintro ⟨h4, h3, h5⟩
      refine ⟨hκ, hv.2.2.1, h3 _ (mem_singleton_self _), ?_, ?_⟩
      · intro s hs
        by_cases hse : s = ea
        · rw [hse]; change ω.1 (η.1 + κ, cs j ζ ea (zz x) w) = true; rw [hmk]; exact hv.2.2.2.1
        · exact h4 _ (mem_image_of_mem _ (mem_erase.2 ⟨hse, hs⟩))
      · intro g
        by_cases hg : g = a
        · subst hg; change _ ∈ tb (blk j ζ g κ (zz x) w) (ω.2.2 (blk j ζ g κ (zz x) w)); rw [hbl]; exact hv.2.2.2.2
        · exact (evB_iff hj hz tb hκ hreg w η.2 g _).1 (h5 _ (mem_image_of_mem _ (mem_erase.2 ⟨hg, mem_univ _⟩)))
  · have : (G.card:ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    have h2 : ((r:ℝ) + r)^2 ≤ (2*r)^2 * Fintype.card V := by
      have e : ((r:ℝ) + r) = 2*r := by ring
      rw [e]; exact le_mul_of_one_le_right (sq_nonneg _) hM
    have h3 : 2 * (1 + ((TT F K).card:ℝ)^2 + (r:ℝ)^2) * G.card ≤ 2 * (1 + ((TT F K).card:ℝ)^2 + (r:ℝ)^2) * Fintype.card V := by gcongr
    nlinarith
end m2
end KG

namespace KG
open Finset Classical
section cnt
variable {F L K V U Υ : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [Fintype Υ]
  [AddCommGroup U] [Fintype U]
variable (j : K →ₗ[F] L) (ζ : L)

/-- states of the product: first label, short coordinates, long coordinates -/
abbrev St (K V U : Type) := (K × (K → U)) × (K → V × V)
abbrev Act (F K V U : Type) [Field F] := Dir F K × V × U
noncomputable def sh (b : Act F K V U) (X : St K V U) : St K V U :=
  ((X.1.1 + (b.1.2 : F) • b.1.1, X.1.2 + Pi.single b.1.1 b.2.2), X.2 + Az j ζ b.1 b.2.1)
/-- the block owning the action `(a, x, _)` -/
noncomputable def aB (L : Type) [Field L] [Algebra F L] [Module L V] (a : Dir F K) (x : V) : K × V :=
  (a.1, (algebraMap F L ((a.2⁻¹ : Fˣ) : F)) • x)

abbrev E1 (K V : Type) := K × (K → V × V) × Unit × V
abbrev M1 (F K V : Type) [Field F] := Option (Dir F K) × E1 K V → Option (E1 K V)
abbrev M2 (F K V U : Type) [Field F] := Option (Dir F K) × Pt2 K V U → Option (Pt2 K V U)

variable (F) in
def prop (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) (h : K) (z : K → V × V) (a : Dir F K) : Prop :=
  ω.1 (h, Ca j ζ a z) = true ∧ ff j ζ a z ∈ W
variable (F) in
/-- the proposing direction used at a point -/
noncomputable def ch (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) (h : K) (z : K → V × V) : Option (Dir F K) :=
  if hh : ∃ a, prop F j ζ W ω h z a then some hh.choose else none
lemma ch_spec {W : Finset V} {ω : Base (Pt K V) (K × V) Υ} {h : K} {z : K → V × V} {a : Dir F K}
    (hc : ch F j ζ W ω h z = some a) : prop F j ζ W ω h z a := by
  unfold ch at hc; split_ifs at hc with hh; cases hc; exact hh.choose_spec

/-- the output colour of a state -/
noncomputable def Phi (d0 : K × V × U) (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) (m1 : M1 F K V)
    (m2 : M2 F K V U) (Y : St K V U) : K × V × U :=
  if ω.2.1 (Y.1.1, Y.2) = true then
    match m2 (none, (Y.1, Y.2, 0, 0)) with
    | some e => (Y.1.1 + e.2.2.1, e.2.2.2, ∑ k, Y.1.2 k)
    | none => d0
  else
    match m1 (none, (Y.1.1, Y.2, (), 0)) with
    | some e => (Y.1.1, e.2.2.2, ∑ k, Y.1.2 k)
    | none => match ch F j ζ W ω Y.1.1 Y.2 with
      | some a => (Y.1.1, ff j ζ a Y.2, ∑ k ∈ univ.erase a.1, Y.1.2 k)
      | none => d0

lemma Phi_mem {d0 : K × V × U} {W : Finset V} (hd : d0.2.1 ∈ W) {W0 : Finset V} (hW : W0 ⊆ W)
    {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U} {tb : K × V → Υ → Finset (Fˣ × U)}
    (h1 : ∀ u e, m1 u = some e → El1 (F := F) j ζ W0 ω e) (h2 : ∀ u e, m2 u = some e → El2 j ζ tb W ω e)
    (Y : St K V U) : (Phi j ζ d0 W ω m1 m2 Y).2.1 ∈ W := by
  unfold Phi; split_ifs
  · split
    · rename_i e he; exact (h2 _ _ he).2.1
    · exact hd
  · split
    · rename_i e he; exact hW (h1 _ _ he).1
    · split
      · rename_i a ha; exact (ch_spec j ζ ha).2
      · exact hd

/-- the action is recorded at its destination `Y` -/
def recd (W : Finset V) (ω : Base (Pt K V) (K × V) Υ) (m1 : M1 F K V) (m2 : M2 F K V U)
    (i : K) (Y : St K V U) : Prop :=
  if ω.2.1 (Y.1.1, Y.2) = true then ∃ e, m2 (none, (Y.1, Y.2, 0, 0)) = some e
  else (∃ e, m1 (none, (Y.1.1, Y.2, (), 0)) = some e) ∨
    (m1 (none, (Y.1.1, Y.2, (), 0)) = none ∧ ∃ a, ch F j ζ W ω Y.1.1 Y.2 = some a ∧ a.1 ≠ i)

lemma recd_pos {W : Finset V} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {i : K} {Y : St K V U} (h : ω.2.1 (Y.1.1, Y.2) = true) :
    recd j ζ W ω m1 m2 i Y ↔ ∃ e, m2 (none, (Y.1, Y.2, 0, 0)) = some e := by unfold recd; rw [if_pos h]
lemma recd_neg {W : Finset V} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {i : K} {Y : St K V U} (h : ¬ ω.2.1 (Y.1.1, Y.2) = true) :
    recd j ζ W ω m1 m2 i Y ↔ (∃ e, m1 (none, (Y.1.1, Y.2, (), 0)) = some e) ∨
    (m1 (none, (Y.1.1, Y.2, (), 0)) = none ∧ ∃ a, ch F j ζ W ω Y.1.1 Y.2 = some a ∧ a.1 ≠ i) := by
  unfold recd; rw [if_neg h]
lemma Phi_pos {d0 : K × V × U} {W : Finset V} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {Y : St K V U} (h : ω.2.1 (Y.1.1, Y.2) = true) {e} (he : m2 (none, (Y.1, Y.2, 0, 0)) = some e) :
    Phi j ζ d0 W ω m1 m2 Y = (Y.1.1 + e.2.2.1, e.2.2.2, ∑ k, Y.1.2 k) := by
  unfold Phi; rw [if_pos h, he]
lemma Phi_neg1 {d0 : K × V × U} {W : Finset V} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {Y : St K V U} (h : ¬ ω.2.1 (Y.1.1, Y.2) = true) {e} (he : m1 (none, (Y.1.1, Y.2, (), 0)) = some e) :
    Phi j ζ d0 W ω m1 m2 Y = (Y.1.1, e.2.2.2, ∑ k, Y.1.2 k) := by
  unfold Phi; rw [if_neg h, he]
lemma Phi_neg2 {d0 : K × V × U} {W : Finset V} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {Y : St K V U} (h : ¬ ω.2.1 (Y.1.1, Y.2) = true) (he : m1 (none, (Y.1.1, Y.2, (), 0)) = none)
    {a} (ha : ch F j ζ W ω Y.1.1 Y.2 = some a) :
    Phi j ζ d0 W ω m1 m2 Y = (Y.1.1, ff j ζ a Y.2, ∑ k ∈ univ.erase a.1, Y.1.2 k) := by
  unfold Phi; rw [if_neg h, he, ha]

/-- direction indicated by an output -/
def dirO (X : St K V U) (o : Fˣ × K × V × U) : Dir F K := (((o.1⁻¹ : Fˣ) : F) • (o.2.1 - X.1.1), o.1)
/-- marks that could cause a repeated output -/
noncomputable def bad (ω : Base (Pt K V) (K × V) Υ) (X : St K V U) (o : Fˣ × K × V × U) : Finset (Dir F K) :=
  univ.filter fun a => a.1 ≠ (dirO X o).1 ∧ ω.1 (o.2.1, Cp j ζ a (dirO X o) X.2 o.2.2.1) = true
/-- the only action by which the proposer `a` can produce the output `o` -/
noncomputable def candA (X : St K V U) (o : Fˣ × K × V × U) (a : Dir F K) : Act F K V U :=
  (dirO X o, (lam j ζ (dirO X o) - lam j ζ a)⁻¹ • (o.2.2.1 - ff j ζ a X.2), o.2.2.2 - ∑ k ∈ univ.erase a.1, X.1.2 k)

variable {j ζ}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz

/-- data attached to every recorded action -/
lemma rec_data {W0 W : Finset V} {d0 : K × V × U} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {tb : K × V → Υ → Finset (Fˣ × U)}
    (h1 : ∀ u e, m1 u = some e → El1 (F := F) j ζ W0 ω e ∧ vv j ζ () e u.1 = u.2 ∧ ∀ i, m1 (i, vv j ζ () e i) = some e)
    (h2 : ∀ u e, m2 u = some e → El2 j ζ tb W ω e ∧ vv j ζ 0 e u.1 = u.2 ∧ ∀ i, m2 (i, vv j ζ 0 e i) = some e)
    (X : St K V U) (b : Act F K V U) (o : Fˣ × K × V × U)
    (hr : recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)) (ho : (b.1.2, Phi j ζ d0 W ω m1 m2 (sh j ζ b X)) = o) :
    (b.1 = dirO X o ∧ b.2.2 = o.2.2.2 - ∑ k, X.1.2 k ∧ bad j ζ ω X o = ∅ ∧
        m1 (some (dirO X o), (o.2.1, Ca j ζ (dirO X o) X.2, (), o.2.2.1)) = some (o.2.1, X.2 + Az j ζ b.1 b.2.1, (), o.2.2.1)) ∨
      ∃ a ∈ bad j ζ ω X o, (b = candA j ζ X o a) ∨
        (((candA j ζ X o a).1.2, (candA j ζ X o a).2.2) ∈ tb (aB L (candA j ζ X o a).1 (candA j ζ X o a).2.1)
            (ω.2.2 (aB L (candA j ζ X o a).1 (candA j ζ X o a).2.1)) ∧
          a = b.1 ∧ b.2.2 = o.2.2.2 - ∑ k, X.1.2 k ∧
          m2 (some a, ((X.1.1 + (a.2:F) • a.1, X.1.2 + Pi.single a.1 (o.2.2.2 - ∑ k, X.1.2 k)), Ca j ζ a X.2,
            o.2.1 - (X.1.1 + (a.2:F) • a.1), o.2.2.1)) =
            some ((X.1.1 + (a.2:F) • a.1, X.1.2 + Pi.single a.1 (o.2.2.2 - ∑ k, X.1.2 k)), X.2 + Az j ζ b.1 b.2.1,
              o.2.1 - (X.1.1 + (a.2:F) • a.1), o.2.2.1)) := by
  obtain ⟨⟨i, δ⟩, x, t⟩ := b
  obtain ⟨⟨hX, c⟩, z⟩ := X
  have li := lam_inj hj hz
  have hsm : ∀ y : K, ((δ⁻¹ : Fˣ) : F) • ((δ:F) • y) = y := fun y => by rw [smul_smul]; simp
  have hsm' : ∀ y : K, (δ:F) • (((δ⁻¹ : Fˣ) : F) • y) = y := fun y => by rw [smul_smul]; simp
  have hsum : ∑ k, (c + (Pi.single i t : K → U)) k = (∑ k, c k) + t := by
    simp [Finset.sum_add_distrib]
  by_cases hrs : ω.2.1 ((sh j ζ ((i, δ), x, t) ((hX, c), z)).1.1, (sh j ζ ((i, δ), x, t) ((hX, c), z)).2) = true
  · right
    rw [recd_pos j ζ hrs] at hr
    obtain ⟨e, he⟩ := hr
    rw [Phi_pos j ζ hrs he] at ho
    simp only [sh] at he ho hrs ⊢
    obtain ⟨⟨e1, e2, e3, e4, e5⟩, hv, hu⟩ := h2 _ _ he
    obtain ⟨⟨h', c'⟩, z', κ, w⟩ := e
    simp only [vv, Prod.mk.injEq] at hv
    obtain ⟨⟨rfl, rfl⟩, rfl, -, -⟩ := hv
    subst ho
    have hdir : dirO (F := F) ((hX, c), z) (δ, hX + (δ:F) • i + κ, w, ∑ k, (c + (Pi.single i t : K → U)) k) = bk (i, δ) κ := by
      simp only [dirO, bk]; rw [show hX + (δ:F) • i + κ - hX = (δ:F) • i + κ by abel, smul_add, hsm]
    have hne := bk_ne (F := F) e1 (i, δ)
    refine ⟨(i, δ), ?_, Or.inr ⟨?_, rfl, ?_, ?_⟩⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rw [hdir]; exact bk_row e1 (i, δ)
      · rw [hdir]; have := e4 _ (mem_image_of_mem _ (mem_univ (i, δ)))
        simp only at this ⊢; rw [cs_pair hne, Cp_line _ _ (li.ne hne)] at this; exact this
    · have hlm : lam j ζ (bk (i, δ) κ) - lam j ζ (i, δ) = algebraMap F L ((δ⁻¹ : Fˣ) : F) * j κ := by
        simp only [lam, bk, map_add, map_smul, Algebra.smul_def]; ring
      have e6 := e5 (i, δ)
      have hb : blk j ζ (i, δ) κ (z + Az j ζ (i, δ) x) w =
          aB L (bk (i, δ) κ) ((lam j ζ (bk (i, δ) κ) - lam j ζ (i, δ))⁻¹ • (w - ff j ζ (i, δ) z)) := by
        simp only [blk, aB, ff_line_same, hlm]
        congr 1; rw [smul_smul]; congr 1
        have h0 : algebraMap F L ((δ⁻¹ : Fˣ) : F) ≠ 0 := by simp
        have h0' : (bk (i, δ) κ).2 = δ := rfl
        simp only [bk]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      simp only [candA, hdir]
      rw [hb] at e6
      have es : ∑ k, (c + (Pi.single i t : K → U)) k - ∑ k ∈ univ.erase i, c k = (c + (Pi.single i t : K → U)) i := by
        rw [hsum, ← Finset.add_sum_erase _ _ (mem_univ i)]; simp only [Pi.add_apply, Pi.single_eq_same]; abel
      rw [es]; exact e6
    · simp only [hsum]; abel
    · have := hu (some (i, δ)); simp only [vv, Ca_line] at this
      have et : ∑ k, (c + (Pi.single i t : K → U)) k - ∑ k, c k = t := by rw [hsum]; abel
      simp only [et, add_sub_cancel_left]; exact this
  · rw [recd_neg j ζ hrs] at hr
    rcases hr with ⟨e, he⟩ | ⟨hn, a, ha, hai⟩
    · left
      rw [Phi_neg1 j ζ hrs he] at ho
      simp only [sh] at he ho hrs ⊢
      obtain ⟨⟨e1, e2, e3⟩, hv, hu⟩ := h1 _ _ he
      obtain ⟨h', z', κ, w⟩ := e
      simp only [vv, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, -, -⟩ := hv
      subst ho
      have hdir : dirO (F := F) ((hX, c), z) (δ, hX + (δ:F) • i, w, ∑ k, (c + (Pi.single i t : K → U)) k) = (i, δ) := by
        simp only [dirO]; rw [add_sub_cancel_left, hsm]
      refine ⟨hdir.symm, by simp only [hsum]; abel, ?_, ?_⟩
      · refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
        obtain ⟨-, a1, a2⟩ := mem_filter.1 ha
        rw [hdir] at a1 a2
        have hne : a ≠ (i, δ) := fun h => a1 (by rw [h])
        have := e3 _ (mem_TT_pair (F := F) (Ne.symm a1))
        simp only at this a2
        rw [cs_pair hne.symm, Cp_line _ _ (li.ne hne.symm), Cp_comm, a2] at this; cases this
      · rw [hdir]; have := hu (some (i, δ)); simp only [vv, Ca_line] at this; exact this
    · right
      rw [Phi_neg2 j ζ hrs hn ha] at ho
      simp only [sh] at hn ha hai ho hrs ⊢
      subst ho
      have hp := ch_spec j ζ ha
      set w := ff j ζ a (z + Az j ζ (i, δ) x) with hw
      have hdir : dirO (F := F) ((hX, c), z) (δ, hX + (δ:F) • i, w, ∑ k ∈ univ.erase a.1, (c + (Pi.single i t : K → U)) k) = (i, δ) := by
        simp only [dirO]; rw [add_sub_cancel_left, hsm]
      have hne : a ≠ (i, δ) := fun h => hai (by rw [h])
      have hl0 : lam j ζ (i, δ) - lam j ζ a ≠ 0 := sub_ne_zero.2 (li.ne hne.symm)
      have hx : (lam j ζ (i, δ) - lam j ζ a)⁻¹ • (w - ff j ζ a z) = x := by
        rw [hw, ff_line, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hl0, one_smul]
      refine ⟨a, mem_filter.2 ⟨mem_univ _, by rw [hdir]; exact hai, ?_⟩, Or.inl ?_⟩
      · rw [hdir]
        have e : Cp j ζ a (i, δ) z w = Ca j ζ a (z + Az j ζ (i, δ) x) := by
          rw [Cp_comm, ← Cp_line _ _ (li.ne hne.symm) z x w, Cp_comm, Cp, ← hw]
          have h3 : ff j ζ (i, δ) (z + Az j ζ (i, δ) x) = ff j ζ a (z + Az j ζ (i, δ) x) +
              (lam j ζ a - lam j ζ (i, δ)) • S1 (z + Az j ζ (i, δ) x) := by
            simp only [ff, sub_smul]; abel
          have hl0' : lam j ζ a - lam j ζ (i, δ) ≠ 0 := sub_ne_zero.2 (li.ne hne)
          rw [h3, ← hw, sub_self, smul_zero, Az_zero, add_zero, sub_add_cancel_left, smul_neg, smul_smul,
            inv_mul_cancel₀ hl0', one_smul, Ca]
        rw [e]; exact hp.1
      · simp only [candA, hdir, hx]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [← Finset.sum_sub_distrib]; simp only [Pi.add_apply, add_sub_cancel_left]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (mem_erase.2 ⟨Ne.symm hai, mem_univ _⟩) h

/-- repeated outputs are paid for by pairs of marks -/
lemma count_X {W0 W : Finset V} {d0 : K × V × U} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {tb : K × V → Υ → Finset (Fˣ × U)}
    (h1 : ∀ u e, m1 u = some e → El1 (F := F) j ζ W0 ω e ∧ vv j ζ () e u.1 = u.2 ∧ ∀ i, m1 (i, vv j ζ () e i) = some e)
    (h2 : ∀ u e, m2 u = some e → El2 j ζ tb W ω e ∧ vv j ζ 0 e u.1 = u.2 ∧ ∀ i, m2 (i, vv j ζ 0 e i) = some e)
    (X : St K V U) (P : Finset (Act F K V U))
    (hP : ∀ b ∈ P, (b.1.2, b.2.2) ∉ tb (aB L b.1 b.2.1) (ω.2.2 (aB L b.1 b.2.1))) :
    (P.filter fun b => recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)).card ≤
      (P.image fun b => (b.1.2, Phi j ζ d0 W ω m1 m2 (sh j ζ b X))).card +
        ∑ o, (bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) := by
  set S := P.filter fun b => recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X) with hS
  set g : Act F K V U → Fˣ × K × V × U := fun b => (b.1.2, Phi j ζ d0 W ω m1 m2 (sh j ζ b X)) with hg
  have hfib : ∀ o, (S.filter fun b => g b = o).card ≤ 1 + (bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) := by
    intro o
    set T := S.filter fun b => g b = o with hT
    have hd := fun b (hb : b ∈ T) => rec_data hj hz (d0 := d0) h1 h2 X b o
      (mem_filter.1 (mem_filter.1 hb).1).2 (mem_filter.1 hb).2
    have hPT : ∀ b ∈ T, b ∈ P := fun b hb => (mem_filter.1 (mem_filter.1 hb).1).1
    have azinj : ∀ (a : Dir F K) (x y : V), X.2 + Az j ζ a x = X.2 + Az j ζ a y → x = y := by
      intro a x y h; have := congrArg S1 (add_left_cancel h); simpa using this
    by_cases hbad : bad j ζ ω X o = ∅
    · have : T.card ≤ 1 := by
        refine Finset.card_le_one.2 fun b hb b' hb' => ?_
        rcases hd b hb with ⟨a1, a2, -, a4⟩ | ⟨a, ha, -⟩
        · rcases hd b' hb' with ⟨a1', a2', -, a4'⟩ | ⟨a, ha, -⟩
          · rw [a4] at a4'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at a4'
            rw [a1, a1'] at a4'
            exact Prod.ext (a1.trans a1'.symm) (Prod.ext (azinj _ _ _ a4'.1) (a2.trans a2'.symm))
          · rw [hbad] at ha; simp at ha
        · rw [hbad] at ha; simp at ha
      omega
    · have h3 : T.card ≤ (bad j ζ ω X o).card := by
        refine card_le_of_cover _ _ (fun b a => (b = candA j ζ X o a) ∨ _) (fun b hb => (hd b hb).resolve_left
          fun h => hbad h.2.2.1) ?_
        intro a ha b hb b' hb' hh hh'
        rcases hh with h | ⟨a1, a2, a3, a4⟩ <;> rcases hh' with h' | ⟨a1', a2', a3', a4'⟩
        · exact h.trans h'.symm
        · exact absurd a1' (h ▸ hP b (hPT b hb))
        · exact absurd a1 (h' ▸ hP b' (hPT b' hb'))
        · rw [a4] at a4'; simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true] at a4'
          rw [← a2, ← a2'] at a4'
          exact Prod.ext (a2.symm.trans a2') (Prod.ext (azinj _ _ _ a4') (a3.trans a3'.symm))
      have h4 : 0 < (bad j ζ ω X o).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hbad)
      obtain ⟨n, hn⟩ : ∃ n, (bad j ζ ω X o).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h4).symm⟩
      rw [hn] at h3 ⊢; simp only [Nat.add_sub_cancel]; nlinarith
  calc S.card = ∑ o ∈ P.image g, (S.filter fun b => g b = o).card :=
        Finset.card_eq_sum_card_fiberwise fun b hb => mem_image_of_mem _ (mem_filter.1 hb).1
    _ ≤ ∑ o ∈ P.image g, (1 + (bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1)) := Finset.sum_le_sum fun o _ => hfib o
    _ = (P.image g).card + ∑ o ∈ P.image g, (bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ _ := by gcongr; exact Finset.subset_univ _
end cnt
end KG

namespace KG
open Finset Classical
section cnt2
variable {F L K V U Υ : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [Fintype Υ]
  [AddCommGroup U] [Fintype U]
variable {j : K →ₗ[F] L} {ζ : L}

lemma sh_bij (b : Act F K V U) : Function.Bijective (sh j ζ b : St K V U → St K V U) := by
  apply Finite.injective_iff_bijective.1
  intro X Y h
  simp only [sh, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext (Prod.ext h.1.1 h.1.2) h.2

/-- why an arrival can be lost -/
lemma lost_le {W0 W : Finset V} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {tb : K × V → Υ → Finset (Fˣ × U)} (i : K) (Y : St K V U) :
    ind (¬ recd j ζ W ω m1 m2 i Y) ≤ ind ((none, (Y.1, Y.2, 0, 0)) ∈ live (V02 (F := F) j ζ tb W ω) m2) +
      ind ((none, (Y.1.1, Y.2, (), 0)) ∈ live (V01 (F := F) j ζ W0 ω) m1) +
      ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) * ind (ff j ζ a Y.2 ∉ W) +
      ∑ a : Dir F K, ind (a.1 = i) * ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) := by
  have n1 : 0 ≤ ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) * ind (ff j ζ a Y.2 ∉ W) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have n2 : 0 ≤ ∑ a : Dir F K, ind (a.1 = i) * ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have n3 := ind_nonneg ((none, (Y.1, Y.2, 0, 0)) ∈ live (V02 (F := F) j ζ tb W ω) m2)
  have n4 := ind_nonneg ((none, (Y.1.1, Y.2, (), 0)) ∈ live (V01 (F := F) j ζ W0 ω) m1)
  by_cases hr : recd j ζ W ω m1 m2 i Y
  · rw [ind_false (not_not.2 hr)]; positivity
  rw [ind_true hr]
  by_cases hrs : ω.2.1 (Y.1.1, Y.2) = true
  · rw [recd_pos j ζ hrs] at hr
    have : (none, (Y.1, Y.2, 0, 0)) ∈ live (V02 (F := F) j ζ tb W ω) m2 := by
      rw [mem_live]; refine ⟨mem_filter.2 ⟨mem_univ _, rfl, rfl, hrs⟩, ?_⟩
      exact Option.eq_none_iff_forall_ne_some.2 fun e he => hr ⟨e, he⟩
    rw [ind_true this]; linarith
  · rw [recd_neg j ζ hrs] at hr; push Not at hr
    have hn : m1 (none, (Y.1.1, Y.2, (), 0)) = none := Option.eq_none_iff_forall_ne_some.2 fun e he => hr.1 e he
    by_cases hm : ∃ a : Dir F K, ω.1 (Y.1.1, Ca j ζ a Y.2) = true
    swap
    · push Not at hm
      have : (none, (Y.1.1, Y.2, (), 0)) ∈ live (V01 (F := F) j ζ W0 ω) m1 := by
        rw [mem_live]; refine ⟨mem_filter.2 ⟨mem_univ _, rfl, by simpa using hrs, fun a => by simpa using hm a⟩, hn⟩
      rw [ind_true this]; linarith
    · obtain ⟨a, ha⟩ := hm
      by_cases haW : ff j ζ a Y.2 ∈ W
      · have hh : ∃ a, prop F j ζ W ω Y.1.1 Y.2 a := ⟨a, ha, haW⟩
        obtain ⟨a', ha'⟩ : ∃ a', ch F j ζ W ω Y.1.1 Y.2 = some a' := ⟨_, by unfold ch; rw [dif_pos hh]⟩
        have h3 := hr.2 hn a' ha'
        have h4 := Finset.single_le_sum (f := fun a : Dir F K => ind (a.1 = i) * ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true))
          (fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_univ a')
        simp only [ind_true h3, ind_true (ch_spec j ζ ha').1] at h4; linarith
      · have h4 := Finset.single_le_sum (f := fun a : Dir F K => ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) * ind (ff j ζ a Y.2 ∉ W))
          (fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_univ a)
        simp only [ind_true ha, ind_true haW] at h4; linarith

variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz
lemma core_det {W0 W : Finset V} {d0 : K × V × U} {ω : Base (Pt K V) (K × V) Υ} {m1 : M1 F K V} {m2 : M2 F K V U}
    {tb : K × V → Υ → Finset (Fˣ × U)}
    (h1 : ∀ u e, m1 u = some e → El1 (F := F) j ζ W0 ω e ∧ vv j ζ () e u.1 = u.2 ∧ ∀ i, m1 (i, vv j ζ () e i) = some e)
    (h2 : ∀ u e, m2 u = some e → El2 j ζ tb W ω e ∧ vv j ζ 0 e u.1 = u.2 ∧ ∀ i, m2 (i, vv j ζ 0 e i) = some e)
    (P : Finset (Act F K V U))
    (hP : ∀ b ∈ P, (b.1.2, b.2.2) ∉ tb (aB L b.1 b.2.1) (ω.2.2 (aB L b.1 b.2.1))) :
    ∑ X : St K V U, ((P.card : ℝ) - ((P.image fun b => (b.1.2, Phi j ζ d0 W ω m1 m2 (sh j ζ b X))).card : ℝ)) ≤
      Fintype.card (Act F K V U) * (((live (V02 (F := F) j ζ tb W ω) m2).card : ℝ) +
        Fintype.card (K → U) * ((live (V01 (F := F) j ζ W0 ω) m1).card : ℝ) +
        ∑ Y : St K V U, ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) * ind (ff j ζ a Y.2 ∉ W)) +
      (Fintype.card Fˣ * (Fintype.card V * Fintype.card U)) *
        ∑ Y : St K V U, ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) +
      ∑ X : St K V U, ∑ o, (((bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ) := by
  have s1 : ∀ X : St K V U, (P.card : ℝ) - ((P.image fun b => (b.1.2, Phi j ζ d0 W ω m1 m2 (sh j ζ b X))).card : ℝ) ≤
      ∑ b : Act F K V U, ind (¬ recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)) +
        ∑ o, (((bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ) := by
    intro X
    have a1 := count_X hj hz (d0 := d0) h1 h2 X P hP
    have a2 := Finset.card_filter_add_card_filter_not (s := P) (fun b => recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X))
    have a3 : ((P.filter fun b => ¬ recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)).card : ℝ) ≤
        ∑ b : Act F K V U, ind (¬ recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)) := by
      rw [← sum_ind]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => ind_nonneg _
    have a4 : ((P.filter fun b => recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)).card : ℝ) ≤
        (((P.image fun b => (b.1.2, Phi j ζ d0 W ω m1 m2 (sh j ζ b X))).card +
          ∑ o, (bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ) := by exact_mod_cast a1
    have a5 : ((P.filter fun b => recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)).card : ℝ) +
      ((P.filter fun b => ¬ recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)).card : ℝ) = P.card := by exact_mod_cast a2
    push_cast at a4 ⊢; linarith
  refine (Finset.sum_le_sum fun X _ => s1 X).trans ?_
  rw [Finset.sum_add_distrib]; refine add_le_add ?_ le_rfl
  rw [Finset.sum_comm]
  have s2 : ∀ b : Act F K V U, ∑ X : St K V U, ind (¬ recd j ζ W ω m1 m2 b.1.1 (sh j ζ b X)) =
      ∑ Y : St K V U, ind (¬ recd j ζ W ω m1 m2 b.1.1 Y) := fun b =>
    (sh_bij (j := j) (ζ := ζ) b).sum_comp fun Y => ind (¬ recd j ζ W ω m1 m2 b.1.1 Y)
  simp only [s2]
  have c2 : ∑ Y : St K V U, ind ((none, (Y.1, Y.2, 0, 0)) ∈ live (V02 (F := F) j ζ tb W ω) m2) ≤
      ((live (V02 (F := F) j ζ tb W ω) m2).card : ℝ) := by
    rw [sum_ind]; norm_cast
    refine Finset.card_le_card_of_injOn (fun Y : St K V U => (none, (Y.1, Y.2, 0, 0))) (fun Y hY => (mem_filter.1 hY).2) ?_
    intro Y _ Y' _ h; simp only [Prod.mk.injEq, true_and, and_true] at h; exact Prod.ext h.1 h.2
  have c1 : ∑ Y : St K V U, ind ((none, (Y.1.1, Y.2, (), 0)) ∈ live (V01 (F := F) j ζ W0 ω) m1) ≤
      Fintype.card (K → U) * ((live (V01 (F := F) j ζ W0 ω) m1).card : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    simp only
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]; gcongr
    rw [← Fintype.sum_prod_type' (f := fun (h : K) (z : K → V × V) => ind ((none, (h, z, (), 0)) ∈ live (V01 (F := F) j ζ W0 ω) m1)), sum_ind]
    norm_cast
    refine Finset.card_le_card_of_injOn (fun Y : K × (K → V × V) => (none, (Y.1, Y.2, (), 0))) (fun Y hY => (mem_filter.1 hY).2) ?_
    intro Y _ Y' _ h; simp only [Prod.mk.injEq, true_and, and_true] at h; exact Prod.ext h.1 h.2
  set S3 := ∑ Y : St K V U, ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) * ind (ff j ζ a Y.2 ∉ W)
  have s3 : ∀ b : Act F K V U, ∑ Y : St K V U, ind (¬ recd j ζ W ω m1 m2 b.1.1 Y) ≤
      ((live (V02 (F := F) j ζ tb W ω) m2).card : ℝ) + Fintype.card (K → U) * ((live (V01 (F := F) j ζ W0 ω) m1).card : ℝ) + S3 +
        ∑ Y : St K V U, ∑ a : Dir F K, ind (a.1 = b.1.1) * ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) := by
    intro b
    refine (Finset.sum_le_sum fun Y _ => lost_le (W0 := W0) (tb := tb) b.1.1 Y).trans ?_
    simp only [Finset.sum_add_distrib]; gcongr
  refine (Finset.sum_le_sum fun b _ => s3 b).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]; congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]; congr 1
  simp only [Fintype.sum_prod_type, Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have : ∑ i : K, ind (a.1 = i) = 1 := by simp [ind]
  rw [this, Fintype.card_prod]; push_cast; ring

variable {p α : ℝ} {wt : K × V → Υ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
  (hw : ∀ i, IsP (wt i))
include hp0 hp1 ha0 ha1 hw
omit hj hz in
lemma Ex_mark (x : Pt K V) : Ex (μb p α wt) (fun ω => ind (ω.1 x = true)) = p := by
  have := Ex_tst (P := Pt K V) (β := 1) hp0 hp1 ha0 ha1 hw true true {x} ∅ ∅ (fun _ _ => True) (by simp)
  have e : tst (P := Pt K V) (Blk := K × V) (Υ := Υ) true true {x} ∅ ∅ (fun _ _ => True) = fun ω => ind (ω.1 x = true) := by
    funext ω; simp [tst, ind_true]
  rw [e] at this; rw [this]; simp [bern]
omit hj hz in
lemma Ex_mark2 {x y : Pt K V} (h : x ≠ y) : Ex (μb p α wt) (fun ω => ind (ω.1 x = true) * ind (ω.1 y = true)) = p^2 := by
  have := Ex_tst (P := Pt K V) (β := 1) hp0 hp1 ha0 ha1 hw true true {x, y} ∅ ∅ (fun _ _ => True) (by simp)
  rw [Finset.card_pair h] at this
  have e : tst (P := Pt K V) (Blk := K × V) (Υ := Υ) true true {x, y} ∅ ∅ (fun _ _ => True) =
      fun ω => ind (ω.1 x = true) * ind (ω.1 y = true) := by
    funext ω; rw [← ind_and]; simp [tst, ind_true]
  rw [e] at this; rw [this]; simp [bern]

lemma Ex_bad (X : St K V U) (o : Fˣ × K × V × U) :
    Ex (μb p α wt) (fun ω => (((bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ)) ≤
      Fintype.card (Dir F K)^2 * (p^2 + ind (¬ Reg j ζ X.2 o.2.2.1)) := by
  have hμ : IsP (μb (P := Pt K V) p α wt) := isP_μb hp0 hp1 ha0 ha1 hw
  set b := dirO X o with hb
  set mk : Base (Pt K V) (K × V) Υ → Dir F K → Prop := fun ω a => ω.1 (o.2.1, Cp j ζ a b X.2 o.2.2.1) = true with hmk
  set A := univ.filter fun a : Dir F K => a.1 ≠ b.1 with hA
  have e : ∀ ω, (((bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ) =
      ∑ x ∈ A.offDiag, ind (mk ω x.1) * ind (mk ω x.2) := by
    intro ω
    have h1 : bad j ζ ω X o = A.filter (mk ω) := by ext a; simp [bad, hA, hmk, hb]
    rw [h1, Nat.mul_sub_one, ← Finset.offDiag_card]
    simp only [← ind_and]; rw [sum_ind]; congr 2
    ext x; simp only [mem_offDiag, mem_filter]; tauto
  simp only [e]; rw [Ex_sum]
  have hc : (A.offDiag.card : ℝ) ≤ Fintype.card (Dir F K)^2 := by
    rw [Finset.offDiag_card, sq]
    have : A.card ≤ Fintype.card (Dir F K) := Finset.card_le_univ _
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.mul_le_mul this this)
  have hq : 0 ≤ p^2 + ind (¬ Reg j ζ X.2 o.2.2.1) := add_nonneg (sq_nonneg _) (ind_nonneg _)
  refine le_trans (Finset.sum_le_card_nsmul _ _ (p^2 + ind (¬ Reg j ζ X.2 o.2.2.1)) ?_) ?_
  · rintro ⟨a, a'⟩ hx
    simp only [mem_offDiag, hA, mem_filter, mem_univ, true_and] at hx
    by_cases hr : Reg j ζ X.2 o.2.2.1
    · rw [ind_false (not_not.2 hr), add_zero]; refine le_of_eq (Ex_mark2 hp0 hp1 ha0 ha1 hw ?_)
      intro h
      have h' := (Prod.ext_iff.1 h).2
      have n1 : a ≠ b := fun h => hx.1 (by rw [h])
      have n2 : a' ≠ b := fun h => hx.2.1 (by rw [h])
      simp only at h'
      rw [← cs_pair n1, ← cs_pair n2] at h'
      have := cs_injOn hj hz hr (mem_TT_pair hx.1) (mem_TT_pair hx.2.1) h'
      exact hx.2.2 (Sym2.congr_left.1 this)
    · rw [ind_true hr]
      calc _ ≤ Ex (μb p α wt) (fun _ => (1:ℝ)) := Ex_mono hμ fun ω => mul_le_one₀ (ind_le_one _) (ind_nonneg _) (ind_le_one _)
        _ = 1 := Ex_const hμ _
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  · rw [nsmul_eq_mul]; gcongr

/-- expected total of all losses -/
lemma core_E (W : Finset V) :
    Ex (μb p α wt) (fun ω => Fintype.card (Act F K V U) *
        (∑ Y : St K V U, ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) * ind (ff j ζ a Y.2 ∉ W)) +
      (Fintype.card Fˣ * (Fintype.card V * Fintype.card U)) *
        ∑ Y : St K V U, ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) +
      ∑ X : St K V U, ∑ o, (((bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ)) ≤
    Fintype.card (St K V U) * Fintype.card (Act F K V U) * (Fintype.card (Dir F K) * p * (1 - W.card / Fintype.card V) +
      Fintype.card Fˣ * p + Fintype.card (Dir F K)^2 * (p^2 + (1 + Fintype.card (Dir F K)) / Fintype.card V)) := by
  have hμ : IsP (μb (P := Pt K V) p α wt) := isP_μb hp0 hp1 ha0 ha1 hw
  have hM : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hAct : (Fintype.card (Act F K V U) : ℝ) = Fintype.card (Dir F K) * (Fintype.card V * Fintype.card U) := by
    simp [Fintype.card_prod]
  have hSt : (Fintype.card (St K V U) : ℝ) = Fintype.card (K × (K → U)) * Fintype.card (K → V × V) := by
    simp only [Fintype.card_prod]; push_cast; ring
  rw [Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_sum, Ex_sum, Ex_sum]
  simp only [Ex_sum, Ex_mul_right, Ex_mark hp0 hp1 ha0 ha1 hw]
  -- equidistribution of `ff`
  have f1 : ∀ a : Dir F K, ∑ z : K → V × V, ind (ff j ζ a z ∉ W) =
      Fintype.card (K → V × V) * (1 - W.card / Fintype.card V) := by
    intro a
    let φ : (K → V × V) →+ V := ⟨⟨ff j ζ a, by simp [ff, S1, S2]⟩, fun x y => by
      simp only [ff, S1_add, S2_add, smul_add]; abel⟩
    have hs : Function.Surjective φ := by
      intro x; refine ⟨Pi.single 0 (0, x), ?_⟩
      have h1 : S1 (Pi.single 0 (0, x) : K → V × V) = 0 := by
        rw [S1]; refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      have h2 : S2 (Pi.single 0 (0, x) : K → V × V) = x := by
        rw [S2, Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      change ff j ζ a _ = x; rw [ff, h1, h2]; simp
    have h3 := card_fib φ hs Wᶜ
    have h4 : ((univ.filter fun g => φ g ∈ Wᶜ).card : ℝ) = ∑ z : K → V × V, ind (ff j ζ a z ∉ W) := by
      rw [sum_ind]; congr 2; ext g; simp [φ]
    have h5 : ((univ.filter fun g => φ g ∈ Wᶜ).card : ℝ) * Fintype.card V = Fintype.card (K → V × V) * (Wᶜ.card : ℝ) := by
      exact_mod_cast h3
    have h6 : (Wᶜ.card : ℝ) = Fintype.card V - W.card := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
    rw [← h4, eq_div_of_mul_eq hM.ne' h5, h6]; field_simp
  have t1 : ∑ Y : St K V U, ∑ a : Dir F K, p * ind (ff j ζ a Y.2 ∉ W) =
      Fintype.card (St K V U) * (Fintype.card (Dir F K) * p * (1 - W.card / Fintype.card V)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have : ∀ a : Dir F K, ∑ Y : St K V U, ind (ff j ζ a Y.2 ∉ W) =
        Fintype.card (St K V U) * (1 - W.card / Fintype.card V) := by
      intro a; rw [Fintype.sum_prod_type]; simp only; rw [Finset.sum_const, card_univ, nsmul_eq_mul, f1 a, hSt]; ring
    simp only [this, Finset.sum_const, card_univ, nsmul_eq_mul]; ring
  have t2 : ∑ Y : St K V U, ∑ a : Dir F K, p = Fintype.card (St K V U) * (Fintype.card (Dir F K) * p) := by
    simp only [Finset.sum_const, card_univ, nsmul_eq_mul]
  have g1 : ∀ z : K → V × V, ∑ w : V, ind (¬ Reg j ζ z w) ≤ Fintype.card V * ind (S1 z = 0) + Fintype.card (Dir F K) := by
    intro z
    by_cases h : S1 z = 0
    · rw [ind_true h, mul_one]
      calc _ ≤ ∑ w : V, (1:ℝ) := Finset.sum_le_sum fun _ _ => ind_le_one _
        _ = Fintype.card V := by simp
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · rw [ind_false h, mul_zero, zero_add, sum_ind, Finset.filter_not]
      exact_mod_cast irreg_W hj hz z h univ
  have hker := card_ker (K := K) (V := V)
  have t3 : ∑ X : St K V U, ∑ o : Fˣ × K × V × U, Ex (μb p α wt) (fun ω => (((bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ)) ≤
      Fintype.card (St K V U) * Fintype.card (Act F K V U) *
        (Fintype.card (Dir F K)^2 * (p^2 + (1 + Fintype.card (Dir F K)) / Fintype.card V)) := by
    refine (Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun o _ => Ex_bad hj hz hp0 hp1 ha0 ha1 hw X o).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have u1 : ∑ X : St K V U, ∑ o : Fˣ × K × V × U, p^2 = Fintype.card (St K V U) * Fintype.card (Act F K V U) * p^2 := by
      simp only [Finset.sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod]; push_cast; ring
    have u2 : ∑ X : St K V U, ∑ o : Fˣ × K × V × U, ind (¬ Reg j ζ X.2 o.2.2.1) ≤
        Fintype.card (St K V U) * Fintype.card (Act F K V U) * ((1 + Fintype.card (Dir F K)) / Fintype.card V) := by
      have v1 : ∀ X : St K V U, ∑ o : Fˣ × K × V × U, ind (¬ Reg j ζ X.2 o.2.2.1) =
          (Fintype.card (Dir F K) * Fintype.card U) * ∑ w : V, ind (¬ Reg j ζ X.2 w) := by
        intro X; simp only [Fintype.sum_prod_type, Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod]
        push_cast; ring
      simp only [v1]; rw [← Finset.mul_sum]
      have v2 : ∑ X : St K V U, ∑ w : V, ind (¬ Reg j ζ X.2 w) ≤ Fintype.card (St K V U) * (1 + Fintype.card (Dir F K)) := by
        refine (Finset.sum_le_sum fun X _ => g1 X.2).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type]; simp only
        rw [Finset.sum_const, ← Finset.mul_sum, sum_ind, Finset.sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm (Fintype.card V : ℝ), hker, hSt]
        ring
      calc _ ≤ (Fintype.card (Dir F K) * Fintype.card U : ℝ) * (Fintype.card (St K V U) * (1 + Fintype.card (Dir F K))) := by gcongr
        _ = _ := by rw [hAct]; field_simp
    rw [u1]
    calc _ ≤ (Fintype.card (Dir F K) : ℝ)^2 * (Fintype.card (St K V U) * Fintype.card (Act F K V U) * p^2 +
          Fintype.card (St K V U) * Fintype.card (Act F K V U) * ((1 + Fintype.card (Dir F K)) / Fintype.card V)) := by gcongr
      _ = _ := by ring
  rw [t1, t2]
  refine (add_le_add_right t3 _).trans (le_of_eq ?_)
  rw [hAct]; ring
end cnt2
end KG

namespace KG
open Finset Classical
section core
variable {F L K : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [Fintype F] [Fintype K] [CharP F 2]
variable (j : K →ₗ[F] L) (ζ : L)

/-- numbers of points of the two hypergraphs -/
noncomputable abbrev N1 (K V : Type) [Fintype K] [Fintype V] : ℕ := Fintype.card K * Fintype.card (K → V × V)
noncomputable abbrev N2 (K V U : Type) [Fintype K] [Fintype V] [Fintype U] : ℕ :=
  Fintype.card (K × (K → U)) * Fintype.card (K → V × V)

section psi
variable {V U Υ : Type} [AddCommGroup V] [Module L V] [Fintype V] [Fintype Υ] [AddCommGroup U] [Fintype U]
noncomputable def Psi (d0 : K × V × U) (W0 W : Finset V) (s1 s2 : ℕ) (tb : K × V → Υ → Finset (Fˣ × U))
    (ω : Base (Pt K V) (K × V) Υ) (o1 : Fin (s1 * N1 K V) → E1 K V) (o2 : Fin (s2 * N2 K V U) → Pt2 K V U) :
    St K V U → K × V × U :=
  Phi j ζ d0 W ω (Mt (vv j ζ ()) (El1 (F := F) j ζ W0 ω) _ o1) (Mt (vv j ζ 0) (El2 (F := F) j ζ tb W ω) _ o2)
/-- blocks consulted for the colour of `Y` -/
noncomputable def QQ (s2 : ℕ) (o2 : Fin (s2 * N2 K V U) → Pt2 K V U) (Y : St K V U) : Finset (K × V) :=
  Qy (vv (F := F) j ζ 0) (fun e : Pt2 K V U => univ.image fun a : Dir F K => blk j ζ a e.2.2.1 e.2.1 e.2.2.2) _ o2
    (none, (Y.1, Y.2, 0, 0))
variable {j ζ}
lemma Psi_congr {d0 : K × V × U} {W0 W : Finset V} {s1 s2 : ℕ} {tb tb' : K × V → Υ → Finset (Fˣ × U)}
    {ω : Base (Pt K V) (K × V) Υ} {o1 : Fin (s1 * N1 K V) → E1 K V} {o2 : Fin (s2 * N2 K V U) → Pt2 K V U}
    {Y : St K V U} (h : ∀ b ∈ QQ (F := F) j ζ s2 o2 Y, tb b (ω.2.2 b) = tb' b (ω.2.2 b)) :
    Psi j ζ d0 W0 W s1 s2 tb ω o1 o2 Y = Psi j ζ d0 W0 W s1 s2 tb' ω o1 o2 Y := by
  have := Qy_spec (v := vv (F := F) j ζ 0) (q := fun e : Pt2 K V U => univ.image fun a : Dir F K => blk j ζ a e.2.2.1 e.2.1 e.2.2.2)
    (agr := fun b => tb b (ω.2.2 b) = tb' b (ω.2.2 b)) (El := El2 (F := F) j ζ tb W ω) (El' := El2 (F := F) j ζ tb' W ω)
    (by
      intro e he
      have he' : ∀ a : Dir F K, _ := fun a => he _ (mem_image_of_mem _ (mem_univ a))
      unfold El2
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun a => ?_
      rw [he' a]) _ o2 (none, (Y.1, Y.2, 0, 0)) h
  unfold Psi Phi; rw [this]
end psi

variable {j ζ}
variable (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
include hj hz

lemma card_Z (V : Type) [Fintype V] [Nonempty V] : Fintype.card V * Fintype.card V ≤ Fintype.card (K → V × V) := by
  rw [Fintype.card_fun, Fintype.card_prod]
  exact Nat.le_self_pow (Fintype.card_pos (α := K)).ne' _

set_option maxHeartbeats 1000000 in
lemma core_all {p β ρ α ξ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ0 : 0 < ρ)
    (hα : α = 1 - ρ) (hα0 : 0 < α) (hbal : α = (Fintype.card K - 1) * ρ * p * β)
    (hξ : 0 < ξ) : ∃ (M0 s1 s2 : ℕ) (C1 : ℝ), 0 ≤ C1 ∧ ∀ (V : Type) [AddCommGroup V] [Module L V] [Fintype V],
      M0 ≤ Fintype.card V → 1 ≤ ρ * Fintype.card V → ∃ W0 W : Finset V, W0 ⊆ W ∧ W.Nonempty ∧ (W.card : ℝ) ≤ ρ * Fintype.card V ∧
      ρ * Fintype.card V ≤ W.card + 1 ∧
      ∀ (U Υ : Type) [AddCommGroup U] [Fintype U] [Fintype Υ] (d0 : K × V × U) (wt : K × V → Υ → ℝ)
        (hw : ∀ i, IsP (wt i)) (tb : K × V → Υ → Finset (Fˣ × U))
        (htb : ∀ i x, Ex (wt i) (fun u => ind (x ∈ tb i u)) = β),
        (∀ (Y : St K V U), Ex (unif (Fin (s2 * N2 K V U) → Pt2 K V U)) (fun o2 => ((QQ (F := F) j ζ s2 o2 Y).card : ℝ)) ≤ C1) ∧
        ∀ P : Base (Pt K V) (K × V) Υ → Finset (Act F K V U),
          (∀ ω, ∀ b ∈ P ω, (b.1.2, b.2.2) ∉ tb (aB L b.1 b.2.1) (ω.2.2 (aB L b.1 b.2.1))) →
          Ex (μb p α wt) (fun ω => Ex (unif (Fin (s1 * N1 K V) → E1 K V)) fun o1 =>
            Ex (unif (Fin (s2 * N2 K V U) → Pt2 K V U)) fun o2 => ∑ X : St K V U,
              (((P ω).card : ℝ) - (((P ω).image fun b => (b.1.2, Psi j ζ d0 W0 W s1 s2 tb ω o1 o2 (sh j ζ b X))).card : ℝ))) ≤
          Fintype.card (St K V U) * Fintype.card (Act F K V U) * (2 * ξ +
            (Fintype.card (Dir F K) * p * (α + 1 / Fintype.card V) + Fintype.card Fˣ * p +
              Fintype.card (Dir F K)^2 * (p^2 + (1 + Fintype.card (Dir F K)) / Fintype.card V))) := by
  set r := Fintype.card (Dir F K) with hr
  set m := Fintype.card K with hm
  have hr1 : 1 ≤ r := Fintype.card_pos
  have hm0 : 1 ≤ m := Fintype.card_pos
  have hmr : (0:ℝ) < m := by exact_mod_cast hm0
  have hm1 : (0:ℝ) < m - 1 := by
    by_contra h; push Not at h
    have : ((m:ℝ) - 1) * ρ * p * β ≤ 0 := by
      have := mul_nonneg (mul_nonneg hρ0.le hp0.le) hβ0.le
      nlinarith
    linarith
  have hK : ∃ κ : K, κ ≠ 0 := by
    have : 1 < Fintype.card K := by have : (1:ℝ) < m := by linarith
                                    exact_mod_cast this
    haveI := Fintype.one_lt_card_iff_nontrivial.1 this
    exact exists_ne 0
  obtain ⟨κ, hκ⟩ := hK
  set t := (Ek F κ).card with ht
  have ht2 : 2 * t = r := Ek_card hκ
  have ht1 : 1 ≤ t := by omega
  have hα1 : α ≤ 1 := by linarith
  have hq0 : 0 < 1 - p := by linarith
  set c1 : ℝ := (1-α) * (1-p)^(nLn F K) with hc1
  have hc10 : 0 < c1 := by rw [hc1, hα]; have := pow_pos hq0 (nLn F K); nlinarith
  have hc11 : c1 ≤ 1 := by
    rw [hc1]; exact mul_le_one₀ (by linarith) (pow_nonneg hq0.le _) (pow_le_one₀ hq0.le (by linarith))
  set c2 : ℝ := α * (p^(t-1) * β^(r-1)) / m with hc2
  have hc20 : 0 < c2 := by positivity
  have hc21 : c2 ≤ 1 := by
    rw [hc2, div_le_one hmr]
    have : α * (p^(t-1) * β^(r-1)) ≤ 1 := mul_le_one₀ hα1 (by positivity)
      (mul_le_one₀ (pow_le_one₀ hp0.le hp1.le) (by positivity) (pow_le_one₀ hβ0.le hβ1.le))
    have : (1:ℝ) ≤ m := by exact_mod_cast hm0
    linarith
  set Ca1 : ℝ := (2 + 2 * (2 * r + 1)^2) + (2 * (1 + (TT F K).card^2) + 2 * (2 * r)^2) with hCa1
  set Ca2 : ℝ := (2 * (1 + r^2 * m) * m + 2 * (2 * m * r + m)^2) +
    (2 * (1 + (TT F K).card^2 + r^2) + 2 * (2 * r)^2) with hCa2
  obtain ⟨s1, M1, hs1, hg1⟩ := exists_goodPar r 1 hr1 le_rfl hc10 (by positivity : 0 ≤ Ca1) hξ
  obtain ⟨s2, M2, hs2, hg2⟩ := exists_goodPar r m hr1 hm0 hc20 (by positivity : 0 ≤ Ca2) hξ
  refine ⟨M1 + M2 + 4 * r + m, s1, s2, r * Real.exp (s2 * (Fintype.card (Option (Dir F K)) + 1)), by positivity, ?_⟩
  intro V _ _ _ hM hMρ
  set M := Fintype.card V with hMd
  have hM0 : 0 < M := Fintype.card_pos
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  obtain ⟨W, -, hWc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (n := ⌊ρ * M⌋₊) (by
    rw [card_univ]; refine Nat.floor_le_of_le ?_; nlinarith)
  have hW1 : (W.card : ℝ) ≤ ρ * M := by rw [hWc]; exact Nat.floor_le (by positivity)
  have hW2 : ρ * M ≤ W.card + 1 := by rw [hWc]; exact (Nat.lt_floor_add_one _).le
  have hWn : W.Nonempty := by
    rw [← Finset.card_pos, hWc]; exact Nat.floor_pos.2 hMρ
  have hpn := pow_pos hq0 (nPr F K)
  obtain ⟨W0, hW0s, hW0c⟩ := Finset.exists_subset_card_eq (s := W) (n := ⌊c1 * M / (1-p)^(nPr F K)⌋₊) (by
    rw [hWc]; refine Nat.floor_le_floor ?_
    rw [div_le_iff₀ hpn, hc1]
    have : (1-p)^(nLn F K) ≤ (1-p)^(nPr F K) := pow_le_pow_of_le_one hq0.le (by linarith) nPr_le
    have h2 : 1 - α = ρ := by linarith
    rw [h2]
    calc ρ * (1-p)^(nLn F K) * M ≤ ρ * (1-p)^(nPr F K) * M := by gcongr
      _ = _ := by ring)
  have hW01 : (W0.card : ℝ) * (1-p)^(nPr F K) ≤ c1 * M := by
    rw [hW0c, ← le_div_iff₀ hpn]; exact Nat.floor_le (by positivity)
  have hW02 : c1 * M ≤ (W0.card + 1 : ℝ) * (1-p)^(nPr F K) := by
    rw [hW0c, ← div_le_iff₀ hpn]; exact (Nat.lt_floor_add_one _).le
  refine ⟨W0, W, hW0s, hWn, hW1, hW2, ?_⟩
  intro U Υ _ _ _ d0 wt hw tb htb
  have hμ : IsP (μb (P := Pt K V) p α wt) := isP_μb hp0.le hp1.le hα0.le hα1 hw
  have hZ := card_Z (K := K) hj hz V
  have hUc : 1 ≤ Fintype.card (K → U) := Fintype.card_pos
  have hN2 : m * M ≤ Fintype.card (K × (K → U)) * Fintype.card (K → V × V) := by
    rw [Fintype.card_prod]
    calc m * M ≤ (m * 1) * (M * M) := by nlinarith [Nat.mul_le_mul_left (m*M) hM0]
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hUc) hZ
  have hEc : Fintype.card (Pt2 K V U) = N2 K V U * (m * M) := by simp only [N2, Fintype.card_prod]; ring
  constructor
  · intro Y
    refine Qy_card (N := N2 K V U) (Δ := m * M) (r := r) (fun e => Finset.card_image_le.trans (by rw [card_univ])) (by omega) ?_ hEc s2 _
    rintro ⟨i, η, z, κ', w⟩; push_cast
    rcases i with _ | a
    · by_cases h : κ' = 0 ∧ w = 0
      · obtain ⟨rfl, rfl⟩ := h
        have := sum_vv_none (j := j) (ζ := ζ) (κ0 := (0:K)) (fun _ => (1:ℝ)) η z
        simp only [one_mul] at this
        rw [this]; simp [hMd, hm]
      · rw [Finset.sum_eq_zero]; · positivity
        rintro ⟨η', z', κ', w'⟩ _; apply ind_false; simp only [vv, Prod.mk.injEq]; tauto
    · by_cases h : S1 z = 0
      · have := sum_vv_some (j := j) (ζ := ζ) (κ0 := (0:K)) (fun _ => (1:ℝ)) a η z κ' w h
        simp only [one_mul] at this
        rw [this]; simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← hMd]
        have : (1:ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith
      · rw [Finset.sum_eq_zero]; · positivity
        rintro ⟨η', z', κ', w'⟩ _; apply ind_false; simp only [vv, Prod.mk.injEq]
        rintro ⟨-, h', -⟩; exact h (h' ▸ S1_Ca _ _ _ _)
  intro P hP
  have e1 := match_ex (κ0 := ()) hj hz (H := K) (Kp := Unit) (k := r) (mm := 1) hr.symm hr1 rfl hc10 hc11 (by positivity : 0 ≤ Ca1) hg1
    (by omega) (by omega) (by
      rw [one_mul]; calc M ≤ 1 * (M * M) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul hm0 hZ) hμ (El1 (F := F) j ζ W0) (V01 (F := F) j ζ W0) (hV_1 hj hz W0)
    (by rintro ω ⟨h, z, κ, w⟩ hx; exact Prod.ext rfl (mem_filter.1 hx).2.1)
    (by rintro ω a ⟨h, z, κ, w⟩ hx; exact (mem_filter.1 hx).2.1)
    (by
      intro η z hs
      refine (hp_1 hj hz hp0.le hp1.le hα0.le hα1 hw W0 c1 hW01 hW02 η z hs).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hMr.le; rw [hCa1]; exact le_add_of_nonneg_right (by positivity))
    (by
      intro a η z κ w hs hne
      refine (hl_1 hj hz hp0.le hp1.le hα0.le hα1 hw W0 c1 hc1 a η z κ w hs hne).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hMr.le; rw [hCa1]; exact le_add_of_nonneg_left (by positivity))
  have hcc2 : c2 * m = α * (p^(t-1) * β^(r-1)) := by rw [hc2]; field_simp
  have hD2 : c2 * (m * M) = (m - 1) * (ρ * M) * (p^t * β^r) := by
    rw [← mul_assoc, hcc2]
    obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le' ht1
    obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr1
    rw [ht', hr']; simp only [Nat.add_sub_cancel]; rw [pow_succ, pow_succ]; nth_rewrite 1 [hbal]; ring
  have e2 := match_ex (κ0 := (0:K)) hj hz (H := K × (K → U)) (Kp := K) (k := r) (mm := m) hr.symm hr1 rfl hc20 hc21 (by positivity : 0 ≤ Ca2) hg2
    (by omega) (by omega) hN2 hμ (El2 (F := F) j ζ tb W) (V02 (F := F) j ζ tb W) (hV_2 hj hz tb W)
    (by rintro ω ⟨h, z, κ, w⟩ hx; have := (mem_filter.1 hx).2; exact Prod.ext this.1 this.2.1)
    (by rintro ω a ⟨h, z, κ, w⟩ hx; exact (mem_filter.1 hx).2.1)
    (by
      intro η z hs
      refine (hp_2 hj hz hp0.le hp1.le hα0.le hα1 hw tb hβ0.le hβ1.le htb W ht2 hD2 hW1 hW2 η z hs).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hMr.le; rw [hCa2]; exact le_add_of_nonneg_right (by positivity))
    (by
      intro a η z κ w hs hne
      refine (hl_2 hj hz hp0.le hp1.le hα0.le hα1 hw tb hβ0.le hβ1.le htb W ht2 hcc2 a η z κ w hs hne).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hMr.le; rw [hCa2]; exact le_add_of_nonneg_left (by positivity))
  have e3 := core_E (U := U) hj hz hp0.le hp1.le hα0.le hα1 hw W
  set A : ℝ := (Fintype.card (Act F K V U) : ℝ) with hA
  have hA0 : 0 ≤ A := by positivity
  set l1 : Base (Pt K V) (K × V) Υ → ℝ := fun ω => Ex (unif (Fin (s1 * N1 K V) → E1 K V)) fun o1 =>
    ((live (V01 (F := F) j ζ W0 ω) (Mt (vv j ζ ()) (El1 (F := F) j ζ W0 ω) _ o1)).card : ℝ) with hl1
  set l2 : Base (Pt K V) (K × V) Υ → ℝ := fun ω => Ex (unif (Fin (s2 * N2 K V U) → Pt2 K V U)) fun o2 =>
    ((live (V02 (F := F) j ζ tb W ω) (Mt (vv j ζ 0) (El2 (F := F) j ζ tb W ω) _ o2)).card : ℝ) with hl2
  set rest : Base (Pt K V) (K × V) Υ → ℝ := fun ω => A *
        (∑ Y : St K V U, ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) * ind (ff j ζ a Y.2 ∉ W)) +
      (Fintype.card Fˣ * (Fintype.card V * Fintype.card U)) *
        ∑ Y : St K V U, ∑ a : Dir F K, ind (ω.1 (Y.1.1, Ca j ζ a Y.2) = true) +
      ∑ X : St K V U, ∑ o, (((bad j ζ ω X o).card * ((bad j ζ ω X o).card - 1) : ℕ) : ℝ) with hrest
  have pt : ∀ ω, (Ex (unif (Fin (s1 * N1 K V) → E1 K V)) fun o1 =>
            Ex (unif (Fin (s2 * N2 K V U) → Pt2 K V U)) fun o2 => ∑ X : St K V U,
              (((P ω).card : ℝ) - (((P ω).image fun b => (b.1.2, Psi j ζ d0 W0 W s1 s2 tb ω o1 o2 (sh j ζ b X))).card : ℝ))) ≤
      A * l2 ω + (A * Fintype.card (K → U)) * l1 ω + rest ω := by
    intro ω
    have : ∀ o1 o2, ∑ X : St K V U,
              (((P ω).card : ℝ) - (((P ω).image fun b => (b.1.2, Psi j ζ d0 W0 W s1 s2 tb ω o1 o2 (sh j ζ b X))).card : ℝ)) ≤
        A * ((live (V02 (F := F) j ζ tb W ω) (Mt (vv j ζ 0) (El2 (F := F) j ζ tb W ω) _ o2)).card : ℝ) +
        ((A * Fintype.card (K → U)) * ((live (V01 (F := F) j ζ W0 ω) (Mt (vv j ζ ()) (El1 (F := F) j ζ W0 ω) _ o1)).card : ℝ) + rest ω) := by
      intro o1 o2
      refine (core_det hj hz (W0 := W0) (d0 := d0) (fun u e => Mt_spec _ _ _ o1 u e) (fun u e => Mt_spec _ _ _ o2 u e) (P ω) (hP ω)).trans
        (le_of_eq ?_)
      simp only [hrest]; ring
    refine (Ex_mono isP_unif fun o1 => Ex_mono isP_unif fun o2 => this o1 o2).trans (le_of_eq ?_)
    simp only [Ex_add, Ex_mul_left, Ex_const (isP_unif)]; simp only [hl1, hl2]; ring
  refine (Ex_mono hμ pt).trans ?_
  rw [Ex_add, Ex_add, Ex_mul_left, Ex_mul_left]
  have hSt : (Fintype.card (St K V U) : ℝ) = m * Fintype.card (K → U) * Fintype.card (K → V × V) := by
    simp only [Fintype.card_prod]; push_cast; ring
  set N : ℝ := (Fintype.card (St K V U) : ℝ) with hN
  have hNn : 0 ≤ N := by positivity
  have q2 : Ex (μb p α wt) l2 ≤ ξ * N := by
    refine e2.trans (le_of_eq ?_); rw [hSt]; simp only [Fintype.card_prod]; push_cast; ring
  have q1 : Fintype.card (K → U) * Ex (μb p α wt) l1 ≤ ξ * N := by
    refine (mul_le_mul_of_nonneg_left e1 (by positivity)).trans (le_of_eq ?_); rw [hSt]; push_cast; ring
  have q3 : Ex (μb p α wt) rest ≤ N * A * (r * p * (α + 1 / M) + Fintype.card Fˣ * p + r^2 * (p^2 + (1 + r) / M)) := by
    refine e3.trans ?_
    have : 1 - (W.card : ℝ) / M ≤ α + 1 / M := by
      have h3 : ρ - 1 / M ≤ (W.card : ℝ) / M := by rw [le_div_iff₀ hMr, sub_mul, one_div_mul_cancel hMr.ne']; linarith
      linarith
    gcongr
  calc _ ≤ A * (ξ * N) + A * (ξ * N) + N * A * (r * p * (α + 1 / M) + Fintype.card Fˣ * p + r^2 * (p^2 + (1 + r) / M)) := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2 hA0) ?_) q3
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left q1 hA0
    _ = _ := by ring
end core
end KG

namespace KG
open Finset Classical
section loc
variable {F U S : Type} [Field F] [Fintype F] [Fintype U] [Fintype S]
/-- pairs (nonzero change of the first label, new second label) seen after one move -/
noncomputable def Vis (Mv : S → S → Prop) (f : S → F × U) (x : S) : Finset (Fˣ × U) :=
  univ.filter fun q => ∃ y, Mv x y ∧ (f y).1 = (f x).1 + q.1 ∧ (f y).2 = q.2

lemma mem_Vis {Mv : S → S → Prop} {f : S → F × U} {x : S} {q : Fˣ × U} :
    q ∈ Vis Mv f x ↔ ∃ y, Mv x y ∧ (f y).1 = (f x).1 + q.1 ∧ (f y).2 = q.2 := by simp [Vis]
variable [AddCommGroup U]
def bn (q : ℝ) : Bool → ℝ := fun b => if b then q else 1 - q
lemma isP_bn {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsP (bn q) :=
  ⟨fun b => by cases b <;> simp [bn] <;> linarith, by simp [bn]⟩

/-- the availability of a change `(δ,t)` once labels are scaled and shifted -/
def Avl (Mv : S → S → Prop) (f : S → F × U) (θ : Fˣ) (g : F → U) (x : S) (q : Fˣ × U) : Prop :=
  ∃ y, Mv x y ∧ θ * (f y).1 = θ * (f x).1 + q.1 ∧ (f y).2 + g (θ * (f y).1) = (f x).2 + g (θ * (f x).1) + q.2

lemma avg_shift (q0 q1 : F) (h : q0 ≠ q1) (c : U) (φ : U → ℝ) :
    Ex (unif (F → U)) (fun g => φ (c + g q0 - g q1)) = (∑ u, φ u) / Fintype.card U := by
  -- resample the value at `q1`
  have e : Ex (unif (F → U)) (fun g => φ (c + g q0 - g q1)) =
      Ex (pw fun _ : F => unif U) (fun g => φ (c + g q0 - g q1)) := by
    unfold Ex pw unif; refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_const, card_univ, Fintype.card_fun]; push_cast; rw [inv_pow]
  have h2 : ∀ u : U, Ex (unif (F → U)) (fun g => φ (c + g q0 - g q1)) =
      Ex (unif (F → U)) (fun g => φ (c + g q0 - g q1 - u)) := by
    intro u; rw [Ex_unif, Ex_unif]; congr 1
    refine Fintype.sum_equiv (Equiv.subRight (Pi.single q1 u : F → U)) _ _ fun g => ?_
    simp [h]; congr 1; abel
  have h3 : (Fintype.card U : ℝ) * Ex (unif (F → U)) (fun g => φ (c + g q0 - g q1)) = ∑ u, φ u := by
    calc _ = ∑ u : U, Ex (unif (F → U)) (fun g => φ (c + g q0 - g q1 - u)) := by
          rw [← Finset.sum_congr rfl fun u _ => h2 u]; simp
      _ = Ex (unif (F → U)) (fun g => ∑ u, φ (c + g q0 - g q1 - u)) := (Ex_sum _ _).symm
      _ = Ex (unif (F → U)) (fun g => ∑ u, φ u) := by
          congr 1; funext g; exact (Equiv.subLeft (c + g q0 - g q1)).sum_comp φ
      _ = _ := Ex_const isP_unif _
  rw [← h3]; field_simp

lemma avl_prob (Mv : S → S → Prop) (f : S → F × U) (x : S) (q : Fˣ × U) :
    Ex (unif Fˣ) (fun θ => Ex (unif (F → U)) fun g => ind (Avl Mv f θ g x q)) =
      ((Vis Mv f x).card : ℝ) / (Fintype.card Fˣ * Fintype.card U) := by
  obtain ⟨δ, t⟩ := q
  have h1 : ∀ (θ : Fˣ) (g : F → U), Avl Mv f θ g x (δ, t) ↔
      (θ⁻¹ * δ, ((f x).2 + t) + g (θ * (f x).1) - g (θ * (f x).1 + δ)) ∈ Vis Mv f x := by
    intro θ g; simp only [Avl, Vis, mem_filter, mem_univ, true_and]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    have a : (θ:F) * (f y).1 = θ * (f x).1 + δ ↔ (f y).1 = (f x).1 + ((θ⁻¹ * δ : Fˣ) : F) := by
      push_cast
      constructor
      · intro h; have := congrArg (fun z => ((θ⁻¹ : Fˣ):F) * z) h; simpa [mul_add] using this
      · intro h; rw [h, mul_add]; simp
    rw [← a]
    refine and_congr_right fun h => ?_
    rw [h, eq_sub_iff_add_eq]; constructor <;> intro h' <;> rw [h'] <;> abel
  simp only [h1]
  have h2 : ∀ θ : Fˣ, Ex (unif (F → U)) (fun g => ind ((θ⁻¹ * δ, ((f x).2 + t) + g (θ * (f x).1) - g (θ * (f x).1 + δ)) ∈ Vis Mv f x)) =
      (∑ u, ind ((θ⁻¹ * δ, u) ∈ Vis Mv f x)) / Fintype.card U := fun θ =>
    avg_shift _ _ (by simp) _ (fun u => ind ((θ⁻¹ * δ, u) ∈ Vis Mv f x))
  simp only [h2]
  rw [Ex_unif, ← Finset.sum_div, div_div, mul_comm (Fintype.card U : ℝ)]
  congr 1
  have h3 : ∑ θ : Fˣ, ∑ u, ind ((θ⁻¹ * δ, u) ∈ Vis Mv f x) = ∑ θ : Fˣ, ∑ u, ind ((θ, u) ∈ Vis Mv f x) :=
    Fintype.sum_equiv ((Equiv.inv Fˣ).trans (Equiv.mulRight δ)) _ _ fun θ => rfl
  rw [h3, ← Fintype.sum_prod_type' (f := fun θ u => ind ((θ, u) ∈ Vis Mv f x)), sum_ind]; simp

/-- randomised local labels, with a table of permitted changes and a disjoint table of excluded ones -/
lemma local_step (Mv : S → S → Prop) (G : S → Prop) {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsP μ)
    (f : Ω → S → F × U) {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hτβ : τ ≤ 1 - β)
    (hG : ∀ x, G x → τ * (Fintype.card Fˣ * Fintype.card U) ≤ Ex μ fun ω => ((Vis Mv (f ω) x).card : ℝ)) :
    ∃ (Υ : Type) (_ : Fintype Υ) (υ : Υ → ℝ) (la : Υ → S → F) (lb : Υ → S → U) (Pt Bt : Υ → S → Finset (Fˣ × U)),
      IsP υ ∧ (∀ u x q, q ∈ Pt u x → ∃ y, Mv x y ∧ la u y = la u x + q.1 ∧ lb u y = lb u x + q.2) ∧
      (∀ u x q, q ∈ Pt u x → q ∉ Bt u x) ∧ (∀ x q, Ex υ (fun u => ind (q ∈ Bt u x)) = β) ∧
      (∀ x, G x → Ex υ (fun u => ((Pt u x).card : ℝ)) = τ * (Fintype.card Fˣ * Fintype.card U)) := by
  set A : ℝ := Fintype.card Fˣ * Fintype.card U with hA
  have hA0 : 0 < A := by
    have h1 : 0 < Fintype.card Fˣ := Fintype.card_pos
    have h2 : 0 < Fintype.card U := Fintype.card_pos
    rw [hA]; positivity
  set π : S → ℝ := fun x => (Ex μ fun ω => ((Vis Mv (f ω) x).card : ℝ)) / A with hπ
  have hπG : ∀ x, G x → τ ≤ π x := fun x hx => by rw [hπ]; simp only; rw [le_div_iff₀ hA0]; exact hG x hx
  set a : S → ℝ := fun x => if G x then τ / π x else 0 with ha
  have hap : ∀ x, a x * π x = if G x then τ else 0 := by
    intro x; simp only [ha]; split_ifs with h
    · have := hτ.trans_le (hπG x h); field_simp
    · simp
  have ha0 : ∀ x, 0 ≤ a x := fun x => by
    simp only [ha]; split_ifs with h
    · exact div_nonneg hτ.le (hτ.le.trans (hπG x h))
    · exact le_rfl
  have ha1 : ∀ x, a x ≤ 1 := fun x => by
    simp only [ha]; split_ifs with h
    · exact div_le_one_of_le₀ (hπG x h) (hτ.le.trans (hπG x h))
    · exact zero_le_one
  have hap' : ∀ x, 0 ≤ a x * π x ∧ a x * π x ≤ 1 - β := by
    intro x; rw [hap]; split_ifs
    · exact ⟨hτ.le, hτβ⟩
    · exact ⟨le_rfl, by linarith⟩
  set b : S → ℝ := fun x => β / (1 - a x * π x) with hb
  have hb0 : ∀ x, 0 ≤ b x := fun x => div_nonneg hβ.le (by linarith [(hap' x).2])
  have hb1 : ∀ x, b x ≤ 1 := fun x => div_le_one_of_le₀ (by linarith [(hap' x).2]) (by linarith [(hap' x).2])
  let Υ := Ω × Fˣ × (F → U) × (S → Bool × Bool)
  let υ : Υ → ℝ := pr μ (pr (unif Fˣ) (pr (unif (F → U)) (pw fun x => pr (bn (a x)) (bn (b x)))))
  have hc : ∀ x, IsP (pr (bn (a x)) (bn (b x))) := fun x => (isP_bn (ha0 x) (ha1 x)).pr (isP_bn (hb0 x) (hb1 x))
  let Pt : Υ → S → Finset (Fˣ × U) := fun u x => univ.filter fun q => (u.2.2.2 x).1 = true ∧ Avl Mv (f u.1) u.2.1 u.2.2.1 x q
  let Bt : Υ → S → Finset (Fˣ × U) := fun u x => univ.filter fun q => (u.2.2.2 x).2 = true ∧ q ∉ Pt u x
  -- expectation of a function of one coin pair and the availability
  have key : ∀ x q (φ : Bool × Bool → ℝ → ℝ), Ex υ (fun u => φ (u.2.2.2 x) (ind (Avl Mv (f u.1) u.2.1 u.2.2.1 x q))) =
      Ex (pr (bn (a x)) (bn (b x))) (fun c => (φ c 1 - φ c 0) * π x + φ c 0) := by
    intro x q φ
    have e1 : ∀ (c : Bool × Bool) (P : Prop), φ c (ind P) = (φ c 1 - φ c 0) * ind P + φ c 0 := by
      intro c P; by_cases h : P
      · rw [ind_true h]; ring
      · rw [ind_false h]; ring
    simp only [e1]
    refine (Ex_pr (μ := μ) (ν := pr (unif Fˣ) (pr (unif (F → U)) (pw fun x => pr (bn (a x)) (bn (b x))))) _).trans ?_
    simp only [Ex_pr (μ := unif Fˣ), Ex_pr (μ := unif (F → U))]
    have e2 : ∀ (g : Bool × Bool → ℝ), Ex (pw fun x => pr (bn (a x)) (bn (b x))) (fun c => g (c x)) = Ex (pr (bn (a x)) (bn (b x))) g :=
      fun g => Ex_pw_one hc x g
    have e3 : ∀ (P : Prop), Ex (pw fun x => pr (bn (a x)) (bn (b x))) (fun c => (φ (c x) 1 - φ (c x) 0) * ind P + φ (c x) 0) =
        Ex (pr (bn (a x)) (bn (b x))) (fun c => (φ c 1 - φ c 0)) * ind P + Ex (pr (bn (a x)) (bn (b x))) (fun c => φ c 0) := by
      intro P
      rw [e2 (fun c => (φ c 1 - φ c 0) * ind P + φ c 0), Ex_add, Ex_mul_right]
    simp_rw [e3]
    set k1 := Ex (pr (bn (a x)) (bn (b x))) (fun c => (φ c 1 - φ c 0))
    set k2 := Ex (pr (bn (a x)) (bn (b x))) (fun c => φ c 0)
    simp only [Ex_add, Ex_mul_left, Ex_const isP_unif, avl_prob, Ex_const hμ]
    have e4 : Ex μ (fun ω => ((Vis Mv (f ω) x).card : ℝ) / (Fintype.card Fˣ * Fintype.card U)) = π x := by
      simp only [div_eq_mul_inv]; rw [Ex_mul_right]; rfl
    rw [e4, Ex_mul_right]
  refine ⟨Υ, inferInstance, υ, fun u y => u.2.1 * (f u.1 y).1, fun u y => (f u.1 y).2 + u.2.2.1 (u.2.1 * (f u.1 y).1), Pt, Bt,
    hμ.pr (isP_unif.pr (isP_unif.pr (isP_pw hc))), ?_, ?_, ?_, ?_⟩
  · intro u x q hq; exact (mem_filter.1 hq).2.2
  · intro u x q hq hq'; exact (mem_filter.1 hq').2.2 hq
  · intro x q
    have := key x q (fun c y => ind (c.2 = true) * (1 - ind (c.1 = true) * y))
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; funext u
      by_cases h1 : (u.2.2.2 x).2 = true <;> by_cases h2 : (u.2.2.2 x).1 = true <;>
        by_cases h3 : Avl Mv (f u.1) u.2.1 u.2.2.1 x q <;> simp [Bt, Pt, h1, h2, h3, ind]
    · have h4 : 1 - a x * π x ≠ 0 := by linarith [(hap' x).2]
      rw [Ex_pr]; simp only [Ex, Fintype.sum_bool, bn, ind, if_true, Bool.false_eq_true, if_false]
      have h5 : b x * (1 - a x * π x) = β := by simp only [hb]; field_simp
      linear_combination h5
  · intro x hx
    have e : ∀ u : Υ, ((Pt u x).card : ℝ) = ∑ q, ind (q ∈ Pt u x) := fun u => by rw [sum_ind]; simp
    simp only [e]; rw [Ex_sum]
    have : ∀ q, Ex υ (fun u => ind (q ∈ Pt u x)) = τ := by
      intro q
      have := key x q (fun c y => ind (c.1 = true) * y)
      refine Eq.trans ?_ (this.trans ?_)
      · congr 1; funext u; rw [← ind_and]; apply ind_congr; simp [Pt]
      · rw [Ex_pr]; simp only [Ex, Fintype.sum_bool, bn, ind, if_true, Bool.false_eq_true, if_false]
        have h5 := hap x; rw [if_pos hx] at h5
        linear_combination h5
    simp only [this, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod]; push_cast; ring
end loc
end KG

namespace KG
open Finset Classical

/-- there are random labels in `F × U` whose expected number of visible pairs is at least `e` -/
def Lab {S : Type} [Fintype S] (Mv : S → S → Prop) (G : S → Prop) (F U : Type) [Field F] [Fintype F] [Fintype U] (e : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (f : Ω → S → F × U), IsP μ ∧
    ∀ x, G x → e ≤ Ex μ fun ω => ((Vis Mv (f ω) x).card : ℝ)

section lab
variable {F U U' S S' : Type} [Field F] [Fintype F] [Fintype U] [Fintype U'] [Fintype S] [Fintype S']
lemma Lab.congr {Mv : S → S → Prop} {G : S → Prop} {e : ℝ} (h : Lab Mv G F U e) (hc : Fintype.card U = Fintype.card U') :
    Lab Mv G F U' e := by
  obtain ⟨Ω, _, μ, f, hμ, hf⟩ := h
  let g : U ≃ U' := Fintype.equivOfCardEq hc
  refine ⟨Ω, inferInstance, μ, fun ω x => ((f ω x).1, g (f ω x).2), hμ, fun x hx => (hf x hx).trans (Ex_mono hμ fun ω => ?_)⟩
  have : (Vis Mv (f ω) x).map ((Equiv.refl Fˣ).prodCongr g).toEmbedding ⊆ Vis Mv (fun x => ((f ω x).1, g (f ω x).2)) x := by
    intro q hq; obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
    obtain ⟨y, h1, h2, h3⟩ := mem_Vis.1 hq'
    exact mem_Vis.2 ⟨y, h1, h2, by simp [h3]⟩
  have := card_le_card this; rw [card_map] at this; exact_mod_cast this
lemma Lab.pull {Mv : S → S → Prop} {G : S → Prop} {e : ℝ} (h : Lab Mv G F U e) {Mv' : S' → S' → Prop} {G' : S' → Prop}
    (g : S' → S) (hG : ∀ x, G' x → G (g x)) (hm : ∀ x y, G' x → Mv (g x) y → ∃ y', Mv' x y' ∧ g y' = y) : Lab Mv' G' F U e := by
  obtain ⟨Ω, _, μ, f, hμ, hf⟩ := h
  refine ⟨Ω, inferInstance, μ, fun ω x => f ω (g x), hμ, fun x hx => (hf _ (hG x hx)).trans (Ex_mono hμ fun ω => ?_)⟩
  have : Vis Mv (f ω) (g x) ⊆ Vis Mv' (fun x => f ω (g x)) x := by
    intro q hq
    obtain ⟨y, h1, h2, h3⟩ := mem_Vis.1 hq
    obtain ⟨y', h4, rfl⟩ := hm x y hx h1
    exact mem_Vis.2 ⟨y', h4, h2, h3⟩
  exact_mod_cast card_le_card this
end lab

/-- one factor moves -/
def MvP {I S : Type} [DecidableEq I] (Mv : S → S → Prop) (w w' : I → S) : Prop := ∃ i y, Mv (w i) y ∧ w' = Function.update w i y

section pos
variable {F L K V U : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [AddCommGroup U] [Fintype U]
variable (j : K →ₗ[F] L) (ζ : L)
noncomputable def pt (ν : K × V) (a : F) (t : U) : St K V U :=
  ((a • ν.1, Pi.single ν.1 t), Pi.single ν.1 (algebraMap F L a • ν.2, (algebraMap F L a * j ν.1 + algebraMap F L (a^2) * ζ) • ν.2))
noncomputable def posn (a : K × V → F) (t : K × V → U) : St K V U := ∑ ν, pt j ζ ν (a ν) (t ν)

lemma pt_step (b : Act F K V U) (a : F) (t : U) :
    pt j ζ (aB L b.1 b.2.1) (a + b.1.2) (t + b.2.2) = sh j ζ b (pt j ζ (aB L b.1 b.2.1) a t) := by
  obtain ⟨⟨i, δ⟩, x, u⟩ := b
  have hd : algebraMap F L (δ:F) * algebraMap F L ((δ⁻¹ : Fˣ) : F) = 1 := by rw [← map_mul]; simp
  have hsq : (a + (δ:F))^2 = a^2 + (δ:F)^2 := by
    haveI := Fact.mk Nat.prime_two; exact add_pow_char (R := F) (p := 2) a δ
  unfold pt sh aB Az lam
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [add_smul]
  · simp [Pi.single_add]
  · simp only [← Pi.single_add]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, map_add, smul_smul, add_mul, hd]; rw [add_smul, one_smul]
    · simp only [Prod.snd_add, smul_smul, ← add_smul, hsq, map_add, map_pow]
      rw [show (j i + (δ:F) • ζ : L) = 1 * j i + algebraMap F L δ * ζ from by rw [one_mul, Algebra.smul_def], ← hd]
      ring_nf
      have e2 : algebraMap F L (δ:F)^2 * algebraMap F L ((δ⁻¹ : Fˣ) : F) = algebraMap F L δ := by rw [pow_two, mul_assoc, hd, mul_one]
      congr 1; linear_combination ζ * e2

lemma sh_add (b : Act F K V U) (X Y : St K V U) : sh j ζ b (X + Y) = sh j ζ b X + Y := by
  unfold sh; refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [add_right_comm]

lemma posn_step (b : Act F K V U) (a a' : K × V → F) (t t' : K × V → U) (h : ∀ ν, ν ≠ aB L b.1 b.2.1 → a' ν = a ν ∧ t' ν = t ν)
    (h1 : a' (aB L b.1 b.2.1) = a (aB L b.1 b.2.1) + b.1.2) (h2 : t' (aB L b.1 b.2.1) = t (aB L b.1 b.2.1) + b.2.2) :
    posn j ζ a' t' = sh j ζ b (posn j ζ a t) := by
  unfold posn
  rw [← Finset.add_sum_erase _ _ (mem_univ (aB L b.1 b.2.1)), ← Finset.add_sum_erase _ (fun ν => pt j ζ ν (a ν) (t ν)) (mem_univ (aB L b.1 b.2.1)),
    sh_add, h1, h2, pt_step]
  congr 1
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [(h ν (ne_of_mem_erase hν)).1, (h ν (ne_of_mem_erase hν)).2]

lemma aB_bij : Function.Bijective (fun b : Act F K V U => (aB L b.1 b.2.1, ((b.1.2, b.2.2) : Fˣ × U))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨i, δ⟩, x, u⟩ ⟨⟨i', δ'⟩, x', u'⟩ h
    simp only [aB, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, rfl, rfl⟩ := h
    have := congrArg (fun z => algebraMap F L (δ:F) • z) h1
    simp only [smul_smul, ← map_mul] at this
    simpa using this
  · simp only [Fintype.card_prod]; ring
lemma sum_aB (φ : K × V → Fˣ × U → ℝ) : ∑ b : Act F K V U, φ (aB L b.1 b.2.1) (b.1.2, b.2.2) = ∑ ν, ∑ q, φ ν q := by
  rw [← Fintype.sum_prod_type']
  exact (aB_bij (F := F) (L := L) (K := K) (V := V) (U := U)).sum_comp fun p => φ p.1 p.2
end pos

section vis
variable {F L K V U Υ S : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [AddCommGroup V] [Module L V] [Fintype F] [Fintype K] [Fintype V] [CharP F 2] [AddCommGroup U] [Fintype U] [Fintype Υ] [Fintype S]
variable (j : K →ₗ[F] L) (ζ : L)

lemma Psi_mem {d0 : K × V × U} {W0 W : Finset V} (hd : d0.2.1 ∈ W) (hW : W0 ⊆ W) {s1 s2 : ℕ} {tb : K × V → Υ → Finset (Fˣ × U)}
    {ω : Base (Pt K V) (K × V) Υ} {o1 : Fin (s1 * N1 K V) → E1 K V} {o2 : Fin (s2 * N2 K V U) → Pt2 K V U}
    (Y : St K V U) : (Psi j ζ d0 W0 W s1 s2 tb ω o1 o2 Y).2.1 ∈ W :=
  Phi_mem j ζ hd hW (fun u e h => (Mt_spec _ _ _ o1 u e h).1) (fun u e h => (Mt_spec _ _ _ o2 u e h).1) Y

/-- the new label -/
noncomputable def newL (d0 : K × V × U) (W0 W : Finset V) (hd : d0.2.1 ∈ W) (hW : W0 ⊆ W) (s1 s2 : ℕ)
    (la : Υ → S → F) (lb : Υ → S → U) (Bt : Υ → S → Finset (Fˣ × U)) (ω : Base (Pt K V) (K × V) Υ)
    (o1 : Fin (s1 * N1 K V) → E1 K V) (o2 : Fin (s2 * N2 K V U) → Pt2 K V U) (X0 : St K V U) (w : K × V → S) :
    F × {c : K × V × U // c.2.1 ∈ W} :=
  (∑ ν, la (ω.2.2 ν) (w ν), ⟨Psi j ζ d0 W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2
    (X0 + posn j ζ (fun ν => la (ω.2.2 ν) (w ν)) (fun ν => lb (ω.2.2 ν) (w ν))), Psi_mem j ζ hd hW _⟩)

lemma vis_ge {d0 : K × V × U} {W0 W : Finset V} (hd : d0.2.1 ∈ W) (hW : W0 ⊆ W) {s1 s2 : ℕ}
    {la : Υ → S → F} {lb : Υ → S → U} {Pt' Bt : Υ → S → Finset (Fˣ × U)} {Mv : S → S → Prop}
    (hP : ∀ u x q, q ∈ Pt' u x → ∃ y, Mv x y ∧ la u y = la u x + q.1 ∧ lb u y = lb u x + q.2)
    (ω : Base (Pt K V) (K × V) Υ) (o1 : Fin (s1 * N1 K V) → E1 K V) (o2 : Fin (s2 * N2 K V U) → Pt2 K V U) (X0 : St K V U) (w : K × V → S) :
    let X := X0 + posn j ζ (fun ν => la (ω.2.2 ν) (w ν)) (fun ν => lb (ω.2.2 ν) (w ν))
    let P : Finset (Act F K V U) := univ.filter fun b => (b.1.2, b.2.2) ∈ Pt' (ω.2.2 (aB L b.1 b.2.1)) (w (aB L b.1 b.2.1))
    ((P.image fun b => (b.1.2, Psi j ζ d0 W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b X))).card : ℝ) ≤
      ((Vis (MvP Mv) (newL j ζ d0 W0 W hd hW s1 s2 la lb Bt ω o1 o2 X0) w).card : ℝ) +
        ∑ b : Act F K V U, ind (aB L b.1 b.2.1 ∈ QQ (F := F) j ζ s2 o2 (sh j ζ b X)) := by
  intro X P
  rw [sum_ind]
  have hs : (P.image fun b => (b.1.2, Psi j ζ d0 W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b X))) ⊆
      ((Vis (MvP Mv) (newL j ζ d0 W0 W hd hW s1 s2 la lb Bt ω o1 o2 X0) w).image fun q => (q.1, (q.2 : K × V × U))) ∪
      ((univ.filter fun b : Act F K V U => aB L b.1 b.2.1 ∈ QQ (F := F) j ζ s2 o2 (sh j ζ b X)).image
        fun b => (b.1.2, Psi j ζ d0 W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b X))) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    by_cases hQ : aB L b.1 b.2.1 ∈ QQ (F := F) j ζ s2 o2 (sh j ζ b X)
    · exact mem_union_right _ (mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, hQ⟩, rfl⟩)
    refine mem_union_left _ ?_
    obtain ⟨y, h1, h2, h3⟩ := hP _ _ _ (mem_filter.1 hb).2
    set ν0 := aB L b.1 b.2.1 with hν
    set w' := Function.update w ν0 y with hw'
    have hX : X0 + posn j ζ (fun ν => la (ω.2.2 ν) (w' ν)) (fun ν => lb (ω.2.2 ν) (w' ν)) = sh j ζ b X := by
      rw [posn_step j ζ b (fun ν => la (ω.2.2 ν) (w ν)) _ (fun ν => lb (ω.2.2 ν) (w ν)) _ ?_ ?_ ?_, add_comm X0, ← sh_add, add_comm]
      · intro ν hne; rw [← hν] at hne; constructor <;> simp only [hw', Function.update_of_ne hne]
      · simp only [← hν, hw', Function.update_self]; exact h2
      · simp only [← hν, hw', Function.update_self]; exact h3
    have hc' : Psi j ζ d0 W0 W s1 s2 (fun ν u => Bt u (w' ν)) ω o1 o2 (sh j ζ b X) =
        Psi j ζ d0 W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b X) := by
      apply Psi_congr
      intro ν hν'
      have : ν ≠ ν0 := fun h => hQ (h ▸ hν')
      simp only [hw', Function.update_of_ne this]
    refine mem_image.2 ⟨(b.1.2, (newL j ζ d0 W0 W hd hW s1 s2 la lb Bt ω o1 o2 X0 w').2), mem_Vis.2 ⟨w', ⟨ν0, y, h1, hw'⟩, ?_, rfl⟩, ?_⟩
    · simp only [newL]
      rw [← Finset.add_sum_erase _ _ (mem_univ ν0), ← Finset.add_sum_erase _ (fun ν => la (ω.2.2 ν) (w ν)) (mem_univ ν0)]
      have : ∑ ν ∈ univ.erase ν0, la (ω.2.2 ν) (w' ν) = ∑ ν ∈ univ.erase ν0, la (ω.2.2 ν) (w ν) :=
        Finset.sum_congr rfl fun ν hne => by simp only [hw', Function.update_of_ne (ne_of_mem_erase hne)]
      rw [this]; simp only [hw', Function.update_self]; rw [h2]; ring
    · simp only [newL]; rw [hX, hc']
  have := (card_le_card hs).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  exact_mod_cast this

lemma exc_sum {s2 : ℕ} (o2 : Fin (s2 * N2 K V U) → Pt2 K V U) (c : St K V U) :
    ∑ X0 : St K V U, ∑ b : Act F K V U, ind (aB L b.1 b.2.1 ∈ QQ (F := F) j ζ s2 o2 (sh j ζ b (X0 + c))) =
      Fintype.card Fˣ * Fintype.card U * ∑ Y, ((QQ (F := F) j ζ s2 o2 Y).card : ℝ) := by
  rw [Finset.sum_comm]
  have : ∀ b : Act F K V U, ∑ X0 : St K V U, ind (aB L b.1 b.2.1 ∈ QQ (F := F) j ζ s2 o2 (sh j ζ b (X0 + c))) =
      ∑ Y, ind (aB L b.1 b.2.1 ∈ QQ (F := F) j ζ s2 o2 Y) := fun b =>
    (((sh_bij (j := j) (ζ := ζ) b).comp (Equiv.addRight c).bijective).sum_comp fun Y => ind (aB L b.1 b.2.1 ∈ QQ (F := F) j ζ s2 o2 Y))
  simp only [this]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [sum_aB (F := F) (L := L) (K := K) (V := V) (U := U) fun ν _ => ind (ν ∈ QQ (F := F) j ζ s2 o2 Y)]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, ← Finset.mul_sum]
  rw [sum_ind]; simp
end vis
end KG

namespace KG
open Finset Classical

lemma Ex_third {P Blk Υ : Type} [Fintype P] [DecidableEq P] [Fintype Blk] [DecidableEq Blk] [Fintype Υ] {p α : ℝ} {wt : Blk → Υ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (hw : ∀ i, IsP (wt i)) (i : Blk) (g : Υ → ℝ) :
    Ex (μb (P := P) p α wt) (fun ω => g (ω.2.2 i)) = Ex (wt i) g := by
  unfold μb
  rw [Ex_pr]; simp only [Ex_pr]
  rw [Ex_const (isP_pw fun _ => isP_bern hp0 hp1), Ex_const (isP_pw fun _ => isP_bern ha0 ha1)]
  exact Ex_pw_one hw i g

section geo
variable {F L K : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
  [Fintype F] [Fintype K] [CharP F 2] {j : K →ₗ[F] L} {ζ : L}

set_option maxHeartbeats 1000000 in
lemma block_geo (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ) {p β ρ α ξ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hρ0 : 0 < ρ) (hα : α = 1 - ρ) (hα0 : 0 < α) (hbal : α = (Fintype.card K - 1) * ρ * p * β) (hξ : 0 < ξ) :
    ∃ (M0 : ℕ) (C1 : ℝ), 0 ≤ C1 ∧ ∀ (V : Type) [AddCommGroup V] [Module L V] [Fintype V],
      M0 ≤ Fintype.card V → 1 ≤ ρ * Fintype.card V → ∃ W : Finset V, W.Nonempty ∧ (W.card : ℝ) ≤ ρ * Fintype.card V ∧
      ∀ (U S : Type) [AddCommGroup U] [Fintype U] [Fintype S] (Mv : S → S → Prop) (G : S → Prop) (τ : ℝ), 0 < τ → τ ≤ 1 - β →
        Lab Mv G F U (τ * (Fintype.card Fˣ * Fintype.card U)) →
        Lab (MvP (I := K × V) Mv) (fun w => ∀ ν, G (w ν)) F {c : K × V × U // c.2.1 ∈ W}
          (τ * (Fintype.card K * Fintype.card V) * (Fintype.card Fˣ * Fintype.card U) -
            (Fintype.card K * Fintype.card V) * (Fintype.card Fˣ * Fintype.card U) * (2 * ξ +
            (Fintype.card (Dir F K) * p * (α + 1 / Fintype.card V) + Fintype.card Fˣ * p +
              Fintype.card (Dir F K)^2 * (p^2 + (1 + Fintype.card (Dir F K)) / Fintype.card V))) -
            (Fintype.card Fˣ * Fintype.card U) * C1) := by
  obtain ⟨M0, s1, s2, C1, hC1, H⟩ := core_all hj hz hp0 hp1 hβ0 hβ1 hρ0 hα hα0 hbal hξ
  refine ⟨M0, C1, hC1, ?_⟩
  intro V _ _ _ hM hM1
  obtain ⟨W0, W, hW, hWn, hW1, -, H⟩ := H V hM hM1
  refine ⟨W, hWn, hW1, ?_⟩
  intro U S _ _ _ Mv G τ hτ hτβ hL
  obtain ⟨Ω, _, μ, f, hμ, hf⟩ := hL
  obtain ⟨Υ, _, υ, la, lb, Pt', Bt, hυ, hP1, hP2, hB, hP3⟩ := local_step Mv G hμ f hτ hβ0 hτβ hf
  obtain ⟨v0, hv0⟩ := hWn
  have hd : ((0, v0, 0) : K × V × U).2.1 ∈ W := hv0
  have hα1 : α ≤ 1 := by linarith
  have hμb : IsP (μb (P := Pt K V) (Blk := K × V) p α fun _ => υ) := isP_μb hp0.le hp1.le hα0.le hα1 fun _ => hυ
  letI i1 : Fintype (Base (Pt K V) (K × V) Υ) := inferInstance
  letI i2 : Fintype (Fin (s1 * N1 K V) → E1 K V) := inferInstance
  letI i3 : Fintype (Fin (s2 * N2 K V U) → Pt2 K V U) := inferInstance
  letI i4 : Fintype (St K V U) := inferInstance
  refine ⟨Base (Pt K V) (K × V) Υ × (Fin (s1 * N1 K V) → E1 K V) × (Fin (s2 * N2 K V U) → Pt2 K V U) × St K V U, @instFintypeProd _ _ i1 (@instFintypeProd _ _ i2 (@instFintypeProd _ _ i3 i4)),
    pr (μb p α fun _ => υ) (pr (unif _) (pr (unif _) (unif _))),
    fun o => newL j ζ (0, v0, 0) W0 W hd hW s1 s2 la lb Bt o.1 o.2.1 o.2.2.1 o.2.2.2,
    hμb.pr (isP_unif.pr (isP_unif.pr isP_unif)), ?_⟩
  intro w hw
  obtain ⟨hQ, hC⟩ := H U Υ (0, v0, 0) (fun _ => υ) (fun _ => hυ) (fun ν u => Bt u (w ν)) (fun ν q => hB (w ν) q)
  set P : Base (Pt K V) (K × V) Υ → Finset (Act F K V U) := fun ω =>
    univ.filter fun b => (b.1.2, b.2.2) ∈ Pt' (ω.2.2 (aB L b.1 b.2.1)) (w (aB L b.1 b.2.1)) with hPd
  have hC := hC P (fun ω b hb => hP2 _ _ _ (mem_filter.1 hb).2)
  set D : Base (Pt K V) (K × V) Υ → (Fin (s1 * N1 K V) → E1 K V) → (Fin (s2 * N2 K V U) → Pt2 K V U) → ℝ := fun ω o1 o2 =>
    ∑ X : St K V U, (((P ω).card : ℝ) - (((P ω).image fun b : Act F K V U => (b.1.2, Psi j ζ (0, v0, 0) W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b X))).card : ℝ)) with hD
  set A : ℝ := Fintype.card Fˣ * Fintype.card U with hA
  set N : ℝ := (Fintype.card (St K V U) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hA0 : 0 ≤ A := by positivity
  have pt1 : ∀ ω o1 o2, ((P ω).card : ℝ) - N⁻¹ * D ω o1 o2 - N⁻¹ * A * ∑ Y, ((QQ (F := F) j ζ s2 o2 Y).card : ℝ) ≤
      Ex (unif (St K V U)) (fun X0 => ((Vis (MvP Mv) (newL j ζ (0, v0, 0) W0 W hd hW s1 s2 la lb Bt ω o1 o2 X0) w).card : ℝ)) := by
    intro ω o1 o2
    set c : St K V U := posn j ζ (fun ν => la (ω.2.2 ν) (w ν)) (fun ν => lb (ω.2.2 ν) (w ν)) with hc
    have h1 := Finset.sum_le_sum fun X0 (_ : X0 ∈ (univ : Finset (St K V U))) => vis_ge j ζ hd hW (s1 := s1) (s2 := s2) (Bt := Bt) hP1 ω o1 o2 X0 w
    simp only [← hc] at h1
    rw [Finset.sum_add_distrib, exc_sum (F := F) j ζ o2 c] at h1
    have h2 := Equiv.sum_comp (Equiv.addRight c) fun X : St K V U =>
      (((P ω).image fun b : Act F K V U => (b.1.2, Psi j ζ (0, v0, 0) W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b X))).card : ℝ)
    simp only [Equiv.coe_addRight] at h2
    have h3 : D ω o1 o2 = N * (P ω).card - ∑ X : St K V U,
        (((P ω).image fun b : Act F K V U => (b.1.2, Psi j ζ (0, v0, 0) W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b X))).card : ℝ) := by
      simp only [hD]; rw [Finset.sum_sub_distrib]; simp [hN]
    rw [Ex_unif, le_div_iff₀ hN0, h3, ← h2]
    have h4 := h1
    calc _ = ∑ X0 : St K V U, (((P ω).image fun b : Act F K V U => (b.1.2, Psi j ζ (0, v0, 0) W0 W s1 s2 (fun ν u => Bt u (w ν)) ω o1 o2 (sh j ζ b (X0 + c)))).card : ℝ)
          - A * ∑ Y, ((QQ (F := F) j ζ s2 o2 Y).card : ℝ) := by field_simp; ring
      _ ≤ _ := by rw [sub_le_iff_le_add]; exact h4
  rw [Ex_pr]; simp only [Ex_pr (μ := unif (Fin (s1 * N1 K V) → E1 K V)), Ex_pr (μ := unif (Fin (s2 * N2 K V U) → Pt2 K V U))]
  refine le_trans ?_ (Ex_mono hμb fun ω => Ex_mono isP_unif fun o1 => Ex_mono isP_unif fun o2 => pt1 ω o1 o2)
  simp only [Ex_sub, Ex_mul_left, Ex_const isP_unif, Ex_const hμb]
  have hPE : Ex (μb (P := Pt K V) p α fun _ => υ) (fun ω => ((P ω).card : ℝ)) = τ * (Fintype.card K * Fintype.card V) * A := by
    have : ∀ ω, ((P ω).card : ℝ) = ∑ ν, ((Pt' (ω.2.2 ν) (w ν)).card : ℝ) := by
      intro ω
      have h := sum_aB (F := F) (L := L) (K := K) (V := V) (U := U) fun ν q => ind (q ∈ Pt' (ω.2.2 ν) (w ν))
      simp only [sum_ind] at h
      simpa [hPd] using h
    simp only [this]; rw [Ex_sum]
    have h2 : ∀ ν, Ex (μb (P := Pt K V) p α fun _ => υ) (fun ω => ((Pt' (ω.2.2 ν) (w ν)).card : ℝ)) = τ * A := fun ν => by
      rw [Ex_third hp0.le hp1.le hα0.le hα1 (fun _ => hυ) ν fun u => ((Pt' u (w ν)).card : ℝ)]; exact hP3 _ (hw ν)
    simp only [h2, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod]; push_cast; ring
  rw [hPE]
  have hQE : Ex (unif (Fin (s2 * N2 K V U) → Pt2 K V U)) (fun o2 => ∑ Y, ((QQ (F := F) j ζ s2 o2 Y).card : ℝ)) ≤ N * C1 := by
    rw [Ex_sum]; refine (Finset.sum_le_sum fun Y _ => hQ Y).trans (le_of_eq ?_); simp [hN]
  have hAc : (Fintype.card (Act F K V U) : ℝ) = (Fintype.card K * Fintype.card V) * A := by
    simp only [Fintype.card_prod, hA]; push_cast; ring
  rw [hAc] at hC
  refine sub_le_sub (sub_le_sub le_rfl ?_) ?_
  · rw [inv_mul_le_iff₀ hN0]; refine hC.trans (le_of_eq ?_); ring
  · calc _ ≤ N⁻¹ * A * (N * C1) := mul_le_mul_of_nonneg_left hQE (by positivity)
      _ = _ := by field_simp
end geo

lemma card_lab {K V U : Type} [Fintype K] [Fintype V] [Fintype U] (W : Finset V) :
    Fintype.card {c : K × V × U // c.2.1 ∈ W} = Fintype.card K * W.card * Fintype.card U := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun c : K × V × U => c.2.1 ∈ W) = (univ : Finset K) ×ˢ (W ×ˢ (univ : Finset U)) := by ext; simp
  rw [this, card_product, card_product]; simp [mul_assoc]

lemma exists_geo (F : Type) [Field F] [Fintype F] [CharP F 2] (l : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Fintype L) (j : (Fin l → F) →ₗ[F] L) (ζ : L), Function.Injective j ∧ ∀ i, j i ≠ ζ := by
  haveI := Fact.mk Nat.prime_two
  haveI : NeZero (l+1) := ⟨by omega⟩
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  let L := FiniteField.Extension F 2 (l+1)
  have hr : Module.finrank F L = l + 1 := FiniteField.finrank_extension F 2 (l+1)
  let e : L ≃ₗ[F] (Fin (l+1) → F) := LinearEquiv.ofFinrankEq _ _ (by rw [hr]; simp)
  let g : (Fin l → F) →ₗ[F] (Fin (l+1) → F) := LinearMap.pi fun i => if h : (i:ℕ) < l then LinearMap.proj ⟨i, h⟩ else 0
  haveI : Finite L := Module.finite_of_finite F
  refine ⟨L, inferInstance, inferInstance, Fintype.ofFinite _, e.symm.toLinearMap.comp g, e.symm (Pi.single (Fin.last l) 1), ?_, ?_⟩
  · refine e.symm.injective.comp fun x y h => ?_
    funext i
    have := congrFun h (Fin.castSucc i)
    simpa [g] using this
  · intro i h
    have := congrFun (e.symm.injective h) (Fin.last l)
    simp [g] at this

lemma arith {β σ x T r p α C1 M : ℝ} (hβ0 : 0 < β) (hσ0 : 0 < σ) (hx2 : 1 < x) (hT1 : 1 ≤ T)
    (hx3 : 64 * T^2 ≤ x * (σ * β)) (hrm : r = (x + 1) * T) (hp : p = 1 / x^2) (hα : α = β / (x + β)) (hC1 : 0 ≤ C1)
    (hMp : 0 < M) (hβ1 : β < 1) (hm : 8 * (r * p + r^2 * (1 + r) + C1) / (σ * α) ≤ M) :
    2 * (σ * α / 8) + (r * p * (α + 1 / M) + T * p + r^2 * (p^2 + (1 + r) / M)) + C1 / M ≤ σ * α := by
  have hx0 : 0 < x := by linarith
  have hσβ : 0 < σ * β := mul_pos hσ0 hβ0
  have hα0 : 0 < α := by rw [hα]; positivity
  have hσα : 0 < σ * α := by positivity
  have hr0 : 0 < r := by rw [hrm]; positivity
  set Cb : ℝ := r * p + r^2 * (1 + r) + C1 with hCb
  -- the error bound
  have hαl : β / (2 * x) ≤ α := by rw [hα]; apply div_le_div_of_nonneg_left hβ0.le (by positivity); linarith
  have hT2 : T ≤ T^2 := by nlinarith
  have b1 : r * p * α ≤ σ * α / 8 := by
    have : r * p ≤ σ / 8 := by
      rw [hrm, hp, mul_one_div, div_le_iff₀ (by positivity)]
      have a1 : 16 * T ≤ σ * x := by
        have : x * (σ * β) ≤ x * σ := by nlinarith [mul_pos hx0 hσ0]
        nlinarith
      nlinarith [mul_pos hσ0 hx0, mul_le_mul_of_nonneg_right a1 hx0.le]
    nlinarith
  have b2 : T * p ≤ σ * α / 8 := by
    have : T * p ≤ σ * (β / (2 * x)) / 8 := by
      rw [hp, mul_one_div, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 16 * T ≤ x * (σ * β) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hx0.le]
    refine this.trans ?_; gcongr
  have b3 : r^2 * p^2 ≤ σ * α / 8 := by
    have : r^2 * p^2 ≤ σ * (β / (2 * x)) / 8 := by
      have e : r^2 * p^2 = ((x+1)/x)^2 * (T^2 / x^2) := by rw [hrm, hp]; field_simp
      have e2 : ((x+1)/x)^2 ≤ 4 := by
        have : (x+1)/x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith
        have h0 : 0 ≤ (x+1)/x := by positivity
        nlinarith
      rw [e]
      calc _ ≤ 4 * (T^2 / x^2) := by gcongr
        _ ≤ _ := by
          rw [mul_div_assoc', mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hx3 hx0.le]
    refine this.trans ?_; gcongr
  have b4 : Cb / M ≤ σ * α / 8 := by
    have := hm
    rw [div_le_iff₀ hσα] at this; rw [div_le_iff₀ hMp]; linarith
  have b5 : 2 * (σ * α / 8) + (r * p * (α + 1 / M) + T * p + r^2 * (p^2 + (1 + r) / M)) + C1 / M ≤ σ * α := by
    have : 2 * (σ * α / 8) + (r * p * (α + 1 / M) + T * p + r^2 * (p^2 + (1 + r) / M)) + C1 / M =
      2 * (σ * α / 8) + (r * p * α + T * p + r^2 * p^2) + Cb / M := by rw [hCb]; ring
    rw [this]; linarith
  exact b5

set_option maxHeartbeats 1000000 in
lemma step_geo {F L K : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup K] [Module F K]
    [Fintype F] [Fintype K] [CharP F 2] {j : K →ₗ[F] L} {ζ : L} (hj : Function.Injective j) (hz : ∀ i, j i ≠ ζ)
    {β σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hl : 64 * (Fintype.card Fˣ : ℝ)^2 / (σ * β) + 2 < Fintype.card K)
    (hV : ∀ N : ℝ, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module L V) (_ : Fintype V), N < Fintype.card V) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (J' : ℕ), 0 < J' ∧ J' < Fintype.card J ∧
      ∀ (S U : Type) [AddCommGroup U] [Fintype U] [Fintype S] (Mv : S → S → Prop) (G : S → Prop) (τ : ℝ), 0 < τ → τ ≤ 1 - β →
        Lab Mv G F U (τ * (Fintype.card Fˣ * Fintype.card U)) →
        Lab (MvP (I := J) Mv) (fun w => ∀ ν, G (w ν)) F (Fin (J' * Fintype.card U))
          ((τ - σ * (1 - J' / Fintype.card J)) * Fintype.card J * (Fintype.card Fˣ * Fintype.card U)) := by
  set T : ℝ := (Fintype.card Fˣ : ℝ) with hT
  have hT1 : 1 ≤ T := by rw [hT]; exact_mod_cast Fintype.card_pos
  set x : ℝ := (Fintype.card K : ℝ) - 1 with hx
  have hx1 : 64 * T^2 / (σ * β) + 1 < x := by rw [hx]; linarith
  have hσβ : 0 < σ * β := mul_pos hσ0 hβ0
  have hq0 : 0 < 64 * T^2 / (σ * β) := by positivity
  have hx2 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hx3 : 64 * T^2 ≤ x * (σ * β) := by rw [← div_le_iff₀ hσβ]; linarith
  set p : ℝ := 1 / x^2 with hp
  set ρ : ℝ := x / (x + β) with hρ
  set α : ℝ := β / (x + β) with hα
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by positivity)]; nlinarith
  have hρ0 : 0 < ρ := by positivity
  have hα0 : 0 < α := by positivity
  have hαρ : α = 1 - ρ := by rw [hα, hρ]; field_simp; ring
  have hbal : α = (Fintype.card K - 1) * ρ * p * β := by rw [← hx, hα, hρ, hp]; field_simp
  have hσα : 0 < σ * α := by positivity
  obtain ⟨M0, C1, hC1, H⟩ := block_geo hj hz hp0 hp1 hβ0 hβ1 hρ0 hαρ hα0 hbal (ξ := σ * α / 8) (by positivity)
  set r : ℝ := (Fintype.card (Dir F K) : ℝ) with hr
  have hrm : r = (x + 1) * T := by rw [hr, hx, hT]; simp only [Fintype.card_prod]; push_cast; ring
  have hr0 : 0 < r := by rw [hrm]; positivity
  set Cb : ℝ := r * p + r^2 * (1 + r) + C1 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  obtain ⟨V, _, _, _, hn⟩ := hV ((M0:ℝ) + 1 / ρ + 8 * Cb / (σ * α))
  set M : ℝ := (Fintype.card V : ℝ) with hM
  have h1ρ : 0 < 1 / ρ := by positivity
  have h2ρ : 0 ≤ 8 * Cb / (σ * α) := by positivity
  have hM0 : (0:ℝ) ≤ M0 := by positivity
  have hMp : 0 < M := by linarith
  obtain ⟨W, hWn, hW1, H⟩ := H V (by have : (M0:ℝ) ≤ Fintype.card V := by linarith
                                     exact_mod_cast this) (by
      have : 1 / ρ ≤ M := by linarith
      rw [div_le_iff₀ hρ0] at this; linarith)
  have hKp : 0 < Fintype.card K := Fintype.card_pos
  have hKr : (0:ℝ) < Fintype.card K := by exact_mod_cast hKp
  have hWr : (W.card : ℝ) < M := lt_of_le_of_lt hW1 (by have : ρ < 1 := by linarith
                                                        nlinarith)
  refine ⟨K × V, inferInstance, inferInstance, Fintype.card K * W.card, Nat.mul_pos hKp hWn.card_pos, ?_, ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_lt_mul_of_pos_left (by rw [hM] at hWr; exact_mod_cast hWr) hKp
  intro S U _ _ _ Mv G τ h1 h2 hL
  have hh := (H U S Mv G τ h1 h2 hL).congr (U' := Fin (Fintype.card K * W.card * Fintype.card U)) (by rw [card_lab, Fintype.card_fin])
  obtain ⟨Ω, i, μ, f, hμ, hf⟩ := hh
  refine ⟨Ω, i, μ, f, hμ, fun w hw => le_trans ?_ (hf w hw)⟩
  set A : ℝ := T * Fintype.card U with hA
  have hA0 : 0 ≤ A := by positivity
  have hWM : ((Fintype.card K * W.card : ℕ) : ℝ) / Fintype.card (K × V) ≤ ρ := by
    rw [Fintype.card_prod]; push_cast; rw [mul_div_mul_left _ _ hKr.ne', div_le_iff₀ hMp]; exact hW1
  have hKV : (Fintype.card (K × V) : ℝ) = Fintype.card K * M := by rw [Fintype.card_prod]; push_cast; rfl
  have hK1 : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast hKp
  have b5 := arith hβ0 hσ0 hx2 hT1 hx3 hrm hp hα hC1 hMp hβ1 (by rw [← hCb]; linarith)
  have b6 : A * C1 ≤ (Fintype.card K * M) * A * (C1 / M) := by
    have : (Fintype.card K * M) * A * (C1 / M) = Fintype.card K * (A * C1) := by field_simp
    rw [this]; exact le_mul_of_one_le_left (by positivity) hK1
  have b7 : σ * α ≤ σ * (1 - ((Fintype.card K * W.card : ℕ) : ℝ) / Fintype.card (K × V)) := mul_le_mul_of_nonneg_left (by linarith) hσ0.le
  have hKA : 0 ≤ (Fintype.card K * M) * A := by positivity
  have b8 := mul_le_mul_of_nonneg_left (b5.trans b7) hKA
  rw [hKV] at b8 ⊢
  refine le_trans ?_ (sub_le_sub_left b6 _)
  linarith

theorem block_step (F : Type) [Field F] [Fintype F] [CharP F 2] {β σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (J' : ℕ), 0 < J' ∧ J' < Fintype.card J ∧
      ∀ (S U : Type) [AddCommGroup U] [Fintype U] [Fintype S] (Mv : S → S → Prop) (G : S → Prop) (τ : ℝ), 0 < τ → τ ≤ 1 - β →
        Lab Mv G F U (τ * (Fintype.card Fˣ * Fintype.card U)) →
        Lab (MvP (I := J) Mv) (fun w => ∀ ν, G (w ν)) F (Fin (J' * Fintype.card U))
          ((τ - σ * (1 - J' / Fintype.card J)) * Fintype.card J * (Fintype.card Fˣ * Fintype.card U)) := by
  have hQ : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (64 * (Fintype.card Fˣ : ℝ)^2 / (σ * β) + 2) (by exact_mod_cast hQ : (1:ℝ) < Fintype.card F)
  obtain ⟨L, _, _, _, j, ζ, hj, hz⟩ := exists_geo F l
  have hL1 : 1 < Fintype.card L := Fintype.one_lt_card
  refine step_geo hj hz hβ0 hβ1 hσ0 hσ1 (by rw [Fintype.card_fun]; simpa using hl) fun N => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt N (by exact_mod_cast hL1 : (1:ℝ) < Fintype.card L)
  exact ⟨Fin n → L, inferInstance, inferInstance, inferInstance, by rw [Fintype.card_fun]; simpa using hn⟩
end KG

namespace KG
open Finset Classical

lemma ex_hit {S E : Type} [Fintype S] [Fintype E] [Nonempty E] (s : Finset S) (e : S → E) :
    Ex (unif (S → E)) (fun f => ∏ y ∈ s, ind (f y = e y)) = ((Fintype.card E : ℝ)⁻¹)^s.card := by
  have e1 : Ex (unif (S → E)) (fun f => ∏ y ∈ s, ind (f y = e y)) = Ex (pw fun _ : S => unif E) (fun f => ∏ y ∈ s, ind (f y = e y)) := by
    unfold Ex pw unif; refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_const, card_univ, Fintype.card_fun]; push_cast; rw [inv_pow]
  rw [e1, Ex_pw_finset (fun _ => isP_unif) s (fun y v => ind (v = e y))]
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [Ex_unif, Finset.sum_eq_single (e y) (fun z _ hz => ind_false hz) (by simp), ind_true rfl, one_div]

lemma lab0 {F U S : Type} [Field F] [Fintype F] [Fintype U] [Nonempty U] [Fintype S] (Mv : S → S → Prop) (G : S → Prop) (d : ℕ)
    (h : ∀ x, G x → ∃ D : Finset S, D.card = d ∧ ∀ y ∈ D, Mv x y ∧ y ≠ x) (hU : Fintype.card U = d) :
    Lab Mv G F U (d * (1 - 2 / Fintype.card F)) := by
  refine ⟨S → F × U, inferInstance, unif _, fun f => f, isP_unif, fun x hx => ?_⟩
  obtain ⟨D, hD, hD'⟩ := h x hx
  set Q : ℝ := (Fintype.card F : ℝ) with hQ
  have hQ0 : 0 < Q := by rw [hQ]; exact_mod_cast Fintype.card_pos
  have hd0 : (0:ℝ) < d := by rw [← hU]; exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card (F × U) : ℝ) = Q * d := by rw [Fintype.card_prod, hU]; push_cast; rfl
  let ev : (S → F × U) → S → Fˣ × U → Prop := fun f y q => f y = ((f x).1 + q.1, q.2)
  have key : ∀ f : S → F × U, ∑ q : Fˣ × U, (∑ y ∈ D, ind (ev f y q) - ∑ p ∈ D.offDiag, ind (ev f p.1 q) * ind (ev f p.2 q)) ≤
      ((Vis Mv f x).card : ℝ) := by
    intro f
    have : ((Vis Mv f x).card : ℝ) = ∑ q, ind (q ∈ Vis Mv f x) := by rw [sum_ind]; simp
    rw [this]; refine Finset.sum_le_sum fun q _ => ?_
    set A := D.filter fun y => ev f y q with hA
    have h1 : ∑ y ∈ D, ind (ev f y q) = A.card := sum_ind _ _
    have h2 : ∑ p ∈ D.offDiag, ind (ev f p.1 q) * ind (ev f p.2 q) = (A.card : ℝ) * A.card - A.card := by
      simp only [← ind_and]; rw [sum_ind]
      have : D.offDiag.filter (fun p => ev f p.1 q ∧ ev f p.2 q) = A.offDiag := by
        ext p; simp only [mem_filter, mem_offDiag, hA]; tauto
      rw [this, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0]; simp [ind_nonneg]
    · obtain ⟨y, hy⟩ := card_pos.1 h0
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      have : q ∈ Vis Mv f x := mem_Vis.2 ⟨y, (hD' y hy1).1, by rw [show f y = _ from hy2], by rw [show f y = _ from hy2]⟩
      rw [ind_true this]
      have : (1:ℝ) ≤ A.card := by exact_mod_cast h0
      nlinarith [sq_nonneg ((A.card:ℝ) - 1)]
  refine le_trans ?_ (Ex_mono isP_unif key)
  rw [Ex_sum]
  have e1 : ∀ q, ∀ y ∈ D, Ex (unif (S → F × U)) (fun f => ind (ev f y q)) = (Q * d)⁻¹ := by
    intro q y hy
    have hne := (hD' y hy).2
    have : ∀ f : S → F × U, ind (ev f y q) = ∑ z : F × U, ∏ v ∈ ({x, y} : Finset S), ind (f v = if v = x then z else (z.1 + q.1, q.2)) := by
      intro f
      simp only [prod_pair hne.symm, if_true, if_neg hne]
      rw [Finset.sum_eq_single (f x)]
      · rw [ind_true rfl, one_mul]
      · intro z _ hz; rw [ind_false (Ne.symm hz), zero_mul]
      · simp
    simp only [this]; rw [Ex_sum]
    simp only [ex_hit, card_pair hne.symm, sum_const, card_univ, nsmul_eq_mul, hN]
    field_simp
  have e2 : ∀ q, ∀ p ∈ D.offDiag, Ex (unif (S → F × U)) (fun f => ind (ev f p.1 q) * ind (ev f p.2 q)) = ((Q * d)⁻¹)^2 := by
    rintro q ⟨y, y'⟩ hp
    obtain ⟨hy, hy', hyy⟩ := mem_offDiag.1 hp
    have hne := (hD' y hy).2; have hne' := (hD' y' hy').2
    simp only at hyy hne hne' hy hy' ⊢
    have hn1 : x ∉ ({y, y'} : Finset S) := by simp [hne.symm, hne'.symm]
    have : ∀ f : S → F × U, ind (ev f y q) * ind (ev f y' q) =
        ∑ z : F × U, ∏ v ∈ insert x ({y, y'} : Finset S), ind (f v = if v = x then z else (z.1 + q.1, q.2)) := by
      intro f
      simp only [prod_insert hn1, prod_pair hyy, if_true, if_neg hne, if_neg hne']
      rw [Finset.sum_eq_single (f x)]
      · rw [ind_true rfl, one_mul]
      · intro z _ hz; rw [ind_false (Ne.symm hz), zero_mul]
      · simp
    simp only [this]; rw [Ex_sum]
    simp only [ex_hit, card_insert_of_notMem hn1, card_pair hyy, sum_const, card_univ, nsmul_eq_mul, hN]
    have hw : Q * d ≠ 0 := by positivity
    rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  have e3 : ∀ q : Fˣ × U, Ex (unif (S → F × U)) (fun f => ∑ y ∈ D, ind (ev f y q) - ∑ p ∈ D.offDiag, ind (ev f p.1 q) * ind (ev f p.2 q)) =
      d * (Q * d)⁻¹ - ((d:ℝ) * d - d) * ((Q * d)⁻¹)^2 := by
    intro q
    rw [Ex_sub, Ex_sum, Ex_sum, Finset.sum_congr rfl (e1 q), Finset.sum_congr rfl (e2 q)]
    simp only [sum_const, nsmul_eq_mul, offDiag_card, hD]
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  simp only [e3, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, hU]
  have hT : (Fintype.card Fˣ : ℝ) = Q - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos]; simp [hQ]
  push_cast; rw [hT]
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact_mod_cast Fintype.card_pos
  have h5 : (Q - 1) * d * (d * (Q * d)⁻¹ - ((d:ℝ) * d - d) * ((Q * d)⁻¹)^2) - d * (1 - 2 / Q) = (d + (Q - 1)) / Q^2 := by
    field_simp; ring
  have h6 : 0 ≤ (d + (Q - 1)) / Q^2 := div_nonneg (by linarith) (by positivity)
  linarith

/-- the invariant of the iteration -/
def Inv (F : Type) [Field F] [Fintype F] (a σ : ℝ) (P P' : ℕ) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I = P^n ∧
    ∀ (S : Type) [Fintype S] (Mv : S → S → Prop) (G : S → Prop) (d : ℕ), 1 ≤ d →
      (∀ x, G x → ∃ D : Finset S, D.card = d ∧ ∀ y ∈ D, Mv x y ∧ y ≠ x) →
      Lab (MvP (I := I) Mv) (fun w => ∀ i, G (w i)) F (Fin (P'^n * d)) ((a * P^n + σ * Fintype.card Fˣ * P'^n) * d)

lemma inv_zero {F : Type} [Field F] [Fintype F] {a σ : ℝ} {P P' : ℕ} (h : a + σ * Fintype.card Fˣ ≤ 1 - 2 / Fintype.card F) :
    Inv F a σ P P' 0 := by
  refine ⟨Unit, inferInstance, inferInstance, by simp, ?_⟩
  intro S _ Mv G d hd hs
  haveI : Nonempty (Fin (P'^0 * d)) := ⟨⟨0, by rw [pow_zero, one_mul]; exact hd⟩⟩
  have h0 := lab0 (F := F) (U := Fin (P'^0 * d)) Mv G d hs (by simp)
  have h1 := h0.pull (Mv' := MvP (I := Unit) Mv) (G' := fun w => ∀ i, G (w i)) (fun w => w ()) (fun w hw => hw ())
    (fun w y _ hy => ⟨fun _ => y, ⟨(), y, hy, by funext i; simp⟩, rfl⟩)
  obtain ⟨Ω, i, μ, f, hμ, hf⟩ := h1
  refine ⟨Ω, i, μ, f, hμ, fun w hw => le_trans ?_ (hf w hw)⟩
  have : (0:ℝ) ≤ d := by positivity
  simp only [pow_zero, mul_one]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left h this

lemma inv_succ {F : Type} [Field F] [Fintype F] {a σ β : ℝ} {J : Type} [Fintype J] [DecidableEq J] {P' : ℕ} (hP' : 0 < P')
    (ha : 0 < a) (hσ : 0 < σ) (hab : a + σ ≤ 1 - β)
    (H : ∀ (S U : Type) [AddCommGroup U] [Fintype U] [Fintype S] (Mv : S → S → Prop) (G : S → Prop) (τ : ℝ), 0 < τ → τ ≤ 1 - β →
        Lab Mv G F U (τ * (Fintype.card Fˣ * Fintype.card U)) →
        Lab (MvP (I := J) Mv) (fun w => ∀ ν, G (w ν)) F (Fin (P' * Fintype.card U))
          ((τ - σ * (1 - P' / Fintype.card J)) * Fintype.card J * (Fintype.card Fˣ * Fintype.card U)))
    (hJ0 : Fintype.card J ≠ 0)
    {n : ℕ} (hn : ((Fintype.card J : ℝ))^n ≤ Fintype.card Fˣ * P'^n) (hi : Inv F a σ (Fintype.card J) P' n) :
    Inv F a σ (Fintype.card J) P' (n+1) := by
  obtain ⟨I, _, _, hI, hi⟩ := hi
  refine ⟨J × I, inferInstance, inferInstance, by rw [Fintype.card_prod, hI, pow_succ, mul_comm], ?_⟩
  intro S _ Mv G d hd hs
  have h1 := hi S Mv G d hd hs
  set T : ℝ := (Fintype.card Fˣ : ℝ) with hT
  have hT0 : 0 < T := by rw [hT]; exact_mod_cast Fintype.card_pos
  have hs0 : 0 < P'^n * d := Nat.mul_pos (pow_pos hP' n) hd
  haveI : NeZero (P'^n * d) := ⟨hs0.ne'⟩
  have hP'r : (0:ℝ) < P' := by exact_mod_cast hP'
  have hpn : (0:ℝ) < (P':ℝ)^n := pow_pos hP'r n
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hJr : (0:ℝ) < Fintype.card J := by exact_mod_cast Nat.pos_of_ne_zero hJ0
  set τ : ℝ := (a * (Fintype.card J)^n + σ * T * P'^n) / (T * P'^n) with hτ
  have hτ1 : τ * (T * P'^n) = a * (Fintype.card J)^n + σ * T * P'^n := by rw [hτ]; field_simp
  have hτ2 : τ ≤ a + σ := by
    rw [hτ, div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hn ha.le]
  have h2 := H (I → S) (ZMod (P'^n * d)) (MvP Mv) (fun w => ∀ i, G (w i)) τ (by positivity) (hτ2.trans hab) (by
    have h3 := h1.congr (U' := ZMod (P'^n * d)) (by rw [ZMod.card]; simp)
    convert h3 using 1
    rw [ZMod.card]; push_cast; linear_combination (d:ℝ) * hτ1)
  have h3 := (h2.congr (U' := Fin (P'^(n+1) * d)) (by rw [ZMod.card]; simp [pow_succ]; ring)).pull (Mv' := MvP (I := J × I) Mv)
    (G' := fun w => ∀ i, G (w i)) (fun w j i => w (j, i)) (fun w hw j i => hw _) (by
      rintro w y - ⟨j, v, ⟨i, s, hm, rfl⟩, rfl⟩
      refine ⟨Function.update w (j, i) s, ⟨(j, i), s, hm, rfl⟩, ?_⟩
      funext j' i'
      by_cases hj : j' = j
      · subst hj; by_cases hi : i' = i
        · subst hi; simp
        · simp [Function.update_of_ne hi, Function.update_of_ne (show (j', i') ≠ (j', i) from fun h => hi (Prod.ext_iff.1 h).2)]
      · simp [Function.update_of_ne hj, Function.update_of_ne (show (j', i') ≠ (j, i) from fun h => hj (Prod.ext_iff.1 h).1)])
  convert h3 using 1
  rw [ZMod.card, pow_succ, pow_succ]; push_cast
  have h4 : σ * (1 - (P':ℝ) / Fintype.card J) * Fintype.card J = σ * (Fintype.card J - P') := by field_simp
  clear_value τ
  linear_combination (-(Fintype.card J * d : ℝ)) * hτ1 + (T * P'^n * d) * h4
end KG

namespace KG
open Finset Classical

lemma vis_fail {F U S : Type} [Field F] [Fintype F] [Fintype U] [Fintype S] {Mv : S → S → Prop} {R : ℕ}
    (g : F × U ≃ Fin R) (f : S → F × U) (x : S) :
    (∑ r : Fin R, ind (∀ y, Mv x y → g (f y) ≠ r)) + ((Vis Mv f x).card : ℝ) ≤ R := by
  rw [sum_ind]
  let e : Fˣ × U → Fin R := fun q => g ((f x).1 + q.1, q.2)
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have := g.injective h
    simp only [Prod.mk.injEq, add_right_inj] at this
    exact Prod.ext (Units.ext this.1) this.2
  have hd : Disjoint (univ.filter fun r : Fin R => ∀ y, Mv x y → g (f y) ≠ r) ((Vis Mv f x).image e) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr'
    obtain ⟨y, h1, h2, h3⟩ := mem_Vis.1 hq
    exact (mem_filter.1 hr).2 y h1 (congrArg g (Prod.ext h2 h3))
  have := card_le_univ ((univ.filter fun r : Fin R => ∀ y, Mv x y → g (f y) ≠ r) ∪ (Vis Mv f x).image e)
  rw [card_union_of_disjoint hd, card_image_of_injective _ he, Fintype.card_fin] at this
  exact_mod_cast this

theorem colours {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1/4) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), 0 < Fintype.card I ∧
    ∀ d : ℕ, 1 ≤ d → ∃ R : ℕ, 0 < R ∧ (1 - 2 * η) * (Fintype.card I * d) ≤ R ∧
      ∀ (S : Type) [Fintype S] (Mv : S → S → Prop) (G : S → Prop),
        (∀ x, G x → ∃ D : Finset S, D.card = d ∧ ∀ y ∈ D, Mv x y ∧ y ≠ x) →
        ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (f : Ω → (I → S) → Fin R), IsP μ ∧
          ∀ w, (∀ i, G (w i)) → Ex μ (fun ω => Ex (unif (Fin R)) fun r => ind (∀ w', MvP Mv w w' → f ω w' ≠ r)) ≤ 4 * η := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (2 / η + 1) (by norm_num : (1:ℝ) < 2)
  have h2η : 0 < 2 / η := by positivity
  have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq; linarith
  haveI := Fact.mk Nat.prime_two
  let F := GaloisField 2 q
  haveI : Finite F := inferInstance
  letI : Fintype F := Fintype.ofFinite F
  have hQ : (Fintype.card F : ℝ) = 2^q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 q hq0]; push_cast; rfl
  have hT : (Fintype.card Fˣ : ℝ) = 2^q - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, hQ]; simp
  set T : ℝ := (Fintype.card Fˣ : ℝ) with hTd
  have hT2 : 2 / η < T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by rw [hTd]; exact_mod_cast Fintype.card_pos
  have hηT : 2 ≤ η * T := by rw [div_lt_iff₀ h0] at hT2; linarith
  obtain ⟨J, _, _, P', hP0, hP1, H⟩ := block_step F (β := η) (σ := η / T) h0 (by linarith) (by positivity)
    ((div_le_iff₀ hT0).2 (by linarith))
  have hP0r : (0:ℝ) < P' := by exact_mod_cast hP0
  have hP1r : (P':ℝ) < Fintype.card J := by exact_mod_cast hP1
  have hex : ∃ n : ℕ, T * (P':ℝ)^n < (Fintype.card J : ℝ)^n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T ((one_lt_div hP0r).2 hP1r)
    exact ⟨n, by rw [div_pow, lt_div_iff₀ (pow_pos hP0r n)] at hn; exact hn⟩
  have hinv : ∀ k ≤ Nat.find hex, Inv F (1 - 2 * η) (η / T) (Fintype.card J) P' k := by
    intro k
    induction k with
    | zero =>
      intro _; apply inv_zero
      rw [← hTd, div_mul_cancel₀ _ hT0.ne', hQ]
      have : 2 / (2:ℝ)^q ≤ η := by rw [div_le_iff₀ (by positivity)]; rw [hT] at hηT; linarith
      linarith
    | succ k ih =>
      intro hk
      refine inv_succ hP0 (by linarith) (by positivity) ?_ H (by omega) (not_lt.1 (Nat.find_min hex (by omega : k < _))) (ih (by omega))
      have : η / T ≤ η := div_le_self h0.le hT1
      linarith
  obtain ⟨I, _, _, hI, hL⟩ := hinv _ le_rfl
  have hfin := Nat.find_spec hex
  set n := Nat.find hex
  have hIr : (Fintype.card I : ℝ) = (Fintype.card J : ℝ)^n := by rw [hI]; push_cast; rfl
  refine ⟨I, inferInstance, inferInstance, by rw [hI]; exact pow_pos (by omega) n, ?_⟩
  intro d hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  set R : ℕ := Fintype.card F * (P'^n * d) with hR
  have hRr : (R : ℝ) = (T + 1) * ((P':ℝ)^n * d) := by rw [hR]; push_cast; rw [hQ, hT]; ring
  have hpn : (0:ℝ) < (P':ℝ)^n := pow_pos hP0r n
  have hR0 : (0:ℝ) < R := by rw [hRr]; positivity
  have hlow : (1 - 2 * η) * (Fintype.card I * d) ≤ ((1 - 2 * η) * (Fintype.card J : ℝ)^n + η / T * T * (P':ℝ)^n) * d := by
    rw [hIr]; have : 0 ≤ η / T * T * (P':ℝ)^n * d := by positivity
    linarith
  refine ⟨R, by exact_mod_cast hR0, ?_, ?_⟩
  · obtain ⟨Ω, _, μ, f, hμ, hf⟩ := hL (Fin (d+1)) (fun x y => y ≠ x) (fun _ => True) d hd (fun x _ =>
      ⟨univ.erase x, by rw [card_erase_of_mem (mem_univ _)]; simp, fun y hy => ⟨ne_of_mem_erase hy, ne_of_mem_erase hy⟩⟩)
    refine hlow.trans ((hf (fun _ => 0) fun _ => trivial).trans ?_)
    refine (Ex_mono hμ fun ω => (?_ : _ ≤ (R:ℝ))).trans (le_of_eq (Ex_const hμ _))
    have := card_le_univ (Vis (MvP (I := I) fun x y : Fin (d+1) => y ≠ x) (f ω) fun _ => 0)
    rw [Fintype.card_prod, Fintype.card_fin] at this
    have h2 : ((Vis (MvP (I := I) fun x y : Fin (d+1) => y ≠ x) (f ω) fun _ => 0).card : ℝ) ≤ T * ((P':ℝ)^n * d) := by
      rw [hTd]; exact_mod_cast this
    rw [hRr]; have : 0 < (P':ℝ)^n * d := by positivity
    linarith
  intro S _ Mv G hs
  obtain ⟨Ω, _, μ, f, hμ, hf⟩ := hL S Mv G d hd hs
  let g : F × Fin (P'^n * d) ≃ Fin R := Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])
  refine ⟨Ω, inferInstance, μ, fun ω w => g (f ω w), hμ, fun w hw => ?_⟩
  have hb := hlow.trans (hf w hw)
  have pt : ∀ ω, Ex (unif (Fin R)) (fun r => ind (∀ w', MvP Mv w w' → g (f ω w') ≠ r)) ≤ 1 - (R:ℝ)⁻¹ * ((Vis (MvP Mv) (f ω) w).card : ℝ) := by
    intro ω
    have := vis_fail (Mv := MvP Mv) g (f ω) w
    rw [Ex_unif, Fintype.card_fin, div_le_iff₀ hR0]
    have e : (1 - (R:ℝ)⁻¹ * ((Vis (MvP Mv) (f ω) w).card : ℝ)) * R = R - ((Vis (MvP Mv) (f ω) w).card : ℝ) := by field_simp
    rw [e]; linarith
  refine (Ex_mono hμ pt).trans ?_
  rw [Ex_sub, Ex_const hμ, Ex_mul_left]
  have h5 : (R:ℝ) ≤ (1 + η) * (Fintype.card I * d) := by
    rw [hRr, hIr]
    have a1 : T * (P':ℝ)^n ≤ (Fintype.card J : ℝ)^n := hfin.le
    have a2 : (P':ℝ)^n ≤ η * (Fintype.card J : ℝ)^n := by
      have : (P':ℝ)^n ≤ (η * T) * (P':ℝ)^n := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a1 h0.le]
    nlinarith
  have h6 : (1 - 4 * η) * R ≤ Ex μ (fun ω => ((Vis (MvP Mv) (f ω) w).card : ℝ)) := by
    refine le_trans ?_ hb
    have h7 : (0:ℝ) ≤ Fintype.card I * d := by positivity
    calc _ ≤ (1 - 4 * η) * ((1 + η) * (Fintype.card I * d)) := mul_le_mul_of_nonneg_left h5 (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg h0.le h7, mul_nonneg (mul_nonneg h0.le h0.le) h7]
  have : 1 - 4 * η ≤ (R:ℝ)⁻¹ * Ex μ (fun ω => ((Vis (MvP Mv) (f ω) w).card : ℝ)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hR0]; exact h6
  linarith
end KG

namespace KG
open Finset Classical

/-- lower tail for the number of points of `X` receiving a value in a set of probability `q` -/
lemma tail {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (N E : Type) [Fintype N] [DecidableEq N] [Fintype E] (l : E → ℝ) (hl : IsP l) (p : E → Prop)
      (hp : Ex l (fun e => ind (p e)) = q) (X : Finset N),
      Ex (pw fun _ : N => l) (fun κ => ind (((X.filter fun x => p (κ x)).card : ℝ) < a * X.card)) ≤ ρ ^ X.card := by
  -- choose z
  set δ : ℝ := 1 - a / q with hδ
  have hδ0 : 0 < δ := by rw [hδ, sub_pos, div_lt_one hq0]; exact haq
  have hδ1 : δ < 1 := by rw [hδ]; have := div_pos ha0 hq0; linarith
  have haδ : a = (1 - δ) * q := by rw [hδ]; field_simp; ring
  set z : ℝ := 1 - δ / 2 with hz
  have hz0 : 0 < z := by linarith
  have hz1 : z < 1 := by linarith
  set u : ℝ := -(q * (δ/2)) - a * Real.log z with hu
  have hlog : -Real.log z ≤ (δ/2) / z := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hz0)
    rw [Real.log_inv] at this
    have h2 : z⁻¹ - 1 = (δ/2) / z := by
      have : (2:ℝ) - δ ≠ 0 := by linarith
      rw [hz]; field_simp; ring
    linarith
  have hu0 : u < 0 := by
    have h1 : a * (-Real.log z) ≤ a * ((δ/2) / z) := mul_le_mul_of_nonneg_left hlog ha0.le
    have h2 : a * ((δ/2) / z) < q * (δ/2) := by
      rw [mul_div_assoc', div_lt_iff₀ hz0, haδ, hz]
      have : 0 < q * δ * δ := by positivity
      nlinarith
    rw [hu]; linarith
  refine ⟨Real.exp u, Real.exp_pos _, by rw [Real.exp_lt_one_iff]; exact hu0, ?_⟩
  intro N E _ _ _ l hl p hp X
  have hP : IsP (pw fun _ : N => l) := isP_pw fun _ => hl
  have step : ∀ κ : N → E, ind (((X.filter fun x => p (κ x)).card : ℝ) < a * X.card) ≤
      Real.exp (-(a * X.card) * Real.log z) * ∏ x ∈ X, (1 - (δ/2) * ind (p (κ x))) := by
    intro κ
    have e1 : ∏ x ∈ X, (1 - (δ/2) * ind (p (κ x))) = z ^ (X.filter fun x => p (κ x)).card := by
      have : ∀ x ∈ X, (1 - (δ/2) * ind (p (κ x))) = if p (κ x) then z else 1 := by
        intro x _; split_ifs with h
        · rw [ind_true h]; ring
        · rw [ind_false h]; ring
      rw [Finset.prod_congr rfl this, Finset.prod_ite]; simp
    rw [e1]
    have e2 : z ^ (X.filter fun x => p (κ x)).card = Real.exp ((X.filter fun x => p (κ x)).card * Real.log z) := by
      rw [← Real.exp_log hz0, ← Real.exp_nat_mul, Real.log_exp]
    rw [e2, ← Real.exp_add]
    by_cases h : (((X.filter fun x => p (κ x)).card : ℝ) < a * X.card)
    · rw [ind_true h, Real.one_le_exp_iff]
      have := Real.log_neg hz0 hz1
      nlinarith
    · rw [ind_false h]; exact (Real.exp_pos _).le
  refine (Ex_mono hP step).trans ?_
  rw [Ex_mul_left, Ex_pw_finset (fun _ => hl) X (fun _ e => 1 - (δ/2) * ind (p e)), Finset.prod_const, Ex_sub, Ex_const hl, Ex_mul_left, hp]
  have h1 : 1 - δ/2 * q ≤ Real.exp (-(q * (δ/2))) := by
    have := Real.add_one_le_exp (-(q * (δ/2))); linarith
  have h0 : 0 ≤ 1 - δ/2 * q := by nlinarith
  calc _ ≤ Real.exp (-(a * X.card) * Real.log z) * (Real.exp (-(q * (δ/2))))^X.card := by gcongr
    _ = Real.exp u ^ X.card := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hu]; congr 1; ring

/-- `D` is a family of `s`-sets inside `R` meeting the shadow of every `(s+1)`-set in `R` -/
def IsCov {N : Type} [DecidableEq N] (R : Finset N) (s : ℕ) (D : Finset (Finset N)) : Prop :=
  (∀ X ∈ D, X ⊆ R ∧ X.card = s) ∧ ∀ Y ⊆ R, Y.card = s + 1 → ∃ y ∈ Y, Y.erase y ∈ D
/-- covering families of density at most `θ` exist on `n` points -/
def Cov (n s : ℕ) (θ : ℝ) : Prop := ∃ D : Finset (Finset (Fin n)), IsCov univ s D ∧ (D.card : ℝ) ≤ θ * n.choose s

lemma Cov.mono {n s : ℕ} {θ θ' : ℝ} (h : Cov n s θ) (hh : θ ≤ θ') : Cov n s θ' := by
  obtain ⟨D, h1, h2⟩ := h; exact ⟨D, h1, h2.trans (by gcongr)⟩
lemma cov_one (n s : ℕ) : Cov n s 1 := by
  refine ⟨powersetCard s univ, ⟨fun X hX => ⟨subset_univ _, (mem_powersetCard.1 hX).2⟩, fun Y _ hY => ?_⟩, by simp⟩
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < Y.card)
  exact ⟨y, hy, mem_powersetCard.2 ⟨subset_univ _, by rw [card_erase_of_mem hy]; omega⟩⟩
lemma Cov.sub {N : Type} [Fintype N] [DecidableEq N] (R : Finset N) {s : ℕ} {θ : ℝ} (h : Cov R.card s θ) :
    ∃ D : Finset (Finset N), IsCov R s D ∧ (D.card : ℝ) ≤ θ * R.card.choose s := by
  obtain ⟨D, ⟨h1, h2⟩, h3⟩ := h
  let e : Fin R.card ↪ N := (R.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have he : ∀ i, e i ∈ R := fun i => (R.equivFin.symm i).2
  have hs : ∀ x ∈ R, ∃ i, e i = x := fun x hx => ⟨R.equivFin ⟨x, hx⟩, by simp [e]⟩
  refine ⟨D.image (Finset.map e), ⟨?_, ?_⟩, le_trans (by exact_mod_cast card_image_le) h3⟩
  · intro X hX; obtain ⟨X', hX', rfl⟩ := mem_image.1 hX
    refine ⟨fun x hx => ?_, by rw [card_map]; exact (h1 _ hX').2⟩
    obtain ⟨i, _, rfl⟩ := mem_map.1 hx; exact he i
  · intro Y hY hc
    set Y' : Finset (Fin R.card) := univ.filter fun i => e i ∈ Y with hY'
    have hm : Y'.map e = Y := by
      ext x; simp only [mem_map, hY', mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; obtain ⟨i, rfl⟩ := hs x (hY hx); exact ⟨i, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ := h2 Y' (subset_univ _) (by rw [← card_map e, hm, hc])
    refine ⟨e y, by rw [← hm]; exact mem_map_of_mem _ hy, mem_image.2 ⟨_, hd, ?_⟩⟩
    rw [Finset.map_erase, hm]

/-- summing over `s`-sets by their part outside `R` -/
lemma sum_split {N : Type} [Fintype N] [DecidableEq N] (R : Finset N) (s : ℕ) (g : Finset N → ℝ) (h : Finset N → ℝ) :
    ∑ X ∈ powersetCard s univ, g (X \ R) * h (X ∩ R) =
      ∑ A ∈ (univ \ R).powerset.filter (fun A => A.card ≤ s), g A * ∑ Z ∈ powersetCard (s - A.card) R, h Z := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun X _ => (⟨X \ R, X ∩ R⟩ : (_ : Finset N) × Finset N)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    have hc := (mem_powersetCard.1 hX).2
    have := card_sdiff_add_card_inter X R
    simp only [mem_sigma, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨⟨sdiff_subset_sdiff (subset_univ _) le_rfl, by omega⟩, inter_subset_right, by omega⟩
  · rintro ⟨A, Z⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, mem_powersetCard] at hp ⊢
    refine ⟨subset_univ _, ?_⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hp.1.1 (disjoint_of_subset_right hp.2.1 sdiff_disjoint))]; omega
  · intro X _; exact sdiff_union_inter X R
  · rintro ⟨A, Z⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, mem_powersetCard] at hp
    have hA : ∀ x ∈ A, x ∉ R := fun x hx => (mem_sdiff.1 (hp.1.1 hx)).2
    have hZ := hp.2.1
    simp only [Sigma.mk.injEq, heq_eq_eq]
    constructor
    · ext x; simp only [mem_sdiff, mem_union]; constructor
      · rintro ⟨h1 | h1, h2⟩; exacts [h1, absurd (hZ h1) h2]
      · exact fun h => ⟨Or.inl h, hA x h⟩
    · ext x; simp only [mem_inter, mem_union]; constructor
      · rintro ⟨h1 | h1, h2⟩; exacts [absurd h2 (hA x h1), h1]
      · exact fun h => ⟨Or.inr h, hZ h⟩
  · intro X _; rfl
end KG

namespace KG
open Finset Classical

section shot
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
abbrev ers (A B : Finset (Fin n)) : Prop := ∃ y ∈ A, B = A.erase y
def cell (κ : Fin n → Option I) (X : Finset (Fin n)) : I → Finset (Fin n) := fun i => X.filter fun x => κ x = some i
def rsv (κ : Fin n → Option I) : Finset (Fin n) := univ.filter fun x => κ x = none
def Fl {R : ℕ} (f : (I → Finset (Fin n)) → Fin R) (r : Fin R) (w : I → Finset (Fin n)) : Prop :=
  ∀ w', MvP ers w w' → f w' ≠ r

lemma one_shot (κ : Fin n → Option I) {R : ℕ} (f : (I → Finset (Fin n)) → Fin R) (r : Fin R) {θ : ℕ → ℝ}
    (hθ : ∀ t k, Cov k t (θ t)) (s : ℕ) : ∃ D : Finset (Finset (Fin n)), IsCov univ s D ∧
      (D.card : ℝ) ≤ ∑ X ∈ powersetCard s univ, (ind (f (cell κ X) = r) + (ind (Fl f r (cell κ X)) * θ (X ∩ rsv κ).card +
        ind ((X ∩ rsv κ).card = 0))) := by
  choose DR hDR hDc using fun t => (hθ t (rsv κ).card).sub (rsv κ)
  set P := powersetCard s (univ : Finset (Fin n)) with hP
  set D1 := P.filter fun X => f (cell κ X) = r
  set D2 := P.filter fun X => Fl f r (cell κ X) ∧ X ∩ rsv κ ∈ DR (X ∩ rsv κ).card
  set D3 := P.filter fun X => (X ∩ rsv κ).card = 0
  have hcell : ∀ X : Finset (Fin n), cell κ (X \ rsv κ) = cell κ X := by
    intro X; funext i; ext x
    simp only [cell, mem_filter, mem_sdiff, rsv, mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, by rw [h.2]; simp⟩, h.2⟩
  refine ⟨D1 ∪ (D2 ∪ D3), ⟨fun X hX => ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
  · have : X ∈ P := by
      rcases mem_union.1 hX with h | h
      · exact (mem_filter.1 h).1
      · rcases mem_union.1 h with h | h <;> exact (mem_filter.1 h).1
    exact (mem_powersetCard.1 this).2
  · intro Y _ hY
    have hPe : ∀ y ∈ Y, Y.erase y ∈ P := fun y hy => mem_powersetCard.2 ⟨subset_univ _, by rw [card_erase_of_mem hy]; omega⟩
    by_cases hF : Fl f r (cell κ Y)
    · by_cases h0 : Y ∩ rsv κ = ∅
      · obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < Y.card)
        refine ⟨y, hy, mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hPe y hy, ?_⟩))⟩
        rw [card_eq_zero, ← subset_empty, ← h0]; exact inter_subset_inter_right (erase_subset _ _)
      · have hc : 0 < (Y ∩ rsv κ).card := card_pos.2 (nonempty_iff_ne_empty.2 h0)
        obtain ⟨y, hy, hd⟩ := (hDR ((Y ∩ rsv κ).card - 1)).2 (Y ∩ rsv κ) inter_subset_right (by omega)
        have hyY := (mem_inter.1 hy).1
        have hyR := (mem_inter.1 hy).2
        have e1 : Y.erase y ∩ rsv κ = (Y ∩ rsv κ).erase y := by rw [erase_inter]
        have e2 : cell κ (Y.erase y) = cell κ Y := by
          funext i; ext x; simp only [cell, mem_filter, mem_erase]
          constructor
          · exact fun h => ⟨h.1.2, h.2⟩
          · refine fun h => ⟨⟨?_, h.1⟩, h.2⟩
            rintro rfl; have := (mem_filter.1 hyR).2; rw [this] at h; simp at h
        refine ⟨y, hyY, mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hPe y hyY, ?_, ?_⟩))⟩
        · rw [e2]; exact hF
        · rw [e1, card_erase_of_mem hy]; exact hd
    · unfold Fl at hF; push Not at hF
      obtain ⟨w', ⟨i, B, ⟨y, hy, rfl⟩, rfl⟩, hr⟩ := hF
      obtain ⟨hyY, hyi⟩ := mem_filter.1 hy
      have e2 : cell κ (Y.erase y) = Function.update (cell κ Y) i ((cell κ Y i).erase y) := by
        funext i'
        by_cases h : i' = i
        · subst h; rw [Function.update_self]; ext x; simp only [cell, mem_filter, mem_erase]; tauto
        · rw [Function.update_of_ne h]; ext x; simp only [cell, mem_filter, mem_erase]
          constructor
          · exact fun h => ⟨h.1.2, h.2⟩
          · refine fun h' => ⟨⟨?_, h'.1⟩, h'.2⟩
            rintro rfl; rw [hyi] at h'; exact h (Option.some.inj h'.2).symm
      exact ⟨y, hyY, mem_union_left _ (mem_filter.2 ⟨hPe y hyY, by rw [e2]; exact hr⟩)⟩
  · have hD2 : (D2.card : ℝ) ≤ ∑ X ∈ P, ind (Fl f r (cell κ X)) * θ (X ∩ rsv κ).card := by
      have a1 : (D2.card : ℝ) = ∑ X ∈ P, ind (Fl f r (cell κ (X \ rsv κ))) * ind (X ∩ rsv κ ∈ DR (X ∩ rsv κ).card) := by
        rw [← sum_ind]; refine Finset.sum_congr rfl fun X _ => ?_; rw [hcell, ind_and]
      have a2 : ∑ X ∈ P, ind (Fl f r (cell κ X)) * θ (X ∩ rsv κ).card =
          ∑ X ∈ P, ind (Fl f r (cell κ (X \ rsv κ))) * θ (X ∩ rsv κ).card := Finset.sum_congr rfl fun X _ => by rw [hcell]
      rw [a1, a2, hP, sum_split (rsv κ) s (fun A => ind (Fl f r (cell κ A))) (fun Z => ind (Z ∈ DR Z.card)),
        sum_split (rsv κ) s (fun A => ind (Fl f r (cell κ A))) (fun Z => θ Z.card)]
      refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
      set t := s - A.card
      have b1 : ∑ Z ∈ powersetCard t (rsv κ), ind (Z ∈ DR Z.card) = ∑ Z ∈ powersetCard t (rsv κ), ind (Z ∈ DR t) :=
        Finset.sum_congr rfl fun Z hZ => by rw [(mem_powersetCard.1 hZ).2]
      have b2 : ∑ Z ∈ powersetCard t (rsv κ), θ Z.card = ∑ Z ∈ powersetCard t (rsv κ), θ t :=
        Finset.sum_congr rfl fun Z hZ => by rw [(mem_powersetCard.1 hZ).2]
      rw [b1, b2, sum_ind, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
      refine le_trans ?_ (hDc t)
      exact_mod_cast card_le_card fun Z hZ => (mem_filter.1 hZ).2
    have h1 : (D1.card : ℝ) = ∑ X ∈ P, ind (f (cell κ X) = r) := (sum_ind _ _).symm
    have h3 : (D3.card : ℝ) = ∑ X ∈ P, ind ((X ∩ rsv κ).card = 0) := (sum_ind _ _).symm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h3]
    have := (card_union_le D1 (D2 ∪ D3)).trans (Nat.add_le_add_left (card_union_le D2 D3) _)
    have : ((D1 ∪ (D2 ∪ D3)).card : ℝ) ≤ D1.card + (D2.card + D3.card) := by exact_mod_cast this
    linarith
end shot

/-- law of the random partition -/
noncomputable def lw (I : Type) [Fintype I] (γ : ℝ) : Option I → ℝ := fun o => o.elim γ fun _ => (1 - γ) / Fintype.card I
section step
variable {I : Type} [Fintype I] [DecidableEq I] {γ : ℝ}
lemma isP_lw (hI : 0 < Fintype.card I) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : IsP (lw I γ) := by
  have : (0:ℝ) < Fintype.card I := by exact_mod_cast hI
  refine ⟨fun o => by cases o <;> simp [lw]; exacts [h0, div_nonneg (by linarith) this.le], ?_⟩
  rw [Fintype.sum_option]; simp only [lw, Option.elim, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
lemma lw_eq (o : Option I) : Ex (lw I γ) (fun e => ind (e = o)) = lw I γ o := by
  unfold Ex
  rw [Finset.sum_eq_single o (fun z _ hz => mul_eq_zero_of_right _ (ind_false hz)) (by simp)]
  exact (congrArg (lw I γ o * ·) (ind_true rfl)).trans (mul_one _)

theorem avg_step {η c ρ1 ρ2 b : ℝ} {d Rr s n : ℕ} (hI : 0 < Fintype.card I) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ 4 * η) (hb : 0 ≤ b) (hc : 0 < c)
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hR : 0 < Rr)
    (hf : ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (f : Ω → (I → Finset (Fin n)) → Fin Rr), IsP μ ∧
          ∀ w, (∀ i, d ≤ (w i).card) → Ex μ (fun ω => Ex (unif (Fin Rr)) fun r => ind (∀ w', MvP ers w w' → f ω w' ≠ r)) ≤ 4 * η)
    (t1 : ∀ X : Finset (Fin n), X.card = s → Ex (pw fun _ : Fin n => lw I γ) (fun κ => ind (((X.filter fun x => κ x = none).card : ℝ) < c * s)) ≤ ρ1^s)
    (t2 : ∀ (i : I) (X : Finset (Fin n)), X.card = s → Ex (pw fun _ : Fin n => lw I γ) (fun κ => ind ((X.filter fun x => κ x = some i).card < d)) ≤ ρ2^s)
    (ih : ∀ t : ℕ, c * s ≤ t → t < s → ∀ k, Cov k t (b / (t+1))) :
    Cov n s ((Rr:ℝ)⁻¹ + (4 * η * (b / (c * s)) + (2 * ρ1^s + Fintype.card I * ρ2^s))) := by
  obtain ⟨Ω, _, μ, f, hμ, hf⟩ := hf
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have hcs : 0 < c * s := by positivity
  set θ : ℕ → ℝ := fun t => if c * s ≤ t ∧ t < s then min 1 (b / (t+1)) else 1 with hθd
  have hθ : ∀ t k, Cov k t (θ t) := by
    intro t k; simp only [hθd]; split_ifs with h
    · rcases min_choice (1:ℝ) (b / (t+1)) with h' | h' <;> rw [h']
      exacts [cov_one _ _, ih t h.1 h.2 k]
    · exact cov_one _ _
  have hθ1 : ∀ t, θ t ≤ 1 := by intro t; simp only [hθd]; split_ifs; exacts [min_le_left _ _, le_rfl]
  have hθ0 : ∀ t, 0 ≤ θ t := by intro t; simp only [hθd]; split_ifs; exacts [le_min zero_le_one (by positivity), zero_le_one]
  haveI : Nonempty (Fin Rr) := ⟨⟨0, hR⟩⟩
  have hl := isP_lw (I := I) hI hγ0.le hγ1.le
  have hκ : IsP (pw fun _ : Fin n => lw I γ) := isP_pw fun _ => hl
  set tot : (Fin n → Option I) × Ω × Fin Rr → ℝ := fun o => ∑ X ∈ powersetCard s univ, (ind (f o.2.1 (cell o.1 X) = o.2.2) +
    (ind (Fl (f o.2.1) o.2.2 (cell o.1 X)) * θ (X ∩ rsv o.1).card + ind ((X ∩ rsv o.1).card = 0))) with htot
  have hP : IsP (pr (pw fun _ : Fin n => lw I γ) (pr μ (unif (Fin Rr)))) := hκ.pr (hμ.pr isP_unif)
  suffices h : Ex (pr (pw fun _ : Fin n => lw I γ) (pr μ (unif (Fin Rr)))) tot ≤
      ((Rr:ℝ)⁻¹ + (4 * η * (b / (c * s)) + (2 * ρ1^s + Fintype.card I * ρ2^s))) * n.choose s by
    obtain ⟨o, ho⟩ := Ex_exists hP h
    obtain ⟨D, h1, h2⟩ := one_shot o.1 (f o.2.1) o.2.2 hθ s
    exact ⟨D, h1, h2.trans ho⟩
  rw [htot, Ex_sum]
  have hcard : ((powersetCard s (univ : Finset (Fin n))).card : ℝ) = n.choose s := by simp
  rw [← hcard, mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun X hX => ?_
  have hXc := (mem_powersetCard.1 hX).2
  -- pointwise bound
  have pt : ∀ o : (Fin n → Option I) × Ω × Fin Rr, ind (f o.2.1 (cell o.1 X) = o.2.2) +
    (ind (Fl (f o.2.1) o.2.2 (cell o.1 X)) * θ (X ∩ rsv o.1).card + ind ((X ∩ rsv o.1).card = 0)) ≤
      ind (f o.2.1 (cell o.1 X) = o.2.2) + ((ind (∀ i, d ≤ (cell o.1 X i).card) * ind (Fl (f o.2.1) o.2.2 (cell o.1 X))) * (b / (c * s)) +
        (2 * ind (((X.filter fun x => o.1 x = none).card : ℝ) < c * s) + ∑ i, ind ((X.filter fun x => o.1 x = some i).card < d))) := by
    rintro ⟨κ, ω, r⟩
    simp only
    refine add_le_add_right ?_ _
    have hT : X ∩ rsv κ = X.filter fun x => κ x = none := by ext x; simp [rsv]
    rw [hT]
    set t := (X.filter fun x => κ x = none).card with ht
    have hsum0 : 0 ≤ ∑ i, ind ((X.filter fun x => κ x = some i).card < d) := Finset.sum_nonneg fun _ _ => ind_nonneg _
    have hF0 := ind_nonneg (Fl (f ω) r (cell κ X))
    have hF1 := ind_le_one (Fl (f ω) r (cell κ X))
    have hbc : 0 ≤ b / (c * s) := by positivity
    have h01 : ind (t = 0) ≤ ind ((t:ℝ) < c * s) := ind_mono fun h => by rw [h]; simpa using hcs
    have h02 := ind_nonneg ((t:ℝ) < c * s)
    have hFt : ind (Fl (f ω) r (cell κ X)) * θ t ≤ 1 := mul_le_one₀ hF1 (hθ0 _) (hθ1 _)
    by_cases hg : ∀ i, d ≤ (cell κ X i).card
    · rw [ind_true hg, one_mul]
      by_cases hlt : (t:ℝ) < c * s
      · rw [ind_true hlt] at h01 ⊢
        have := mul_nonneg hF0 hbc
        linarith
      · have hts : t < s := by
          obtain ⟨i⟩ := Fintype.card_pos_iff.1 hI
          obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le hd (hg i))
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          rw [← hXc, ht]; apply card_lt_card
          refine (filter_ssubset).2 ⟨x, hx1, by rw [hx2]; simp⟩
        have e : θ t ≤ b / (c * s) := by
          simp only [hθd]; rw [if_pos ⟨not_lt.1 hlt, hts⟩]
          refine (min_le_right _ _).trans (div_le_div_of_nonneg_left hb hcs ?_)
          have := not_lt.1 hlt; linarith
        have := mul_le_mul_of_nonneg_left e hF0
        linarith
    · rw [ind_false hg]
      push Not at hg; obtain ⟨i, hi⟩ := hg
      have : 1 ≤ ∑ i, ind ((X.filter fun x => κ x = some i).card < d) := by
        have := Finset.single_le_sum (f := fun i => ind ((X.filter fun x => κ x = some i).card < d)) (fun _ _ => ind_nonneg _) (mem_univ i)
        rwa [ind_true (show (X.filter fun x => κ x = some i).card < d from hi)] at this
      linarith
  refine (Ex_mono hP pt).trans ?_
  rw [Ex_add, Ex_add, Ex_add, Ex_mul_right, Ex_mul_left, Ex_sum]
  have u1 : Ex (pr (pw fun _ : Fin n => lw I γ) (pr μ (unif (Fin Rr)))) (fun o => ind (f o.2.1 (cell o.1 X) = o.2.2)) = (Rr:ℝ)⁻¹ := by
    rw [Ex_pr]; simp only [Ex_pr]
    have : ∀ k : Fin Rr, Ex (unif (Fin Rr)) (fun r => ind (k = r)) = (Rr:ℝ)⁻¹ := by
      intro k; rw [Ex_unif, Finset.sum_eq_single k (fun z _ hz => ind_false (Ne.symm hz)) (by simp), ind_true rfl, one_div, Fintype.card_fin]
    simp only [this, Ex_const hμ, Ex_const hκ]
  have u2 : Ex (pr (pw fun _ : Fin n => lw I γ) (pr μ (unif (Fin Rr))))
      (fun o => ind (∀ i, d ≤ (cell o.1 X i).card) * ind (Fl (f o.2.1) o.2.2 (cell o.1 X))) ≤ 4 * η := by
    rw [Ex_pr]; simp only [Ex_pr, Ex_mul_left]
    have hη : ∀ κ : Fin n → Option I, ind (∀ i, d ≤ (cell κ X i).card) * Ex μ (fun ω => Ex (unif (Fin Rr)) fun r => ind (Fl (f ω) r (cell κ X))) ≤ 4 * η := by
      intro κ
      by_cases hg : ∀ i, d ≤ (cell κ X i).card
      · rw [ind_true hg, one_mul]; exact hf _ hg
      · rw [ind_false hg, zero_mul]
        exact hη0
    exact (Ex_mono hκ hη).trans (le_of_eq (Ex_const hκ _))
  have u3 : Ex (pr (pw fun _ : Fin n => lw I γ) (pr μ (unif (Fin Rr)))) (fun o => ind (((X.filter fun x => o.1 x = none).card : ℝ) < c * s)) ≤ ρ1^s := by
    rw [Ex_pr]; simp only [Ex_const (hμ.pr isP_unif)]; exact t1 X hXc
  have u4 : ∀ i, Ex (pr (pw fun _ : Fin n => lw I γ) (pr μ (unif (Fin Rr)))) (fun o => ind ((X.filter fun x => o.1 x = some i).card < d)) ≤ ρ2^s := by
    intro i; rw [Ex_pr]; simp only [Ex_const (hμ.pr isP_unif)]; exact t2 i X hXc
  have u5 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => u4 i
  rw [sum_const, card_univ, nsmul_eq_mul] at u5
  have hbc : 0 ≤ b / (c * s) := by positivity
  have := mul_le_mul_of_nonneg_right u2 hbc
  rw [u1]; linarith
end step
end KG

namespace KG
open Finset Classical

lemma ev_small {ρ1 ρ2 m e : ℝ} (h1 : 0 < ρ1) (h1' : ρ1 < 1) (h2 : 0 < ρ2) (h2' : ρ2 < 1) (he : 0 < e) :
    ∀ᶠ s : ℕ in Filter.atTop, ((s:ℝ) + 1) * (2 * ρ1^s + m * ρ2^s) < e := by
  have a1 := tendsto_self_mul_const_pow_of_lt_one h1.le h1'
  have a2 := tendsto_self_mul_const_pow_of_lt_one h2.le h2'
  have b1 := tendsto_pow_atTop_nhds_zero_of_lt_one h1.le h1'
  have b2 := tendsto_pow_atTop_nhds_zero_of_lt_one h2.le h2'
  have := ((a1.add b1).const_mul 2).add ((a2.add b2).const_mul m)
  simp only [add_zero, mul_zero] at this
  refine (this.eventually (gt_mem_nhds he)).mono fun s hs => ?_
  refine lt_of_eq_of_lt ?_ hs; ring

set_option maxHeartbeats 1000000 in
theorem rec_step {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : ∃ c : ℝ, 0 < c ∧ ∃ s0 : ℕ, ∀ s : ℕ, s0 ≤ s → ∀ b : ℝ, 0 ≤ b →
    (∀ t : ℕ, c * s ≤ t → t < s → ∀ k, Cov k t (b / (t+1))) → ∀ n, Cov n s ((1 + ε + ε * b) / (s+1)) := by
  set γ : ℝ := ε / 16 with hγ
  set η : ℝ := ε^2 / 768 with hη
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ]; linarith
  have hη0 : 0 < η := by positivity
  have hεε : ε^2 ≤ ε := by nlinarith
  obtain ⟨I, _, _, hI, H⟩ := colours hη0 (by rw [hη]; linarith)
  set m : ℝ := (Fintype.card I : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hI
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast hI
  have h1γ : 0 < 1 - γ := by linarith
  obtain ⟨ρ1, r1, r1', T1⟩ := tail (q := γ) (a := γ/2) hγ0 hγ1 (by positivity) (by linarith)
  obtain ⟨ρ2, r2, r2', T2⟩ := tail (q := (1-γ)/m) (a := (1-γ)^2/m) (by positivity) (by rw [div_lt_one hm0]; linarith) (by positivity)
    (by apply div_lt_div_of_pos_right _ hm0; nlinarith)
  have hl := isP_lw (I := I) hI hγ0.le hγ1.le
  obtain ⟨s1, hs1⟩ := Filter.eventually_atTop.1 (ev_small (m := m) r1 r1' r2 r2' (by positivity : 0 < ε/2))
  obtain ⟨s2, hs2⟩ := exists_nat_ge (8 * (2 * m + 1) / ε)
  refine ⟨γ/2, by positivity, s1 + s2 + 1, ?_⟩
  intro s hs b hb ih n
  have q1 := hs1 s (by omega)
  have q2 : 8 * (2 * m + 1) ≤ ε * s := by
    have : (s2:ℝ) ≤ s := by exact_mod_cast (by omega : s2 ≤ s)
    have := hs2.trans this
    rw [div_le_iff₀ h0] at this; linarith
  have hs0 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  set d := ⌊(1-γ)^2/m * s⌋₊ with hd
  have d1 : (d:ℝ) ≤ (1-γ)^2/m * s := Nat.floor_le (by positivity)
  have d2 : (1-γ)^2/m * s < d + 1 := Nat.lt_floor_add_one _
  have hg2 : 1 - ε/8 ≤ (1-γ)^2 := by rw [hγ]; nlinarith
  have hsm : 16 * m ≤ s := by nlinarith
  have hd1 : 1 ≤ d := by
    rw [hd]; apply Nat.le_floor; push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith
  obtain ⟨R, hR0, hR1, HR⟩ := H d hd1
  have hRr : (0:ℝ) < R := by exact_mod_cast hR0
  have key := avg_step (I := I) (γ := γ) (η := η) (c := γ/2) (ρ1 := ρ1) (ρ2 := ρ2) (b := b) (d := d) (Rr := R) (s := s) (n := n) hI hγ0 hγ1
    (by positivity) hb (by positivity) (by omega) hd1 hR0
    (by
      obtain ⟨Ω, i, μ, f, hμ, hf⟩ := HR (Finset (Fin n)) ers (fun A => d ≤ A.card) (by
        intro A hA
        have : (A.image A.erase).card = A.card := card_image_of_injOn (erase_injOn A)
        obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (s := A.image A.erase) (n := d) (by rw [this]; exact hA)
        refine ⟨D, hDc, fun B hB => ?_⟩
        obtain ⟨y, hy, rfl⟩ := mem_image.1 (hD hB)
        exact ⟨⟨y, hy, rfl⟩, (erase_ssubset hy).ne⟩)
      exact ⟨Ω, i, μ, f, hμ, hf⟩)
    (by
      intro X hX
      have := T1 (Fin n) (Option I) (lw I γ) hl (fun e => e = none) (lw_eq none) X
      rw [hX] at this; convert this)
    (by
      intro i X hX
      have := T2 (Fin n) (Option I) (lw I γ) hl (fun e => e = some i) (lw_eq (some i)) X
      rw [hX] at this
      refine (Ex_mono (isP_pw fun _ => hl) fun κ => ind_mono fun h => ?_).trans this
      refine lt_of_lt_of_le (Nat.cast_lt.2 ?_) d1
      convert h)
    ih
  refine key.mono ?_
  have hsp : (0:ℝ) < s + 1 := by linarith
  rw [le_div_iff₀ hsp]
  -- three parts
  have p1 : (R:ℝ)⁻¹ * (s+1) ≤ 1 + ε/2 := by
    rw [inv_mul_le_iff₀ hRr]
    have a1 : (1-γ)^2 * s - m ≤ m * d := by
      have := mul_le_mul_of_nonneg_left d2.le hm0.le
      have e : m * ((1-γ)^2/m * s) = (1-γ)^2 * s := by field_simp
      rw [e] at this; linarith
    have a2 : (1 - ε/8) * s - m ≤ m * d := by nlinarith
    have hη1 : 2 * η ≤ ε/8 := by rw [hη]; linarith
    have a3 : (1 - ε/8) * ((1 - ε/8) * s - m) ≤ R := by
      refine le_trans ?_ hR1
      have : 0 ≤ (1 - ε/8) * s - m := by nlinarith
      exact mul_le_mul (by linarith) a2 this (by linarith)
    have a4 : (1 - ε/4) * s - m ≤ R := by
      refine le_trans ?_ a3
      nlinarith [mul_nonneg (mul_nonneg h0.le h0.le) (by linarith : (0:ℝ) ≤ s), mul_nonneg h0.le hm0.le]
    have a5 : (s:ℝ) + 1 ≤ (1 + ε/2) * ((1 - ε/4) * s - m) := by
      have : ε^2 * s ≤ ε * s := mul_le_mul_of_nonneg_right hεε (by linarith)
      have : ε * m ≤ m := by nlinarith
      nlinarith
    calc _ ≤ _ := a5
      _ ≤ (1 + ε/2) * R := mul_le_mul_of_nonneg_left a4 (by linarith)
      _ = _ := by ring
  have p2 : 4 * η * (b / (γ/2 * s)) * (s+1) ≤ ε * b := by
    have e : 4 * η * (b / (γ/2 * s)) * (s+1) = (ε * b) * ((s+1) / (6 * s)) := by
      rw [hη, hγ]; field_simp; ring
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by linarith)]; linarith
  have : ((R:ℝ)⁻¹ + (4 * η * (b / (γ/2 * s)) + (2 * ρ1^s + m * ρ2^s))) * (s+1) =
    (R:ℝ)⁻¹ * (s+1) + 4 * η * (b / (γ/2 * s)) * (s+1) + (s+1) * (2 * ρ1^s + m * ρ2^s) := by ring
  rw [this]; linarith

lemma all_B : ∃ B : ℝ, 0 ≤ B ∧ ∀ s n : ℕ, Cov n s (B / (s+1)) := by
  obtain ⟨c, hc, s0, h⟩ := rec_step (ε := 1/2) (by norm_num) (by norm_num)
  refine ⟨s0 + 3, by positivity, fun s => ?_⟩
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n
    have hsp : (0:ℝ) < s + 1 := by positivity
    by_cases hs : s0 ≤ s
    · refine (h s hs (s0 + 3) (by positivity) (fun t _ ht k => ih t ht k) n).mono ?_
      have : (0:ℝ) ≤ s0 := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hsp.le
    · refine (cov_one n s).mono ?_
      rw [le_div_iff₀ hsp]; have : (s:ℝ) ≤ s0 := by exact_mod_cast (by omega : s ≤ s0)
      linarith

theorem boots {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/2) : ∃ s0 : ℕ, ∀ s : ℕ, s0 ≤ s → ∀ n, Cov n s ((1 + 5 * ε) / (s+1)) := by
  obtain ⟨B, hB, hall⟩ := all_B
  obtain ⟨c, hc, s0, h⟩ := rec_step h0 (by linarith)
  have key : ∀ k : ℕ, ∃ s1 : ℕ, ∀ s : ℕ, s1 ≤ s → ∀ n, Cov n s ((1 + 4 * ε + ε^k * B) / (s+1)) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun s _ n => (hall s n).mono (div_le_div_of_nonneg_right (by rw [pow_zero]; linarith) (by positivity))⟩
    | succ k ih =>
      obtain ⟨s1, hs1⟩ := ih
      obtain ⟨s2, hs2⟩ := exists_nat_ge (s1 / c)
      refine ⟨s0 + s2, fun s hs n => ?_⟩
      refine (h s (by omega) (1 + 4 * ε + ε^k * B) (by positivity) (fun t ht _ k' => hs1 t ?_ k') n).mono ?_
      · have : (s2:ℝ) ≤ s := by exact_mod_cast (by omega : s2 ≤ s)
        have := hs2.trans this
        rw [div_le_iff₀ hc] at this
        have : (s1:ℝ) ≤ t := by linarith
        exact_mod_cast this
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [pow_succ]; nlinarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le (by linarith : ε < 1)).mul_const B
  rw [zero_mul] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds h0)).exists
  obtain ⟨s1, hs1⟩ := key k
  exact ⟨s1, fun s hs n => (hs1 s hs n).mono (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
end KG

namespace KG
open Finset
open OMA.S_kneser_graph_kg_2k_plus_1_k_domination_number_asymptotics

lemma dom_upper {k : ℕ} {θ : ℝ} (h : Cov (2*k+1) k θ) :
    (dominationNumber (kneserGraph (2*k+1) k) : ℝ) ≤ θ * (2*k+1).choose k := by
  classical
  obtain ⟨D, ⟨h1, h2⟩, h3⟩ := h
  let S : Finset {s : Finset (Fin (2*k+1)) // s.card = k} := univ.filter fun v => v.1 ∈ D
  have hS : IsDominatingSet (kneserGraph (2*k+1) k) S := by
    intro v hv
    obtain ⟨y, hy, hd⟩ := h2 v.1ᶜ (subset_univ _) (by rw [card_compl, v.2, Fintype.card_fin]; omega)
    have hu : (⟨v.1ᶜ.erase y, (h1 _ hd).2⟩ : {s : Finset (Fin (2*k+1)) // s.card = k}) ∈ S := mem_filter.2 ⟨mem_univ _, hd⟩
    refine ⟨_, hu, fun he => hv (he ▸ hu), ?_⟩
    exact disjoint_of_subset_right (erase_subset _ _) disjoint_compl_right
  have hc : S.card ≤ D.card := card_le_card_of_injOn (fun v => v.1) (fun v hv => (mem_filter.1 hv).2) (fun a _ b _ h => Subtype.ext h)
  have : dominationNumber (kneserGraph (2*k+1) k) ≤ S.card := Nat.sInf_le ⟨S, hS, rfl⟩
  exact (by exact_mod_cast this.trans hc : (dominationNumber (kneserGraph (2*k+1) k) : ℝ) ≤ D.card).trans h3

lemma dom_lower (k : ℕ) : (2*k+1).choose k ≤ (k+2) * dominationNumber (kneserGraph (2*k+1) k) := by
  classical
  have hne : {m : ℕ | ∃ S : Finset {s : Finset (Fin (2*k+1)) // s.card = k}, IsDominatingSet (kneserGraph (2*k+1) k) S ∧ S.card = m}.Nonempty :=
    ⟨_, univ, fun v hv => absurd (mem_univ v) hv, rfl⟩
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem hne
  have hc' : dominationNumber (kneserGraph (2*k+1) k) = S.card := hc.symm
  rw [hc']
  have hcov : powersetCard k (univ : Finset (Fin (2*k+1))) ⊆ S.biUnion fun u => insert u.1 (powersetCard k u.1ᶜ) := by
    intro X hX
    have hXc := (mem_powersetCard.1 hX).2
    rw [mem_biUnion]
    by_cases hm : (⟨X, hXc⟩ : {s : Finset (Fin (2*k+1)) // s.card = k}) ∈ S
    · exact ⟨_, hm, mem_insert_self _ _⟩
    · obtain ⟨u, hu, ha⟩ := hS _ hm
      exact ⟨u, hu, mem_insert_of_mem (mem_powersetCard.2 ⟨subset_compl_iff_disjoint_right.2 ha.2, hXc⟩)⟩
  have h1 := card_le_card hcov
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h1
  refine h1.trans (card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (k+2) fun u _ => ?_).trans (by rw [smul_eq_mul, mul_comm])))
  refine (card_insert_le _ _).trans ?_
  rw [card_powersetCard, card_compl, u.2, Fintype.card_fin, show 2*k+1-k = k+1 by omega, Nat.choose_succ_self_right]

theorem final : Filter.Tendsto
      (fun k : ℕ => ((k : ℝ) + 2) * (dominationNumber (kneserGraph (2 * k + 1) k) : ℝ) /
        ((2 * k + 1).choose k : ℝ))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (δ/8) (1/2) with hε
  have e0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have e1 : ε ≤ 1/2 := min_le_right _ _
  have e2 : ε ≤ δ/8 := min_le_left _ _
  obtain ⟨s0, h⟩ := boots e0 e1
  obtain ⟨s1, hs1⟩ := exists_nat_ge (4/ε)
  refine ⟨s0 + s1, fun k hk => ?_⟩
  have hN : (0:ℝ) < (2*k+1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hu := dom_upper (h k (by omega) (2*k+1))
  have hl : ((2*k+1).choose k : ℝ) ≤ (k+2) * dominationNumber (kneserGraph (2*k+1) k) := by exact_mod_cast dom_lower k
  have hk1 : 4 ≤ ε * k := by
    have : (s1:ℝ) ≤ k := by exact_mod_cast (by omega : s1 ≤ k)
    have := hs1.trans this
    rw [div_le_iff₀ e0] at this; linarith
  have hk0 : (0:ℝ) < k + 1 := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 ≤ ((k : ℝ) + 2) * (dominationNumber (kneserGraph (2 * k + 1) k) : ℝ) / ((2 * k + 1).choose k : ℝ) := by
      rw [le_div_iff₀ hN]; linarith
    linarith
  · have : ((k : ℝ) + 2) * (dominationNumber (kneserGraph (2 * k + 1) k) : ℝ) / ((2 * k + 1).choose k : ℝ) ≤ 1 + 6 * ε := by
      rw [div_le_iff₀ hN]
      have a : ((k:ℝ) + 2) * ((1 + 5 * ε) / (k+1)) ≤ 1 + 6 * ε := by
        rw [mul_div_assoc', div_le_iff₀ hk0]; nlinarith
      calc _ ≤ ((k:ℝ) + 2) * ((1 + 5 * ε) / (k+1) * (2*k+1).choose k) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = ((k:ℝ) + 2) * ((1 + 5 * ε) / (k+1)) * (2*k+1).choose k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right a hN.le
    linarith
end KG

theorem OMA.solution : type_of% @OMA.S_kneser_graph_kg_2k_plus_1_k_domination_number_asymptotics.main :=
  KG.final
