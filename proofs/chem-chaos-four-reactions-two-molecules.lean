import OMAStatements.S_chem_chaos_four_reactions_two_molecules

/-!
Problem: Can four reactions with at most two molecules on each side be chaotic?
Upstream: statements/chem-chaos-four-reactions-two-molecules.lean (declaration OMA.S_chem_chaos_four_reactions_two_molecules.main)
Credit: @agi2029

DISPROOF. The conjectured answer is no; the answer is yes. The network

  Z → ∅ (rate 1),   Y → 2X (rate 1/4),   X + Z → 2Z (rate 1),   2X → X + Y (rate 1/400)

has four reactions, at most two molecules on each side of each reaction, and is chaotic in the sense of the
problem: its flow has a compact invariant set in the nonnegative octant on which the time-one map has
positive entropy. Its equations are

  X' = Y/2 - X Z - X²/400,   Y' = X²/400 - Y/4,   Z' = X Z - Z.

How it behaves: X grows slowly out of the loop 2X → X + Y, Y → 2X, until Z, which feeds on X, breaks out
and uses X up. Between two outbreaks Z falls below e^(-300) on some orbits, which makes this kind of chaos
easy to miss in a computer search.

Outline.
1. (`Sym`, `Link`) In the units Z = (2/5) z, X = x, Y = y/10, take the section `z = 1` and on it three thin
   boxes `A`, `B`, `D` around curves, with return maps `A → {A, B}`, `B → D`, `D → A`, each stretching a box
   across its targets. Then every sequence of the two trips `A → {A, B}` and `B → D → A → {A, B}` is realised
   by a complete orbit, orbits with different sequences separate, and `coverEntropy` of the time-one map is
   positive.
2. (`Flow`, `GFld`) The field is cut off outside `[0,16]³` to get a global flow.
3. (`Pack`, `Rp`) Polynomials in three variables with bounded degree and small integer coefficients are
   packed into one integer; masks certify the digits and the sum of their absolute values.
4. (`G6A`, `GEngF`, `G6B`) One time step: a Taylor polynomial in time and in the two box coordinates, with a
   residual bound and an error box which the orbit cannot leave. The box sits in a frame which moves with
   the orbit, and every direction of the frame has its own growth rate.
5. (`G6C`, `G6D`, `G6E`, `G6F`) The runs also follow `log z`, whose derivative `x - 1` does not contain `z`:
   while `z` is tiny it is replaced by 0 with a small error, and later it is restored from its logarithm.
6. (`GEndD`, `GCross`, `GEndS`, `GBxs`) End checks of a run: exact arrival on the section, position in the
   strip around the target box, stretching across it.
7. Data for the three runs, checked by kernel computation (`decide +kernel`).
8. (`net`) The system in the units above is the mass-action field of the network, and the invariant set and
   its entropy are carried over to the original units.

Scope. This settles the question as stated, for one explicit network with one explicit set of rates. It
proves chaos in the sense of positive entropy on a compact invariant set; it does not prove that this set
attracts nearby solutions.

Credit. The question is from T. Plesa and J. C. Sprott, arXiv:2601.02787 (Problem 5.6). The Lean statement
is by @nlhoahiep. On the problem board, @Harry-Jing enumerated the networks of this class (checked again by
@perturbedmuffin), and @Harry-Jing, @mrcoven94, @derek1403 and @seionwon posted computer searches of it;
those found no candidate, and the network used here is a new one. The method and the general part of the Lean
code are those of our earlier disproof of chem-chaos-six-terms-few-quadratic.
-/

namespace Chem
open Set Filter Topology Dynamics

/-- a continuous function which is positive on a compact set is bounded below there -/
lemma cpt_pos {Z : Type*} [TopologicalSpace Z] {C : Set Z} (hC : IsCompact C) {f : Z → ℝ}
    (hf : ContinuousOn f C) (hp : ∀ z ∈ C, 0 < f z) : ∃ ε > 0, ∀ z ∈ C, ε ≤ f z := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨z, hz, h⟩ := hC.exists_isMinOn hne hf
    exact ⟨f z, hp z hz, fun w hw => h hw⟩

structure Flw {X : Type*} [TopologicalSpace X] (Φ : ℝ → X → X) : Prop where
  cont : Continuous (fun p : ℝ × X => Φ p.1 p.2)
  zero : ∀ v, Φ 0 v = v
  add : ∀ s t v, Φ (s + t) v = Φ s (Φ t v)

section
variable {X : Type*} [MetricSpace X] {Φ : ℝ → X → X}

lemma Flw.cont' (F : Flw Φ) {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {g : Y → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => Φ (f y) (g y) :=
  F.cont.comp (hf.prodMk hg)

lemma Flw.contOn (F : Flw Φ) {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {g : Y → X} {s : Set Y}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun y => Φ (f y) (g y)) s :=
  F.cont.comp_continuousOn (hf.prodMk hg)

/-- itinerary sets -/
def Wd (Φ : ℝ → X → X) (S : Bool → Set X) (τ : Bool → X → ℝ) : List Bool → Set X
  | [] => univ
  | a :: l => {p | p ∈ S a ∧ Φ (τ a p) p ∈ Wd Φ S τ l}

variable {N : Set X} {S : Bool → Set X} {τ : Bool → X → ℝ}

lemma Wd_closed (F : Flw Φ) (hS : ∀ a, IsClosed (S a)) (hc : ∀ a, ContinuousOn (τ a) (S a)) :
    ∀ l, IsClosed (Wd Φ S τ l)
  | [] => isClosed_univ
  | a :: l => (F.contOn (hc a) continuousOn_id).preimage_isClosed_of_isClosed (hS a)
      (Wd_closed F hS hc l)

lemma Wd_orbit (F : Flw Φ) {c : ℝ} (hc : ∀ a, ∀ p ∈ S a, c ≤ τ a p) (hc0 : 0 < c)
    (seg : ∀ a, ∀ p ∈ S a, ∀ t ∈ Icc 0 (τ a p), Φ t p ∈ N) (l' : List Bool) :
    ∀ l p, p ∈ Wd Φ S τ (l ++ l') → ∃ T, c * l.length ≤ T ∧ Φ T p ∈ Wd Φ S τ l' ∧
      ∀ t ∈ Ico 0 T, Φ t p ∈ N
  | [], p, h => ⟨0, by simp, by rw [F.zero]; exact h, by simp⟩
  | a :: l, p, h => by
    obtain ⟨T, h1, h2, h3⟩ := Wd_orbit F hc hc0 seg l' l _ h.2
    have h4 := hc a p h.1
    refine ⟨T + τ a p, by push_cast [List.length_cons]; linarith, by rw [F.add]; exact h2, ?_⟩
    intro t ht
    by_cases h5 : t ≤ τ a p
    · exact seg a p h.1 t ⟨ht.1, h5⟩
    · have := h3 (t - τ a p) ⟨by linarith, by linarith [ht.2]⟩
      rwa [← F.add, sub_add_cancel] at this

lemma sep_one (F : Flw Φ) (hS : ∀ a, IsCompact (S a)) (disj : Disjoint (S true) (S false))
    (hc : ∀ a, ContinuousOn (τ a) (S a)) {h : X → ℝ} (h0 : ∀ a, ∀ p ∈ S a, h p = 0)
    {η : ℝ} (hη : 0 < η) (tr : ∀ a, ∀ p ∈ S a, ∀ t, |t| ≤ η → h (Φ t p) = 0 → t = 0) :
    ∃ ε > 0, ∀ a a', ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') < ε →
      a = a' ∧ |θ + τ a p - τ a' p'| ≤ η := by
  have key : ∀ a a', ∃ ε > 0, ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') < ε →
      a = a' ∧ |θ + τ a p - τ a' p'| ≤ η := by
    intro a a'
    have hz : ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') = 0 → θ = 0 ∧ p = p' := by
      intro p hp p' hp' θ hθ hd
      have h1 := dist_eq_zero.1 hd
      have h2 := tr a' p' hp' θ hθ (by rw [← h1]; exact h0 a p hp)
      refine ⟨h2, ?_⟩
      rw [h1, h2, F.zero]
    have hcp : IsCompact ((S a ×ˢ S a') ×ˢ Icc (-η) η) := ((hS a).prod (hS a')).prod isCompact_Icc
    have hdc : Continuous fun z : (X × X) × ℝ => dist z.1.1 (Φ z.2 z.1.2) :=
      (continuous_fst.comp continuous_fst).dist
        (F.cont' continuous_snd (continuous_snd.comp continuous_fst))
    by_cases haa : a = a'
    · subst haa
      have hgc : ContinuousOn (fun z : (X × X) × ℝ => z.2 + τ a z.1.1 - τ a z.1.2)
          ((S a ×ˢ S a) ×ˢ Icc (-η) η) := by
        exact (continuousOn_snd.add ((hc a).comp (continuous_fst.comp continuous_fst).continuousOn
          (fun z hz => hz.1.1))).sub ((hc a).comp (continuous_snd.comp continuous_fst).continuousOn
          (fun z hz => hz.1.2))
      have hcl : IsCompact (((S a ×ˢ S a) ×ˢ Icc (-η) η) ∩
          (fun z : (X × X) × ℝ => |z.2 + τ a z.1.1 - τ a z.1.2|) ⁻¹' Ici η) :=
        hcp.of_isClosed_subset (hgc.abs.preimage_isClosed_of_isClosed hcp.isClosed isClosed_Ici)
          inter_subset_left
      obtain ⟨ε, he, h1⟩ := cpt_pos hcl hdc.continuousOn (by
        rintro ⟨⟨p, p'⟩, θ⟩ ⟨⟨⟨hp, hp'⟩, hθ⟩, hb⟩
        refine lt_of_le_of_ne dist_nonneg fun h2 => ?_
        obtain ⟨h3, h4⟩ := hz p hp p' hp' θ (abs_le.2 hθ) h2.symm
        simp only [mem_preimage, mem_Ici] at hb
        subst h4
        rw [h3] at hb
        simp at hb
        linarith)
      refine ⟨ε, he, fun p hp p' hp' θ hθ hd => ⟨rfl, ?_⟩⟩
      by_contra hb
      exact absurd (h1 ((p, p'), θ) ⟨⟨⟨hp, hp'⟩, abs_le.1 hθ⟩, (not_le.1 hb).le⟩) (not_le.2 hd)
    · obtain ⟨ε, he, h1⟩ := cpt_pos hcp hdc.continuousOn (by
        rintro ⟨⟨p, p'⟩, θ⟩ ⟨⟨hp, hp'⟩, hθ⟩
        refine lt_of_le_of_ne dist_nonneg fun h2 => ?_
        obtain ⟨h3, h4⟩ := hz p hp p' hp' θ (abs_le.2 hθ) h2.symm
        simp only at h4 hp hp'
        subst h4
        cases a <;> cases a' <;> simp at haa
        · exact Set.disjoint_left.1 disj hp' hp
        · exact Set.disjoint_left.1 disj hp hp')
      exact ⟨ε, he, fun p hp p' hp' θ hθ hd =>
        absurd (h1 ((p, p'), θ) ⟨⟨hp, hp'⟩, abs_le.1 hθ⟩) (not_le.2 hd)⟩
  choose e he h1 using key
  refine ⟨min (min (e true true) (e true false)) (min (e false true) (e false false)),
    by simp [he], fun a a' p hp p' hp' θ hθ hd => h1 a a' p hp p' hp' θ hθ (hd.trans_le ?_)⟩
  cases a <;> cases a' <;> simp

lemma sep_word (F : Flw Φ) {ε η Tm : ℝ}
    (h1 : ∀ a a', ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') < ε →
      a = a' ∧ |θ + τ a p - τ a' p'| ≤ η) (hT : ∀ a, ∀ p ∈ S a, τ a p ≤ Tm)
    (hp : ∀ a, ∀ p ∈ S a, 0 < τ a p) :
    ∀ l l' : List Bool, l.length = l'.length → ∀ v ∈ Wd Φ S τ l, ∀ v' ∈ Wd Φ S τ l', ∀ θ, |θ| ≤ η →
      (∀ t, 0 ≤ t → t ≤ Tm * l.length → dist (Φ t v) (Φ (t + θ) v') < ε) → l = l'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by simp at h
  | a :: l, a' :: l', h, v, hv, v', hv', θ, hθ, hd => by
    have hT0 : 0 < Tm := (hp a v hv.1).trans_le (hT a v hv.1)
    have h2 := hd 0 le_rfl (by positivity)
    rw [F.zero, zero_add] at h2
    obtain ⟨h3, h4⟩ := h1 a a' v hv.1 v' hv'.1 θ hθ h2
    subst h3
    have := sep_word F h1 hT hp l l' (by simpa using h) _ hv.2 _ hv'.2 _ h4 (by
      intro t ht htl
      have h5 := hT a v hv.1
      have h6 := hp a v hv.1
      have := hd (t + τ a v) (by linarith) (by push_cast [List.length_cons]; linarith)
      rw [F.add] at this
      rwa [← F.add _ _ v', show t + (θ + τ a v - τ a v') + τ a v' = t + τ a v + θ by ring])
    rw [this]

lemma Flw.iter (F : Flw Φ) (v : X) : ∀ k : ℕ, (Φ 1)^[k] v = Φ k v
  | 0 => by simp [F.zero]
  | k + 1 => by rw [Function.iterate_succ_apply', F.iter v k, ← F.add]; push_cast; ring_nf

lemma close_all (F : Flw Φ) (hN : IsCompact N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ N, ∀ y ∈ N, dist x y < δ → ∀ t ∈ Icc (0 : ℝ) 1, dist (Φ t x) (Φ t y) < ε := by
  have hf : Continuous fun z : (X × X) × ℝ => dist (Φ z.2 z.1.1) (Φ z.2 z.1.2) :=
    (F.cont' continuous_snd (continuous_fst.comp continuous_fst)).dist
      (F.cont' continuous_snd (continuous_snd.comp continuous_fst))
  have hcp : IsCompact (((N ×ˢ N) ×ˢ Icc (0 : ℝ) 1) ∩
      (fun z : (X × X) × ℝ => dist (Φ z.2 z.1.1) (Φ z.2 z.1.2)) ⁻¹' Ici ε) :=
    ((hN.prod hN).prod isCompact_Icc).inter_right (isClosed_Ici.preimage hf)
  obtain ⟨δ, hδ, h⟩ := cpt_pos hcp (f := fun z => dist z.1.1 z.1.2)
    ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst)).continuousOn (by
      rintro ⟨⟨x, y⟩, t⟩ ⟨_, hb⟩
      refine lt_of_le_of_ne dist_nonneg fun h2 => ?_
      have h3 := dist_eq_zero.1 h2.symm
      simp only at h3
      subst h3
      simp only [mem_preimage, dist_self, mem_Ici] at hb
      linarith)
  refine ⟨δ, hδ, fun x hx y hy hd t ht => ?_⟩
  by_contra hb
  exact absurd (h ((x, y), t) ⟨⟨⟨hx, hy⟩, ht⟩, not_lt.1 hb⟩) (not_le.2 hd)

/-- the invariant set -/
def Kinv (Φ : ℝ → X → X) (N : Set X) : Set X := {v | ∀ t, Φ t v ∈ N}

lemma Kinv_compact (F : Flw Φ) (hN : IsCompact N) : IsCompact (Kinv Φ N) := by
  refine hN.of_isClosed_subset ?_ (fun v hv => by simpa [F.zero] using hv 0)
  have : Kinv Φ N = ⋂ t, (Φ t) ⁻¹' N := by ext; simp [Kinv]
  rw [this]
  exact isClosed_iInter fun t => hN.isClosed.preimage (F.cont' continuous_const continuous_id)

/-- every word is realised by a complete orbit in `N` -/
lemma word_full (F : Flw Φ) (hN : IsCompact N) (hS : ∀ a, IsCompact (S a))
    (hτ : ∀ a, ContinuousOn (τ a) (S a)) {c : ℝ} (hc : ∀ a, ∀ p ∈ S a, c ≤ τ a p) (hc0 : 0 < c)
    (seg : ∀ a, ∀ p ∈ S a, ∀ t ∈ Icc 0 (τ a p), Φ t p ∈ N)
    (hW : ∀ l, (Wd Φ S τ l).Nonempty) (l : List Bool) :
    ∃ v ∈ Wd Φ S τ l, v ∈ Kinv Φ N := by
  let Y : ℕ → Set X := fun M => (Wd Φ S τ l ∩ N) ∩ {v | ∀ t ∈ Ioo (-(c * M)) (c * M), Φ t v ∈ N}
  have hYc : ∀ M, IsClosed (Y M) := by
    intro M
    refine ((Wd_closed F (fun a => (hS a).isClosed) hτ l).inter hN.isClosed).inter ?_
    have : {v | ∀ t ∈ Ioo (-(c * M)) (c * M), Φ t v ∈ N} =
      ⋂ t ∈ Ioo (-(c * M)) (c * M), (Φ t) ⁻¹' N := by ext; simp
    rw [this]
    exact isClosed_biInter fun t _ => hN.isClosed.preimage (F.cont' continuous_const continuous_id)
  have hYn : ∀ M, (Y M).Nonempty := by
    intro M
    obtain ⟨p, hp⟩ := hW (List.replicate (M + 1) true ++ (l ++ List.replicate (M + 1) true))
    obtain ⟨T, h1, h2, h3⟩ := Wd_orbit F hc hc0 seg _ _ _ hp
    obtain ⟨T', h1', h2', h3'⟩ := Wd_orbit F hc hc0 seg _ _ _ h2
    obtain ⟨T'', h1'', -, h3''⟩ := Wd_orbit F hc hc0 seg [] _ _ (by rw [List.append_nil]; exact h2')
    simp only [List.length_replicate] at h1 h1''
    push_cast at h1 h1''
    have hT' : 0 ≤ T' := le_trans (by positivity) h1'
    have hall : ∀ t, -(c * (M + 1)) ≤ t → t < c * (M + 1) → Φ t (Φ T p) ∈ N := by
      intro t ht1 ht2
      by_cases h4 : t < 0
      · rw [← F.add]; exact h3 _ ⟨by linarith, by linarith⟩
      · by_cases h5 : t < T'
        · exact h3' t ⟨by linarith, h5⟩
        · have := h3'' (t - T') ⟨by linarith, by linarith⟩
          rwa [← F.add, sub_add_cancel] at this
    refine ⟨Φ T p, ⟨?_, ?_⟩, ?_⟩
    · have : ∀ (l l' : List Bool) q, q ∈ Wd Φ S τ (l ++ l') → q ∈ Wd Φ S τ l := by
        intro l
        induction l with
        | nil => intros; exact mem_univ _
        | cons a l ih => intro l' q hq; exact ⟨hq.1, ih l' _ hq.2⟩
      exact this _ _ _ h2
    · simpa [F.zero] using hall 0 (by have : 0 < c * (M + 1) := by positivity
                                      linarith) (by positivity)
    · intro t ht
      exact hall t (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Y
    (fun M v hv => ⟨hv.1, fun t ht => hv.2 t ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩⟩)
    hYn (hN.of_isClosed_subset (hYc 0) (fun v hv => hv.1.2)) hYc
  rw [mem_iInter] at hv
  refine ⟨v, (hv 0).1.1, fun t => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (|t| / c)
  rw [div_lt_iff₀ hc0] at hM
  exact (hv M).2 t (by rw [mem_Ioo, ← abs_lt]; linarith)

theorem ent_pos (F : Flw Φ) (hN : IsCompact N) (hS : ∀ a, IsCompact (S a))
    (disj : Disjoint (S true) (S false))
    (hτ : ∀ a, ContinuousOn (τ a) (S a)) (hp : ∀ a, ∀ p ∈ S a, 0 < τ a p)
    (seg : ∀ a, ∀ p ∈ S a, ∀ t ∈ Icc 0 (τ a p), Φ t p ∈ N)
    {h : X → ℝ} (h0 : ∀ a, ∀ p ∈ S a, h p = 0)
    {η : ℝ} (hη : 0 < η) (tr : ∀ a, ∀ p ∈ S a, ∀ t, |t| ≤ η → h (Φ t p) = 0 → t = 0)
    (hW : ∀ l, (Wd Φ S τ l).Nonempty) : 0 < coverEntropy (Φ 1) (Kinv Φ N) := by
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ a, ∀ p ∈ S a, c ≤ τ a p := by
    choose e he h1 using fun a => cpt_pos (hS a) (hτ a) (hp a)
    exact ⟨min (e true) (e false), by simp [he], fun a p hq => le_trans (by cases a <;> simp) (h1 a p hq)⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, ∀ a, ∀ p ∈ S a, τ a p ≤ T1 := by
    choose C hC using fun a => ((hS a).image_of_continuousOn (hτ a)).bddAbove
    refine ⟨max (C true) (C false), fun a p hq => le_trans (hC a (mem_image_of_mem _ hq)) ?_⟩
    cases a <;> simp
  obtain ⟨L, hT1L⟩ := exists_nat_gt T1
  have hL : ∀ a, ∀ p ∈ S a, τ a p < L := fun a p hq => (hT1 a p hq).trans_lt hT1L
  have hL0 : L ≠ 0 := by
    rintro rfl
    obtain ⟨p, hq⟩ := hW [true]
    have := hL true p hq.1
    have := hp true p hq.1
    simp at *
    linarith
  obtain ⟨ε, hε, h1⟩ := sep_one F hS disj hτ h0 hη tr
  obtain ⟨δ, hδ, h2⟩ := close_all F hN hε
  choose v hv hvK using word_full F hN hS hτ hc hc0 seg hW
  let U : SetRel X X := {z | dist z.1 z.2 < δ / 2}
  have hU : U ∈ uniformity X := Metric.dist_mem_uniformity (half_pos hδ)
  have hcard : ∀ n, n ≠ 0 → ((2 ^ n : ℕ) : ℕ∞) ≤ netMaxcard (Φ 1) (Kinv Φ N) U (L * n) := by
    intro n hn
    let f : (Fin n → Bool) → X := fun w => v (List.ofFn w)
    have hf : ∀ w w', (∀ j < L * n, dist (Φ j (f w)) (Φ j (f w')) < δ) → w = w' := by
      intro w w' hd
      have := sep_word F h1 hT1 hp (List.ofFn w) (List.ofFn w') (by simp) _ (hv _) _ (hv _) 0
        (by simpa using hη.le) (by
          intro t ht0 ht
          have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          have h3 : t < L * n := by
            rw [List.length_ofFn] at ht
            nlinarith
          have h4 := hd ⌊t⌋₊ (by rw [Nat.floor_lt ht0]; exact_mod_cast h3)
          have := h2 _ (hvK _ _) _ (hvK _ _) h4 (t - ⌊t⌋₊)
            ⟨by linarith [Nat.floor_le ht0], by linarith [Nat.lt_floor_add_one t]⟩
          rw [← F.add, ← F.add, sub_add_cancel] at this
          simpa using this)
      exact List.ofFn_injective this
    have hinj : Function.Injective f := fun w w' he => hf w w' (by intro j _; rw [he]; simpa using hδ)
    have hnet : IsDynNetIn (Φ 1) (Kinv Φ N) U (L * n) (Finset.univ.map ⟨f, hinj⟩ : Finset X) := by
      refine ⟨by intro x hx; simp only [Finset.coe_map, Function.Embedding.coeFn_mk,
          Finset.coe_univ, image_univ, mem_range] at hx; obtain ⟨w, rfl⟩ := hx; exact hvK _, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, image_univ,
        mem_range] at hx hy
      obtain ⟨w, rfl⟩ := hx
      obtain ⟨w', rfl⟩ := hy
      refine Set.disjoint_left.2 fun z hz hz' => hxy ?_
      rw [hf w w' ?_]
      intro j hj
      have h3 := (mem_ball_dynEntourage.1 hz) j hj
      have h4 := (mem_ball_dynEntourage.1 hz') j hj
      rw [F.iter, F.iter] at h3 h4
      have h3' : dist (Φ j (f w)) (Φ j z) < δ / 2 := h3
      have h4' : dist (Φ j (f w')) (Φ j z) < δ / 2 := h4
      calc _ ≤ _ := dist_triangle_right _ _ (Φ j z)
        _ < δ := by linarith
    have := hnet.card_le_netMaxcard
    simpa using this
  refine lt_of_lt_of_le ?_ (netEntropyEntourage_le_coverEntropy _ _ hU)
  have hm : Monotone fun n : ℕ => ((netMaxcard (Φ 1) (Kinv Φ N) U n : ℕ∞) : ENNReal) := fun a b hab =>
    ENat.toENNReal_le.2 (netMaxcard_monotone_time _ _ _ hab)
  have h5 := hm.expGrowthSup_comp_mul hL0
  have h6 : ExpGrowth.expGrowthSup (fun n => (2 : ENNReal) ^ n) ≤
      ExpGrowth.expGrowthSup fun n => ((netMaxcard (Φ 1) (Kinv Φ N) U (L * n) : ℕ∞) : ENNReal) := by
    refine ExpGrowth.expGrowthSup_eventually_monotone ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have := ENat.toENNReal_le.2 (hcard n hn)
    simpa using this
  rw [ExpGrowth.expGrowthSup_pow, h5] at h6
  have h7 : 0 < ENNReal.log 2 := by
    rw [ENNReal.zero_lt_log_iff]; norm_num
  by_contra hb
  have h8 := EReal.mul_nonpos_iff.2 (Or.inl ⟨(by positivity : (0 : EReal) ≤ (L : EReal)), not_lt.1 hb⟩)
  exact absurd (h7.trans_le h6) (not_lt.2 h8)
end
end Chem

namespace Chem
open Set Filter Topology Dynamics

section
variable {X : Type*} [MetricSpace X] {Φ : ℝ → X → X}

/-- a path in the square `[-1,1]²` joining the left and right sides -/
structure Crs (a b : ℝ) (γ : ℝ → ℝ × ℝ) : Prop where
  le : a ≤ b
  cont : ContinuousOn γ (Icc a b)
  one : ∀ t ∈ Icc a b, |(γ t).1| ≤ 1
  two : ∀ t ∈ Icc a b, |(γ t).2| ≤ 1
  ends : ((γ a).1 = -1 ∧ (γ b).1 = 1) ∨ ((γ a).1 = 1 ∧ (γ b).1 = -1)

/-- the flow carries (part of) every crossing path of box `P` to a crossing path of box `Q` -/
def Link (Φ : ℝ → X → X) (P Q : ℝ × ℝ → X) (S : Set X) (τ : X → ℝ) : Prop :=
  ∀ a b γ, Crs a b γ → ∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
    ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t)

/-- a compact piece of section with a return time -/
structure Pc (Φ : ℝ → X → X) (N : Set X) (h : X → ℝ) (η : ℝ) (S : Set X) (τ : X → ℝ) : Prop where
  cpt : IsCompact S
  cont : ContinuousOn τ S
  pos : ∀ p ∈ S, 0 < τ p
  seg : ∀ p ∈ S, ∀ t ∈ Icc 0 (τ p), Φ t p ∈ N
  h0 : ∀ p ∈ S, h p = 0
  tr : ∀ p ∈ S, ∀ t, |t| ≤ η → h (Φ t p) = 0 → t = 0

def cS (Φ : ℝ → X → X) (S S' : Set X) (τ : X → ℝ) : Set X := {p | p ∈ S ∧ Φ (τ p) p ∈ S'}
def cT (Φ : ℝ → X → X) (τ τ' : X → ℝ) : X → ℝ := fun p => τ' (Φ (τ p) p) + τ p

variable {N : Set X} {h : X → ℝ} {η : ℝ} {S S' : Set X} {τ τ' : X → ℝ} {P Q R : ℝ × ℝ → X}

lemma Pc.comp (F : Flw Φ) (A : Pc Φ N h η S τ) (B : Pc Φ N h η S' τ') :
    Pc Φ N h η (cS Φ S S' τ) (cT Φ τ τ') where
  cpt := A.cpt.of_isClosed_subset ((F.contOn A.cont continuousOn_id).preimage_isClosed_of_isClosed
    A.cpt.isClosed B.cpt.isClosed) (fun _ hp => hp.1)
  cont := (B.cont.comp ((F.contOn A.cont continuousOn_id).mono fun _ hp => hp.1)
    (fun _ hp => hp.2)).add (A.cont.mono fun _ hp => hp.1)
  pos := fun p hp => add_pos (B.pos _ hp.2) (A.pos _ hp.1)
  seg := by
    intro p hp t ht
    by_cases h5 : t ≤ τ p
    · exact A.seg p hp.1 t ⟨ht.1, h5⟩
    · have := B.seg _ hp.2 (t - τ p) ⟨by linarith, by have := ht.2; unfold cT at this; linarith⟩
      rwa [← F.add, sub_add_cancel] at this
  h0 := fun p hp => A.h0 p hp.1
  tr := fun p hp => A.tr p hp.1

lemma Link.comp (F : Flw Φ) (A : Link Φ P Q S τ) (B : Link Φ Q R S' τ') :
    Link Φ P R (cS Φ S S' τ) (cT Φ τ τ') := by
  intro a b γ hγ
  obtain ⟨a1, b1, γ1, h1, h2, h3, h4⟩ := A a b γ hγ
  obtain ⟨a2, b2, γ2, k1, k2, k3, k4⟩ := B a1 b1 γ1 h3
  refine ⟨a2, b2, γ2, h1.trans k1, k2.trans h2, k3, fun t ht => ?_⟩
  obtain ⟨u1, u2⟩ := h4 t ⟨k1.trans ht.1, ht.2.trans k2⟩
  obtain ⟨v1, v2⟩ := k4 t ht
  refine ⟨⟨u1, by rw [u2]; exact v1⟩, ?_⟩
  unfold cT
  rw [F.add, u2, v2]

omit [MetricSpace X] in
lemma word_ne {S : Bool → Set X} {τ : Bool → X → ℝ} {P : Bool → ℝ × ℝ → X}
    (hl : ∀ a b, Link Φ (P a) (P b) (S a) (τ a)) :
    ∀ (l : List Bool) (c : Bool) (a b : ℝ) (γ : ℝ → ℝ × ℝ), Crs a b γ →
      ∃ t ∈ Icc a b, P c (γ t) ∈ Wd Φ S τ (c :: l)
  | [], c, a, b, γ, hγ => by
    obtain ⟨a1, b1, γ1, h1, h2, h3, h4⟩ := hl c c a b γ hγ
    exact ⟨a1, ⟨h1, h3.le.trans h2⟩, (h4 a1 ⟨le_rfl, h3.le⟩).1, mem_univ _⟩
  | d :: l, c, a, b, γ, hγ => by
    obtain ⟨a1, b1, γ1, h1, h2, h3, h4⟩ := hl c d a b γ hγ
    obtain ⟨t, ht, h5⟩ := word_ne hl l d a1 b1 γ1 h3
    exact ⟨t, ⟨h1.trans ht.1, ht.2.trans h2⟩, (h4 t ht).1, by rw [(h4 t ht).2]; exact h5⟩

theorem links_ent (F : Flw Φ) (hN : IsCompact N) (hη : 0 < η) {S : Bool → Set X}
    {τ : Bool → X → ℝ} {P : Bool → ℝ × ℝ → X} (hP : ∀ a, Pc Φ N h η (S a) (τ a))
    (disj : Disjoint (S true) (S false)) (hl : ∀ a b, Link Φ (P a) (P b) (S a) (τ a)) :
    0 < coverEntropy (Φ 1) (Kinv Φ N) := by
  refine ent_pos F hN (fun a => (hP a).cpt) disj (fun a => (hP a).cont) (fun a => (hP a).pos)
    (fun a => (hP a).seg) (fun a => (hP a).h0) hη (fun a => (hP a).tr) (fun l => ?_)
  have hc : Crs (-1) 1 (fun t => (t, 0)) :=
    ⟨by norm_num, by fun_prop, fun t ht => abs_le.2 ht, by simp, by simp⟩
  cases l with
  | nil => obtain ⟨t, _⟩ := word_ne hl [] true _ _ _ hc; exact ⟨P true (t, 0), mem_univ _⟩
  | cons c l => obtain ⟨t, _, h⟩ := word_ne hl l c _ _ _ hc; exact ⟨_, h⟩

lemma two_ent (F : Flw Φ) (hN : IsCompact N) (hη : 0 < η) {SA SB : Set X} {tA tB : X → ℝ}
    {A B : ℝ × ℝ → X} (hA : Pc Φ N h η SA tA) (hB : Pc Φ N h η SB tB) (disj : Disjoint SA SB)
    (l1 : Link Φ A A SA tA) (l2 : Link Φ A B SA tA) (l3 : Link Φ B A SB tB)
    (l4 : Link Φ B B SB tB) : 0 < coverEntropy (Φ 1) (Kinv Φ N) :=
  links_ent F hN hη (h := h) (S := fun a => cond a SA SB) (τ := fun a => cond a tA tB)
    (P := fun a => cond a A B) (fun a => by cases a <;> assumption) disj
    (fun a b => by cases a <;> cases b <;> assumption)

/-- the chain of boxes `A0 → A1 → {A0,B0}`, `B0 → B1 → B2 → B3 → {A0,B0}` -/
theorem chain_ent (F : Flw Φ) (hN : IsCompact N) (hη : 0 < η) {SA0 SA1 SB0 SB1 SB2 SB3 : Set X}
    {tA0 tA1 tB0 tB1 tB2 tB3 : X → ℝ} {A0 A1 B0 B1 B2 B3 : ℝ × ℝ → X}
    (pA0 : Pc Φ N h η SA0 tA0) (pA1 : Pc Φ N h η SA1 tA1) (pB0 : Pc Φ N h η SB0 tB0)
    (pB1 : Pc Φ N h η SB1 tB1) (pB2 : Pc Φ N h η SB2 tB2) (pB3 : Pc Φ N h η SB3 tB3)
    (disj : Disjoint SA0 SB0)
    (l1 : Link Φ A0 A1 SA0 tA0) (l2 : Link Φ A1 A0 SA1 tA1) (l3 : Link Φ A1 B0 SA1 tA1)
    (l4 : Link Φ B0 B1 SB0 tB0) (l5 : Link Φ B1 B2 SB1 tB1) (l6 : Link Φ B2 B3 SB2 tB2)
    (l7 : Link Φ B3 A0 SB3 tB3) (l8 : Link Φ B3 B0 SB3 tB3) :
    0 < coverEntropy (Φ 1) (Kinv Φ N) := by
  have qA := pA0.comp F pA1
  have qB := ((pB0.comp F pB1).comp F pB2).comp F pB3
  have m1 := l1.comp F l2
  have m2 := l1.comp F l3
  have m3 := (((l4.comp F l5).comp F l6).comp F l7)
  have m4 := (((l4.comp F l5).comp F l6).comp F l8)
  exact two_ent F hN hη qA qB ((disj.mono_left (fun p hp => hp.1)).mono_right
    (fun p hp => hp.1.1.1)) m1 m2 m3 m4

/-- a continuous map which stretches the square across the square gives a link -/
lemma link_of_map (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ContinuousOn f {s | |s.1| ≤ 1 ∧ |s.2| ≤ 1})
    (hS : ∀ s : ℝ × ℝ, |s.1| ≤ 1 → |s.2| ≤ 1 → P s ∈ S)
    (hm : ∀ s : ℝ × ℝ, |s.1| ≤ 1 → |s.2| ≤ 1 → |(f s).1| ≤ 1 →
      |(f s).2| ≤ 1 ∧ Φ (τ (P s)) (P s) = Q (f s))
    (he : (∀ y, |y| ≤ 1 → (f (-1, y)).1 ≤ -1 ∧ 1 ≤ (f (1, y)).1) ∨
      (∀ y, |y| ≤ 1 → (f (1, y)).1 ≤ -1 ∧ 1 ≤ (f (-1, y)).1)) :
    Link Φ P Q S τ := by
  -- a scalar path from ≤ -1 to ≥ 1 has a subinterval crossing exactly
  have key : ∀ (g : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn g (Icc a b) → g a ≤ -1 → 1 ≤ g b →
      ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ g a' = -1 ∧ g b' = 1 ∧ ∀ t ∈ Icc a' b', |g t| ≤ 1 := by
    intro g a b hab hg ha hb
    have hZ : IsCompact (Icc a b ∩ g ⁻¹' Ici 1) :=
      isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        inter_subset_left
    obtain ⟨b', ⟨hb1, hb2⟩, hb3⟩ := hZ.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
    have hg1 : ContinuousOn g (Icc a b') := hg.mono (Icc_subset_Icc_right hb1.2)
    have hZ' : IsCompact (Icc a b' ∩ g ⁻¹' Iic (-1)) :=
      isCompact_Icc.of_isClosed_subset (hg1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        inter_subset_left
    obtain ⟨a', ⟨ha1, ha2⟩, ha3⟩ := hZ'.exists_isGreatest ⟨a, ⟨le_rfl, hb1.1⟩, ha⟩
    simp only [mem_preimage, mem_Ici, mem_Iic] at hb2 ha2
    have hg2 : ContinuousOn g (Icc a' b') := hg1.mono (Icc_subset_Icc_left ha1.1)
    have e1 : g b' = 1 := by
      refine le_antisymm ?_ hb2
      by_contra hlt
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc ha1.2 hg2 ⟨by linarith, (not_le.1 hlt).le⟩
      have := hb3 ⟨⟨ha1.1.trans ht.1, ht.2.trans hb1.2⟩, ht1.ge⟩
      have : t = b' := le_antisymm ht.2 this
      subst this; linarith
    have e2 : g a' = -1 := by
      refine le_antisymm ha2 ?_
      by_contra hlt
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc ha1.2 hg2 ⟨(not_le.1 hlt).le, by linarith⟩
      have := ha3 ⟨⟨ha1.1.trans ht.1, ht.2⟩, ht1.le⟩
      have : t = a' := le_antisymm this ht.1
      subst this; linarith
    refine ⟨a', b', ha1.1, ha1.2, hb1.2, e2, e1, fun t ht => abs_le.2 ⟨?_, ?_⟩⟩
    · by_contra hlt
      have := ha3 ⟨⟨ha1.1.trans ht.1, ht.2⟩, (not_le.1 hlt).le⟩
      have : t = a' := le_antisymm this ht.1
      subst this; linarith
    · by_contra hlt
      have := hb3 ⟨⟨ha1.1.trans ht.1, ht.2.trans hb1.2⟩, (not_le.1 hlt).le⟩
      have : t = b' := le_antisymm ht.2 this
      subst this; linarith
  intro a b γ hγ
  have hc : ContinuousOn (fun t => f (γ t)) (Icc a b) :=
    hf.comp hγ.cont fun t ht => ⟨hγ.one t ht, hγ.two t ht⟩
  have hc1 : ContinuousOn (fun t => (f (γ t)).1) (Icc a b) := continuous_fst.comp_continuousOn hc
  have ma : a ∈ Icc a b := ⟨le_rfl, hγ.le⟩
  have mb : b ∈ Icc a b := ⟨hγ.le, le_rfl⟩
  have hea : γ a = ((γ a).1, (γ a).2) := rfl
  have heb : γ b = ((γ b).1, (γ b).2) := rfl
  have fin : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → (∀ t ∈ Icc a' b', |(f (γ t)).1| ≤ 1) →
      (((f (γ a')).1 = -1 ∧ (f (γ b')).1 = 1) ∨ ((f (γ a')).1 = 1 ∧ (f (γ b')).1 = -1)) →
      ∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
        ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t) := by
    intro a' b' h1 h2 h3 h4 h5
    have sub : ∀ t ∈ Icc a' b', t ∈ Icc a b := fun t ht => ⟨h1.trans ht.1, ht.2.trans h3⟩
    refine ⟨a', b', fun t => f (γ t), h1, h3, ⟨h2, hc.mono sub, h4, fun t ht => ?_, h5⟩, fun t ht => ⟨?_, ?_⟩⟩
    · exact (hm _ (hγ.one t (sub t ht)) (hγ.two t (sub t ht)) (h4 t ht)).1
    · exact hS _ (hγ.one t (sub t ht)) (hγ.two t (sub t ht))
    · exact (hm _ (hγ.one t (sub t ht)) (hγ.two t (sub t ht)) (h4 t ht)).2
  have up : (f (γ a)).1 ≤ -1 → 1 ≤ (f (γ b)).1 → (∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
        ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t)) := fun u v => by
    obtain ⟨a', b', h1, h2, h3, h4, h5, h6⟩ := key _ a b hγ.le hc1 u v
    exact fin a' b' h1 h2 h3 h6 (Or.inl ⟨h4, h5⟩)
  have dn : 1 ≤ (f (γ a)).1 → (f (γ b)).1 ≤ -1 → (∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
        ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t)) := fun u v => by
    obtain ⟨a', b', h1, h2, h3, h4, h5, h6⟩ := key (fun t => -(f (γ t)).1) a b hγ.le hc1.neg
      (by linarith) (by linarith)
    exact fin a' b' h1 h2 h3 (fun t ht => by simpa using h6 t ht)
      (Or.inr ⟨by linarith, by linarith⟩)
  rcases hγ.ends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at hea <;> rw [e2] at heb <;>
    rcases he with he | he
  · exact up (by rw [hea]; exact (he _ (hγ.two a ma)).1) (by rw [heb]; exact (he _ (hγ.two b mb)).2)
  · exact dn (by rw [hea]; exact (he _ (hγ.two a ma)).2) (by rw [heb]; exact (he _ (hγ.two b mb)).1)
  · exact dn (by rw [hea]; exact (he _ (hγ.two a ma)).2) (by rw [heb]; exact (he _ (hγ.two b mb)).1)
  · exact up (by rw [hea]; exact (he _ (hγ.two a ma)).1) (by rw [heb]; exact (he _ (hγ.two b mb)).2)
end
end Chem

namespace Chem
open Set Filter Topology Metric
open scoped NNReal

theorem flow_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {K C : ℝ≥0} (hK : LipschitzWith K V) (hC : ∀ v, ‖V v‖ ≤ C) :
    ∃ Φ : ℝ → E → E, Flw Φ ∧ ∀ v t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t := by
  have hloc : ∀ (v : E) (n : ℕ), ∃ α : ℝ → E, α 0 = v ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) (n + 1), HasDerivAt α (V (α t)) t := by
    intro v n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    let t0 : Icc (-((n : ℝ) + 1)) (n + 1) := ⟨0, by constructor <;> linarith⟩
    have hP : IsPicardLindelof (fun _ => V) t0 v (C * (n + 1)) 0 C K :=
      IsPicardLindelof.of_time_independent (fun x _ => hC x) hK.lipschitzOnWith (by simp [t0])
    obtain ⟨α, h1, h2⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h1, fun t ht => (h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hd using hloc
  have agree : ∀ v n m, n ≤ m → EqOn (α v n) (α v m) (Ioo (-((n : ℝ) + 1)) (n + 1)) := by
    intro v n m hnm
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith) (by constructor <;> linarith)
      (fun t ht => ⟨hd v n t ht, mem_univ _⟩)
      (fun t ht => ⟨hd v m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) (by rw [h0, h0])
  let Φ : ℝ → E → E := fun t v => α v ⌈|t|⌉₊ t
  have hΦ : ∀ v (n : ℕ), EqOn (fun t => Φ t v) (α v n) (Ioo (-((n : ℝ) + 1)) (n + 1)) := by
    intro v n t ht
    have h1 : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
    rcases le_total ⌈|t|⌉₊ n with h | h
    · exact agree v _ _ h (abs_lt.1 h1)
    · exact (agree v _ _ h ht).symm
  have hder : ∀ v t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t := by
    intro v t
    have h1 : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
    have ht := abs_lt.1 h1
    have h2 := hd v _ t ht
    exact h2.congr_of_eventuallyEq ((hΦ v _).eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2))
  have hz : ∀ v, Φ 0 v = v := fun v => h0 v _
  have huniq : ∀ (f g : ℝ → E), (∀ t, HasDerivAt f (V (f t)) t) → (∀ t, HasDerivAt g (V (g t)) t) →
      f 0 = g 0 → f = g := fun f g hf hg h =>
    ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ => hK.lipschitzOnWith) (fun t => ⟨hf t, mem_univ _⟩) (fun t => ⟨hg t, mem_univ _⟩) h
  have hadd : ∀ s t v, Φ (s + t) v = Φ s (Φ t v) := by
    intro s t v
    have := huniq (fun s => Φ (s + t) v) (fun s => Φ s (Φ t v)) (fun s => by
      simpa using (hder v (s + t)).comp_add_const s t) (hder _) (by simp [hz])
    exact congrFun this s
  have hcd : ∀ v, Continuous fun t => Φ t v := fun v =>
    continuous_iff_continuousAt.2 fun t => (hder v t).continuousAt
  have hpos : ∀ v w t, 0 ≤ t → dist (Φ t v) (Φ t w) ≤ dist v w * Real.exp (K * t) := by
    intro v w t ht
    have := dist_le_of_trajectories_ODE (v := fun _ => V) (K := K) (a := 0) (b := t) (δ := dist v w)
      (fun _ => hK) (hcd v).continuousOn (fun t _ => (hder v t).hasDerivWithinAt)
      (hcd w).continuousOn (fun t _ => (hder w t).hasDerivWithinAt) (by simp [hz]) t ⟨ht, le_rfl⟩
    simpa using this
  have hneg : ∀ v w t, 0 ≤ t → dist (Φ (-t) v) (Φ (-t) w) ≤ dist v w * Real.exp (K * t) := by
    intro v w t ht
    have hr : ∀ v t, HasDerivAt (fun τ => Φ (-τ) v) (-V (Φ (-t) v)) t := fun v t => by
      have := (hder v (-t)).scomp t (hasDerivAt_neg t)
      rw [neg_one_smul] at this
      exact this
    have := dist_le_of_trajectories_ODE (v := fun _ x => -V x) (K := K) (a := 0) (b := t)
      (δ := dist v w) (f := fun t => Φ (-t) v) (g := fun t => Φ (-t) w)
      (fun _ => hK.neg) ((hcd v).comp continuous_neg).continuousOn
      (fun t _ => (hr v t).hasDerivWithinAt)
      ((hcd w).comp continuous_neg).continuousOn (fun t _ => (hr w t).hasDerivWithinAt)
      (by simp [hz]) t ⟨ht, le_rfl⟩
    simpa using this
  have hall : ∀ v w t, dist (Φ t v) (Φ t w) ≤ dist v w * Real.exp (K * |t|) := by
    intro v w t
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; exact hpos v w t h
    · rw [abs_of_nonpos h]; simpa using hneg v w (-t) (by linarith)
  refine ⟨Φ, ⟨?_, hz, hadd⟩, hder⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t, v⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ × E => dist p.2 v * Real.exp (K * |p.1|) + dist (Φ p.1 v) (Φ t v))
      (𝓝 (t, v)) (𝓝 0) := by
    have : Continuous fun p : ℝ × E =>
        dist p.2 v * Real.exp (K * |p.1|) + dist (Φ p.1 v) (Φ t v) :=
      ((continuous_snd.dist continuous_const).mul (by fun_prop)).add
        (((hcd v).comp continuous_fst).dist continuous_const)
    simpa using this.tendsto (t, v)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun p => (dist_triangle _ (Φ p.1 v) _).trans (by gcongr; exact hall _ _ _)) h1

/-- a scalar function whose derivative is nonnegative whenever it is nonpositive stays nonnegative -/
lemma stay_nonneg {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (h0 : 0 ≤ g 0)
    (h : ∀ t, g t ≤ 0 → 0 ≤ g' t) : ∀ t, 0 ≤ t → 0 ≤ g t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hZ : IsCompact (Icc 0 t ∩ g ⁻¹' Ici 0) := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := hZ.exists_isGreatest ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hm : MonotoneOn g (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) hc.continuousOn
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hg x).deriv]
    refine h x (le_of_lt (not_le.1 fun hx0 => ?_))
    exact absurd (hs3 ⟨⟨hs1.1.trans hx.1.le, hx.2.le⟩, hx0⟩) (not_le.2 hx.1)
  have := hm ⟨le_rfl, hs1.2⟩ ⟨hs1.2, le_rfl⟩ hs1.2
  simp only [mem_preimage, mem_Ici] at hs2
  linarith

lemma right_pos {φ : ℝ → ℝ} {d x : ℝ} (hφ : HasDerivAt φ d x) (h0 : 0 ≤ φ x) (h : φ x = 0 → 0 < d) :
    ∀ᶠ t in 𝓝[>] x, 0 ≤ φ t := by
  rcases h0.eq_or_lt with h1 | h1
  · have hd := h h1.symm
    have h2 := hasDerivAt_iff_tendsto_slope.1 hφ
    have h3 : ∀ᶠ t in 𝓝[≠] x, 0 < slope φ x t := h2.eventually (lt_mem_nhds hd)
    have h4 := h3.filter_mono (nhdsWithin_mono x (fun t (ht : x < t) => ht.ne'))
    filter_upwards [h4, self_mem_nhdsWithin] with t ht hxt
    rw [slope_def_field, ← h1, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 hxt)] at ht
    exact ht.le
  · exact ((hφ.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds).mono
      fun t ht => le_of_lt ht

end Chem

namespace Chem
open Set Filter Topology Metric
open scoped NNReal

/-- integer coefficients of one quadratic equation -/
structure Row where
  c0 : ℤ
  cx : ℤ
  cy : ℤ
  cz : ℤ
  cxx : ℤ
  cxy : ℤ
  cxz : ℤ
  cyy : ℤ
  cyz : ℤ
  czz : ℤ

def Row.sz (r : Row) : ℕ := r.c0.natAbs + r.cx.natAbs + r.cy.natAbs + r.cz.natAbs + r.cxx.natAbs +
  r.cxy.natAbs + r.cxz.natAbs + r.cyy.natAbs + r.cyz.natAbs + r.czz.natAbs

/-- value of the equation -/
noncomputable def Row.ev (r : Row) (x y z : ℝ) : ℝ := r.c0 + r.cx * x + r.cy * y + r.cz * z +
  r.cxx * (x * x) + r.cxy * (x * y) + r.cxz * (x * z) + r.cyy * (y * y) + r.cyz * (y * z) + r.czz * (z * z)

/-- a quadratic field with common denominator `d` -/
structure Fd where
  d : ℕ
  f0 : Row
  f1 : Row
  f2 : Row

def Fd.row (F : Fd) : Fin 3 → Row := ![F.f0, F.f1, F.f2]

/-- size bounds and the chemical sign condition -/
def Fd.ok (F : Fd) : Bool :=
  decide (0 < F.d) && decide (F.f0.sz ≤ 2 * F.d) && decide (F.f1.sz ≤ 2 * F.d) && decide (F.f2.sz ≤ 2 * F.d) &&
  (decide (0 ≤ F.f0.c0) && decide (0 ≤ F.f0.cy) && decide (0 ≤ F.f0.cz) && decide (0 ≤ F.f0.cyy) &&
    decide (0 ≤ F.f0.cyz) && decide (0 ≤ F.f0.czz)) &&
  (decide (0 ≤ F.f1.c0) && decide (0 ≤ F.f1.cx) && decide (0 ≤ F.f1.cz) && decide (0 ≤ F.f1.cxx) &&
    decide (0 ≤ F.f1.cxz) && decide (0 ≤ F.f1.czz)) &&
  (decide (0 ≤ F.f2.c0) && decide (0 ≤ F.f2.cx) && decide (0 ≤ F.f2.cy) && decide (0 ≤ F.f2.cxx) &&
    decide (0 ≤ F.f2.cxy) && decide (0 ≤ F.f2.cyy))

/-- the polynomial field -/
noncomputable def pf (F : Fd) (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (F.row i).ev (v 0) (v 1) (v 2) / F.d

noncomputable def cl (x : ℝ) : ℝ := max 0 (min 16 x)

lemma cl_nonneg (x : ℝ) : 0 ≤ cl x := le_max_left _ _
lemma cl_le (x : ℝ) : cl x ≤ 16 := max_le (by norm_num) (min_le_left _ _)
lemma cl_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 16) : cl x = x := by
  rw [cl, min_eq_right h1, max_eq_right h0]
lemma cl_zero {x : ℝ} (h0 : x ≤ 0) : cl x = 0 := by
  rw [cl, min_eq_right (by linarith), max_eq_left h0]
lemma cl_lip (x y : ℝ) : |cl x - cl y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- the cut-off field -/
noncomputable def cfld (F : Fd) (v : Fin 3 → ℝ) : Fin 3 → ℝ := pf F fun i => cl (v i)

lemma cast_sz (r : Row) : (r.sz : ℝ) = |(r.c0 : ℝ)| + |(r.cx : ℝ)| + |(r.cy : ℝ)| + |(r.cz : ℝ)| +
    |(r.cxx : ℝ)| + |(r.cxy : ℝ)| + |(r.cxz : ℝ)| + |(r.cyy : ℝ)| + |(r.cyz : ℝ)| + |(r.czz : ℝ)| := by
  have h : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := fun n => by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  unfold Row.sz
  push_cast
  simp only [h]

lemma tm_le {c t B : ℝ} (h : |t| ≤ B) : -(|c| * B) ≤ c * t ∧ c * t ≤ |c| * B := by
  rw [← abs_le, abs_mul]; gcongr

lemma row_bdd (r : Row) {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 16) (hy : 0 ≤ y ∧ y ≤ 16) (hz : 0 ≤ z ∧ z ≤ 16) :
    |r.ev x y z| ≤ r.sz * 256 := by
  have p : ∀ {a b : ℝ}, 0 ≤ a ∧ a ≤ 16 → 0 ≤ b ∧ b ≤ 16 → |a * b| ≤ 256 := by
    rintro a b ⟨a0, a1⟩ ⟨b0, b1⟩
    rw [abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
    calc a * b ≤ 16 * 16 := by gcongr
      _ = 256 := by norm_num
  have q : ∀ {a : ℝ}, 0 ≤ a ∧ a ≤ 16 → |a| ≤ 256 := fun h => abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have t0 := tm_le (c := r.c0) (t := 1) (B := 256) (by norm_num)
  have t1 := tm_le (c := r.cx) (q hx)
  have t2 := tm_le (c := r.cy) (q hy)
  have t3 := tm_le (c := r.cz) (q hz)
  have t4 := tm_le (c := r.cxx) (p hx hx)
  have t5 := tm_le (c := r.cxy) (p hx hy)
  have t6 := tm_le (c := r.cxz) (p hx hz)
  have t7 := tm_le (c := r.cyy) (p hy hy)
  have t8 := tm_le (c := r.cyz) (p hy hz)
  have t9 := tm_le (c := r.czz) (p hz hz)
  rw [cast_sz, Row.ev, abs_le]
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
    t7.1, t7.2, t8.1, t8.2, t9.1, t9.2]

lemma row_lip (r : Row) {x y z x' y' z' D : ℝ} (hx : 0 ≤ x ∧ x ≤ 16) (hy : 0 ≤ y ∧ y ≤ 16) (hz : 0 ≤ z ∧ z ≤ 16)
    (hx' : 0 ≤ x' ∧ x' ≤ 16) (hy' : 0 ≤ y' ∧ y' ≤ 16) (hz' : 0 ≤ z' ∧ z' ≤ 16)
    (dx : |x - x'| ≤ D) (dy : |y - y'| ≤ D) (dz : |z - z'| ≤ D) :
    |r.ev x y z - r.ev x' y' z'| ≤ r.sz * (32 * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans dx
  have p : ∀ {a b a' b' : ℝ}, 0 ≤ a ∧ a ≤ 16 → 0 ≤ b' ∧ b' ≤ 16 → |a - a'| ≤ D → |b - b'| ≤ D →
      |a * b - a' * b'| ≤ 32 * D := by
    rintro a b a' b' ⟨a0, a1⟩ ⟨b0, b1⟩ h1 h2
    rw [show a * b - a' * b' = a * (b - b') + b' * (a - a') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
    calc a * |b - b'| + b' * |a - a'| ≤ 16 * D + 16 * D := by gcongr
      _ = 32 * D := by ring
  have q : ∀ {a a' : ℝ}, |a - a'| ≤ D → |a - a'| ≤ 32 * D := fun h => h.trans (by linarith)
  have t0 : 0 ≤ |(r.c0 : ℝ)| * (32 * D) := by positivity
  have t1 := tm_le (c := r.cx) (q dx)
  have t2 := tm_le (c := r.cy) (q dy)
  have t3 := tm_le (c := r.cz) (q dz)
  have t4 := tm_le (c := r.cxx) (p hx hx' dx dx)
  have t5 := tm_le (c := r.cxy) (p hx hy' dx dy)
  have t6 := tm_le (c := r.cxz) (p hx hz' dx dz)
  have t7 := tm_le (c := r.cyy) (p hy hy' dy dy)
  have t8 := tm_le (c := r.cyz) (p hy hz' dy dz)
  have t9 := tm_le (c := r.czz) (p hz hz' dz dz)
  rw [cast_sz, Row.ev, Row.ev, abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
    t7.1, t7.2, t8.1, t8.2, t9.1, t9.2]

structure FdOk (F : Fd) : Prop where
  d : 0 < (F.d : ℝ)
  s : ∀ i, ((F.row i).sz : ℝ) ≤ 2 * F.d
  s0 : (0 ≤ F.f0.c0 ∧ 0 ≤ F.f0.cy ∧ 0 ≤ F.f0.cz ∧ 0 ≤ F.f0.cyy ∧ 0 ≤ F.f0.cyz ∧ 0 ≤ F.f0.czz)
  s1 : (0 ≤ F.f1.c0 ∧ 0 ≤ F.f1.cx ∧ 0 ≤ F.f1.cz ∧ 0 ≤ F.f1.cxx ∧ 0 ≤ F.f1.cxz ∧ 0 ≤ F.f1.czz)
  s2 : (0 ≤ F.f2.c0 ∧ 0 ≤ F.f2.cx ∧ 0 ≤ F.f2.cy ∧ 0 ≤ F.f2.cxx ∧ 0 ≤ F.f2.cxy ∧ 0 ≤ F.f2.cyy)

lemma Fd.ok_spec {F : Fd} (h : F.ok = true) : FdOk F := by
  simp only [Fd.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨by exact_mod_cast h1, fun i => ?_, by tauto, by tauto, by tauto⟩
  fin_cases i
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

variable {F : Fd}

lemma cfld_lip (hF : FdOk F) : LipschitzWith 64 (cfld F) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have hc : ∀ i, |cl (v i) - cl (w i)| ≤ dist v w := fun i =>
    (cl_lip _ _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist v w i)
  have b : ∀ x, 0 ≤ cl x ∧ cl x ≤ 16 := fun x => ⟨cl_nonneg x, cl_le x⟩
  have hD : (0 : ℝ) ≤ dist v w := dist_nonneg
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h1 := row_lip (F.row i) (b (v 0)) (b (v 1)) (b (v 2)) (b (w 0)) (b (w 1)) (b (w 2)) (hc 0) (hc 1) (hc 2)
  rw [Real.dist_eq]
  simp only [cfld, pf]
  rw [← sub_div, abs_div, abs_of_pos hF.d, div_le_iff₀ hF.d]
  refine h1.trans ?_
  have := hF.s i
  calc ((F.row i).sz : ℝ) * (32 * dist v w) ≤ 2 * F.d * (32 * dist v w) := by gcongr
    _ = _ := by push_cast; ring

lemma cfld_bdd (hF : FdOk F) (v : Fin 3 → ℝ) : ‖cfld F v‖ ≤ (512 : ℝ≥0) := by
  have b : ∀ x, 0 ≤ cl x ∧ cl x ≤ 16 := fun x => ⟨cl_nonneg x, cl_le x⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 := row_bdd (F.row i) (b (v 0)) (b (v 1)) (b (v 2))
  rw [Real.norm_eq_abs]
  simp only [cfld, pf]
  rw [abs_div, abs_of_pos hF.d, div_le_iff₀ hF.d]
  refine h1.trans ?_
  have := hF.s i
  push_cast
  linarith

/-- data of the global flow of the cut-off field -/
structure CF (F : Fd) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop where
  o : FdOk F
  der : ∀ v t, HasDerivAt (fun τ => Φ τ v) (cfld F (Φ t v)) t
  F : Flw Φ

lemma exists_CF (hF : FdOk F) : ∃ Φ, CF F Φ := by
  obtain ⟨Φ, h1, h2⟩ := flow_exists (cfld_lip hF) (cfld_bdd hF)
  exact ⟨Φ, hF, h2, h1⟩

def Box : Set (Fin 3 → ℝ) := Icc 0 (fun _ => 16)

lemma mem_Box {v : Fin 3 → ℝ} : v ∈ Box ↔ ∀ i, 0 ≤ v i ∧ v i ≤ 16 := by
  simp [Box, Pi.le_def, forall_and]

lemma cfld_eq {v : Fin 3 → ℝ} (h : v ∈ Box) : cfld F v = pf F v := by
  rw [mem_Box] at h
  rw [cfld]
  congr 1
  funext i
  exact cl_eq (h i).1 (h i).2

lemma CF.comp {Φ} (C : CF F Φ) (v : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun τ => Φ τ v i) (cfld F (Φ t v) i) t := hasDerivAt_pi.1 (C.der v t) i

lemma CF.nonneg {Φ} (C : CF F Φ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin 3) :
    ∀ t, 0 ≤ t → 0 ≤ Φ t v i := by
  refine stay_nonneg (fun t => C.comp v t i) (by rw [C.F.zero]; exact hv i) fun t ht => ?_
  have a0 := cl_nonneg (Φ t v 0)
  have a1 := cl_nonneg (Φ t v 1)
  have a2 := cl_nonneg (Φ t v 2)
  have h3 := cl_zero ht
  have hd := C.o.d
  simp only [cfld, pf]
  refine div_nonneg ?_ hd.le
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := C.o.s0
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := C.o.s1
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := C.o.s2
  have c : ∀ {n : ℤ}, 0 ≤ n → (0 : ℝ) ≤ n := fun h => by exact_mod_cast h
  fin_cases i
  · have h4 : cl (Φ t v 0) = 0 := h3
    have := c s1; have := c s2; have := c s3; have := c s4; have := c s5; have := c s6
    show 0 ≤ F.f0.ev (cl (Φ t v 0)) (cl (Φ t v 1)) (cl (Φ t v 2))
    simp only [Row.ev, h4, mul_zero, zero_mul, add_zero]
    positivity
  · have h4 : cl (Φ t v 1) = 0 := h3
    have := c u1; have := c u2; have := c u3; have := c u4; have := c u5; have := c u6
    show 0 ≤ F.f1.ev (cl (Φ t v 0)) (cl (Φ t v 1)) (cl (Φ t v 2))
    simp only [Row.ev, h4, mul_zero, zero_mul, add_zero]
    positivity
  · have h4 : cl (Φ t v 2) = 0 := h3
    have := c w1; have := c w2; have := c w3; have := c w4; have := c w5; have := c w6
    show 0 ≤ F.f2.ev (cl (Φ t v 0)) (cl (Φ t v 1)) (cl (Φ t v 2))
    simp only [Row.ev, h4, mul_zero, zero_mul, add_zero]
    positivity

lemma CF.move {Φ} (C : CF F Φ) (v : Fin 3 → ℝ) (s t : ℝ) (i : Fin 3) :
    |Φ t v i - Φ s v i| ≤ 512 * |t - s| := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => Φ τ v i) (C := 512) (fun x _ => (C.comp v x i).hasDerivWithinAt)
    (fun x _ => (norm_le_pi_norm _ i).trans (by simpa using cfld_bdd C.o (Φ x v))) (mem_univ s) (mem_univ t)
  simpa [Real.norm_eq_abs] using this
end Chem

namespace Chem
open Finset Polynomial

def ones (w L : ℕ) : ℕ := (2 ^ (w * L) - 1) / (2 ^ w - 1)

/-- positive part of a packed integer (a guess, checked later) -/
def pos (w U : ℕ) (r : ℤ) : ℕ :=
  let W := (r + (U * 2 ^ (w - 1) : ℕ)).toNat
  W &&& (((W >>> (w - 1)) &&& U) * (2 ^ (w - 1) - 1))

def neg (w U : ℕ) (r : ℤ) : ℕ := ((pos w U r : ℤ) - r).toNat

/-- the sum of the absolute values of the digits, if `nok` holds -/
def nv (w U : ℕ) (r : ℤ) : ℕ := pos w U r % (2 ^ w - 1) + neg w U r % (2 ^ w - 1)

def nok (w m U : ℕ) (r : ℤ) : Bool :=
  ((pos w U r : ℤ) - (neg w U r : ℤ) == r) &&
  ((pos w U r &&& (U * (2 ^ m - 1))) == pos w U r) &&
  ((neg w U r &&& (U * (2 ^ m - 1))) == neg w U r)

/-- the central digit (a guess) -/
def cen (w : ℕ) (r : ℤ) : ℤ := ((r + (2 ^ (w - 1) : ℕ)) % (2 ^ w : ℕ)) - (2 ^ (w - 1) : ℕ)

/-- mask of the allowed slots -/
def allow (w a D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ones w (D + 1) + 2 ^ (w * a) * allow w a D j

/-! digits -/

lemma digit_sum {B : ℕ} (hB : 0 < B) : ∀ (L : ℕ) (f : ℕ → ℕ), (∀ i, f i < B) → ∀ j,
    (∑ i ∈ range L, f i * B ^ i) / B ^ j % B = if j < L then f j else 0
  | 0, f, _, j => by simp
  | L + 1, f, hf, j => by
    have hs : ∑ i ∈ range (L + 1), f i * B ^ i = f 0 + B * ∑ i ∈ range L, f (i + 1) * B ^ i := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by ring
    rw [hs]
    cases j with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hf 0), zero_add, digit_sum hB L (fun i => f (i + 1)) (fun i => hf _) j]
      simp

lemma sum_digits {B : ℕ} (hB : 0 < B) : ∀ (L n : ℕ), n < B ^ L →
    ∑ i ∈ range L, (n / B ^ i % B) * B ^ i = n
  | 0, n, h => by simp at h; simp [h]
  | L + 1, n, h => by
    have h1 : n / B < B ^ L := by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at h
    have := sum_digits hB L (n / B) h1
    rw [sum_range_succ']
    have h2 : ∑ i ∈ range L, n / B ^ (i + 1) % B * B ^ (i + 1) = B * (n / B) := by
      conv_rhs => rw [← this]
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_succ' B i, ← Nat.div_div_eq_div_mul]; ring
    rw [h2]; simp [Nat.div_add_mod]

/-- the mask `U` has digits `u i ∈ {0,1}` -/
structure Msk (w L : ℕ) (u : ℕ → ℕ) (U : ℕ) : Prop where
  eq : U = ∑ i ∈ range L, u i * (2 ^ w) ^ i
  le : ∀ i, u i ≤ 1

lemma ones_eq {w : ℕ} (hw : 0 < w) (L : ℕ) : ones w L = ∑ i ∈ range L, (2 ^ w) ^ i := by
  rw [Nat.geomSum_eq (Nat.one_lt_two_pow hw.ne'), ones, pow_mul]

lemma msk_ones {w : ℕ} (hw : 0 < w) (L : ℕ) : Msk w L (fun _ => 1) (ones w L) :=
  ⟨by rw [ones_eq hw]; simp, by simp⟩

lemma msk_allow {w a D : ℕ} (hw : 0 < w) (hD : D < a) :
    ∀ J, Msk w (a * J) (fun i => if i % a ≤ D then 1 else 0) (allow w a D J)
  | 0 => ⟨by simp [allow], fun i => by split_ifs <;> simp⟩
  | J + 1 => by
    refine ⟨?_, fun i => by split_ifs <;> simp⟩
    rw [allow, (msk_allow hw hD J).eq, ones_eq hw, mul_add, mul_one, add_comm (a * J) a,
      sum_range_add (fun i => (if i % a ≤ D then 1 else 0) * (2 ^ w) ^ i) a (a * J)]
    congr 1
    · have : range (D + 1) ⊆ range a := range_subset_range.2 hD
      rw [← sum_subset_zero_on_sdiff this (f := fun i => (2 ^ w) ^ i) (fun x hx => ?_) (fun x hx => ?_)]
      · simp only [mem_sdiff, mem_range] at hx
        rw [Nat.mod_eq_of_lt hx.1, if_neg (by omega), zero_mul]
      · simp only [mem_range] at hx
        rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega), one_mul]
    · rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [Nat.add_mod_left, pow_mul]; ring

lemma masked {w m L U n : ℕ} {u : ℕ → ℕ} (hU : Msk w L u U) (hm : m ≤ w)
    (h : n &&& (U * (2 ^ m - 1)) = n) :
    n < (2 ^ w) ^ L ∧ ∀ i, n / (2 ^ w) ^ i % 2 ^ w ≤ if i < L then u i * (2 ^ m - 1) else 0 := by
  have hB : 0 < 2 ^ w := by positivity
  have hmw : 2 ^ m ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hm
  have hm0 : 0 < 2 ^ m := by positivity
  have hf : ∀ i, u i * (2 ^ m - 1) < 2 ^ w := fun i => by
    have := hU.le i
    calc _ ≤ 1 * (2 ^ m - 1) := Nat.mul_le_mul_right _ this
      _ < _ := by omega
  have hE : U * (2 ^ m - 1) = ∑ i ∈ range L, (u i * (2 ^ m - 1)) * (2 ^ w) ^ i := by
    rw [hU.eq, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hd : ∀ i, n / (2 ^ w) ^ i % 2 ^ w ≤ if i < L then u i * (2 ^ m - 1) else 0 := by
    intro i
    rw [← digit_sum hB L _ hf i, ← hE]
    have : n / (2 ^ w) ^ i % 2 ^ w =
        (n / (2 ^ w) ^ i % 2 ^ w) &&& (U * (2 ^ m - 1) / (2 ^ w) ^ i % 2 ^ w) := by
      rw [← Nat.and_mod_two_pow, ← pow_mul, ← Nat.and_div_two_pow, h]
    rw [this]
    exact Nat.and_le_right
  refine ⟨?_, hd⟩
  have h1 : n ≤ U * (2 ^ m - 1) := by rw [← h]; exact Nat.and_le_right
  refine h1.trans_lt ?_
  rw [hE]
  have : ∀ L, ∑ i ∈ range L, (u i * (2 ^ m - 1)) * (2 ^ w) ^ i < (2 ^ w) ^ L := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ, pow_succ]
      have := hf L
      calc _ < (2 ^ w) ^ L + (u L * (2 ^ m - 1)) * (2 ^ w) ^ L := by omega
        _ = (2 ^ w) ^ L * (u L * (2 ^ m - 1) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
  exact this L

/-! polynomials -/

noncomputable def l1 (p : ℤ[X]) : ℤ := ∑ i ∈ p.support, |p.coeff i|

lemma l1_eq {p : ℤ[X]} {s : Finset ℕ} (h : p.support ⊆ s) : l1 p = ∑ i ∈ s, |p.coeff i| :=
  sum_subset h fun i _ hi => by rw [notMem_support_iff.1 hi, abs_zero]

lemma l1_nonneg (p : ℤ[X]) : 0 ≤ l1 p := sum_nonneg fun _ _ => abs_nonneg _

lemma l1_add (p q : ℤ[X]) : l1 (p + q) ≤ l1 p + l1 q := by
  rw [l1_eq (support_add : (p + q).support ⊆ _), l1_eq (subset_union_left : p.support ⊆ p.support ∪ q.support),
    l1_eq (subset_union_right : q.support ⊆ p.support ∪ q.support), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

lemma l1_neg (p : ℤ[X]) : l1 (-p) = l1 p := by simp [l1, support_neg]

lemma l1_sub (p q : ℤ[X]) : l1 (p - q) ≤ l1 p + l1 q := by
  rw [sub_eq_add_neg, ← l1_neg q]; exact l1_add _ _

lemma l1_monomial (i : ℕ) (c : ℤ) : l1 (monomial i c) = |c| := by
  rw [l1_eq (support_monomial_subset i c)]; simp

lemma l1_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (l1_add _ _).trans (by linarith)

lemma l1_mul (p q : ℤ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  rw [mul_eq_sum_sum]
  refine (l1_sum _ _).trans ?_
  unfold l1
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Polynomial.sum, mul_sum]
  refine (l1_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [l1_monomial, abs_mul]

/-- a polynomial with small coefficients is determined by its value at `B` -/
lemma eval_inj {B : ℤ} {p : ℤ[X]} (h : p.eval B = 0) (h1 : l1 p < B) : p = 0 := by
  by_contra hp
  have hB : 0 < B := (l1_nonneg p).trans_lt h1
  obtain ⟨q, hq⟩ : X ^ p.natTrailingDegree ∣ p := X_pow_dvd_iff.2 fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree hd
  have h2 : q.coeff 0 = p.coeff p.natTrailingDegree := by
    have := coeff_X_pow_mul q p.natTrailingDegree 0
    rw [zero_add, ← hq] at this; exact this.symm
  have h3 : q.eval B = 0 := by
    rw [hq, eval_mul, eval_pow, eval_X] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hB.ne')
  have h4 : B ∣ q.coeff 0 := by
    have := (X_sub_C_mul_divByMonic_eq_sub_modByMonic q B)
    have h5 : (X - C B) ∣ q := dvd_iff_isRoot.2 h3
    obtain ⟨r, hr⟩ := h5
    rw [hr, mul_coeff_zero]
    simp
  have h6 : p.coeff p.natTrailingDegree ≠ 0 := by
    have := trailingCoeff_nonzero_iff_nonzero.2 hp
    exact this
  rw [h2] at h4
  have h7 := Int.le_of_dvd (abs_pos.2 h6) ((dvd_abs _ _).2 h4)
  have h8 : |p.coeff p.natTrailingDegree| ≤ l1 p :=
    single_le_sum (f := fun i => |p.coeff i|) (fun _ _ => abs_nonneg _) (mem_support_iff.2 h6)
  linarith

noncomputable def mon (a b : ℕ) (s1 s2 t : ℝ) (i : ℕ) : ℝ :=
  s1 ^ (i % a) * s2 ^ (i / a % b) * t ^ (i / a / b)

noncomputable def ev (a b : ℕ) (s1 s2 t : ℝ) (p : ℤ[X]) : ℝ :=
  ∑ i ∈ p.support, (p.coeff i : ℝ) * mon a b s1 s2 t i

section
variable {a b : ℕ} {s1 s2 t : ℝ}

lemma ev_eq {p : ℤ[X]} {s : Finset ℕ} (h : p.support ⊆ s) :
    ev a b s1 s2 t p = ∑ i ∈ s, (p.coeff i : ℝ) * mon a b s1 s2 t i :=
  sum_subset h fun i _ hi => by rw [notMem_support_iff.1 hi, Int.cast_zero, zero_mul]

lemma ev_add (p q : ℤ[X]) : ev a b s1 s2 t (p + q) = ev a b s1 s2 t p + ev a b s1 s2 t q := by
  rw [ev_eq (support_add : (p + q).support ⊆ _), ev_eq (subset_union_left : p.support ⊆ p.support ∪ q.support),
    ev_eq (subset_union_right : q.support ⊆ p.support ∪ q.support), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [coeff_add]; push_cast; ring

lemma ev_neg (p : ℤ[X]) : ev a b s1 s2 t (-p) = -ev a b s1 s2 t p := by
  simp [ev, support_neg]

lemma ev_sub (p q : ℤ[X]) : ev a b s1 s2 t (p - q) = ev a b s1 s2 t p - ev a b s1 s2 t q := by
  rw [sub_eq_add_neg, ev_add, ev_neg, sub_eq_add_neg]

lemma ev_monomial (i : ℕ) (c : ℤ) : ev a b s1 s2 t (monomial i c) = c * mon a b s1 s2 t i := by
  rw [ev_eq (support_monomial_subset i c)]; simp

lemma ev_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    ev a b s1 s2 t (∑ i ∈ s, f i) = ∑ i ∈ s, ev a b s1 s2 t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ev_add, ih]

/-- degree condition -/
def Fit (a b D J : ℕ) (p : ℤ[X]) : Prop := ∀ i ∈ p.support, i % a ≤ D ∧ i / a % b ≤ J

lemma mon_add {i j : ℕ} (h1 : i % a + j % a < a) (h2 : i / a % b + j / a % b < b) :
    (i + j) % a = i % a + j % a ∧ (i + j) / a % b = i / a % b + j / a % b ∧
      mon a b s1 s2 t (i + j) = mon a b s1 s2 t i * mon a b s1 s2 t j := by
  have ha : 0 < a := by omega
  have e1 : (i + j) % a = i % a + j % a := by rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
  have e2 : (i + j) / a = i / a + j / a := by
    rw [Nat.add_div ha, if_neg (by omega), add_zero]
  have hb : 0 < b := by omega
  have e3 : (i + j) / a % b = i / a % b + j / a % b := by rw [e2, Nat.add_mod, Nat.mod_eq_of_lt h2]
  have e4 : (i + j) / a / b = i / a / b + j / a / b := by
    rw [e2, Nat.add_div hb, if_neg (by omega), add_zero]
  refine ⟨e1, e3, ?_⟩
  unfold mon
  rw [e1, e3, e4, pow_add, pow_add, pow_add]; ring

lemma ev_mul {D J D' J' : ℕ} {p q : ℤ[X]} (hp : Fit a b D J p) (hq : Fit a b D' J' q)
    (h1 : D + D' < a) (h2 : J + J' < b) :
    ev a b s1 s2 t (p * q) = ev a b s1 s2 t p * ev a b s1 s2 t q ∧ Fit a b (D + D') (J + J') (p * q) := by
  constructor
  · rw [mul_eq_sum_sum, ev_sum]
    unfold ev
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have := ev_sum (a := a) (b := b) (s1 := s1) (s2 := s2) (t := t) q.support
      (fun j => (monomial (i + j)) (p.coeff i * q.coeff j))
    unfold ev at this
    rw [Polynomial.sum, this, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h3 := ev_monomial (a := a) (b := b) (s1 := s1) (s2 := s2) (t := t) (i + j)
      (p.coeff i * q.coeff j)
    unfold ev at h3
    have h4 := hp i hi
    have h5 := hq j hj
    rw [h3, (mon_add (by omega) (by omega)).2.2]; push_cast; ring
  · intro k hk
    obtain ⟨i, hi, j, hj, rfl⟩ : ∃ i ∈ p.support, ∃ j ∈ q.support, i + j = k := by
      rw [mem_support_iff, coeff_mul] at hk
      obtain ⟨⟨i, j⟩, h3, h4⟩ := exists_ne_zero_of_sum_ne_zero hk
      exact ⟨i, mem_support_iff.2 (left_ne_zero_of_mul h4), j,
        mem_support_iff.2 (right_ne_zero_of_mul h4), mem_antidiagonal.1 h3⟩
    have h4 := hp i hi
    have h5 := hq j hj
    have h6 := mon_add (a := a) (b := b) (s1 := 0) (s2 := 0) (t := 0) (i := i) (j := j)
      (by omega) (by omega)
    omega

lemma mon_abs (h1 : |s1| ≤ 1) (h2 : |s2| ≤ 1) (h3 : |t| ≤ 1) (i : ℕ) : |mon a b s1 s2 t i| ≤ 1 := by
  unfold mon
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h1) (by positivity)
    (pow_le_one₀ (abs_nonneg _) h2)) (by positivity) (pow_le_one₀ (abs_nonneg _) h3)

lemma ev_abs (h1 : |s1| ≤ 1) (h2 : |s2| ≤ 1) (h3 : |t| ≤ 1) (p : ℤ[X]) :
    |ev a b s1 s2 t p| ≤ l1 p := by
  unfold ev l1
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mon_abs h1 h2 h3 i)

lemma ev_cont (p : ℤ[X]) : Continuous fun s : ℝ × ℝ => ev a b s.1 s.2 t p := by
  unfold ev mon; fun_prop
end

/-! the polynomial of a checked packed integer -/

noncomputable def nd (w L n : ℕ) : ℤ[X] :=
  ∑ i ∈ range L, monomial i ((n / (2 ^ w) ^ i % 2 ^ w : ℕ) : ℤ)

noncomputable def dig (w L U : ℕ) (r : ℤ) : ℤ[X] := nd w L (pos w U r) - nd w L (neg w U r)

lemma nd_eval {w L n : ℕ} (h : n < (2 ^ w) ^ L) : (nd w L n).eval ((2 : ℤ) ^ w) = n := by
  unfold nd
  rw [eval_finsetSum]
  simp only [eval_monomial]
  have := sum_digits (B := 2 ^ w) (by positivity) L n h
  conv_rhs => rw [← this]
  push_cast; rfl

lemma nd_coeff (w L n i : ℕ) : (nd w L n).coeff i = if i < L then ((n / (2 ^ w) ^ i % 2 ^ w : ℕ) : ℤ) else 0 := by
  unfold nd
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq' (range L) i]; simp

lemma nd_l1 {w m L U n : ℕ} {u : ℕ → ℕ} (hU : Msk w L u U) (hm : m ≤ w)
    (h : n &&& (U * (2 ^ m - 1)) = n) (hw : L * 2 ^ m < 2 ^ w - 1) :
    l1 (nd w L n) ≤ (n % (2 ^ w - 1) : ℕ) ∧ l1 (nd w L n) ≤ L * 2 ^ m := by
  obtain ⟨h1, h2⟩ := masked hU hm h
  have hm0 : 0 < 2 ^ m := by positivity
  have h3 : l1 (nd w L n) ≤ ((∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w : ℕ) : ℤ) := by
    unfold nd
    refine (l1_sum _ _).trans ?_
    push_cast
    refine sum_le_sum fun i _ => ?_
    rw [l1_monomial]
    exact le_of_eq (abs_of_nonneg (Int.natCast_nonneg _))
  have h4 : ∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w ≤ L * 2 ^ m := by
    calc _ ≤ ∑ i ∈ range L, 2 ^ m := sum_le_sum fun i hi => (h2 i).trans (by
            rw [if_pos (mem_range.1 hi)]
            calc _ ≤ 1 * (2 ^ m - 1) := Nat.mul_le_mul_right _ (hU.le i)
              _ ≤ _ := by omega)
      _ = _ := by simp
  refine ⟨h3.trans ?_, h3.trans (by exact_mod_cast h4)⟩
  have h5 : n % (2 ^ w - 1) = ∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w := by
    have h6 : n ≡ ∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w [MOD (2 ^ w - 1)] := by
      conv_lhs => rw [← sum_digits (B := 2 ^ w) (by positivity) L n h1]
      have hB : 2 ^ w ≡ 1 [MOD (2 ^ w - 1)] := by
        have : (2 ^ w - 1) + 1 = 2 ^ w := Nat.sub_add_cancel Nat.one_le_two_pow
        have h7 : (2 ^ w - 1) + 1 ≡ 1 [MOD (2 ^ w - 1)] := Nat.add_modEq_left
        rwa [this] at h7
      have : ∀ s : Finset ℕ, ∑ i ∈ s, n / (2 ^ w) ^ i % 2 ^ w * (2 ^ w) ^ i ≡
          ∑ i ∈ s, n / (2 ^ w) ^ i % 2 ^ w [MOD (2 ^ w - 1)] := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert j s hj ih =>
          rw [sum_insert hj, sum_insert hj]
          refine Nat.ModEq.add ?_ ih
          simpa using (Nat.ModEq.refl (n / (2 ^ w) ^ j % 2 ^ w)).mul (hB.pow j)
      exact this _
    rw [h6]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h5]

lemma dig_spec {w m L U : ℕ} {u : ℕ → ℕ} {r : ℤ} (hU : Msk w L u U) (hm : m ≤ w)
    (hw : L * 2 ^ m < 2 ^ w - 1) (h : nok w m U r = true) :
    (dig w L U r).eval ((2 : ℤ) ^ w) = r ∧ (∀ i ∈ (dig w L U r).support, i < L ∧ u i ≠ 0) ∧
      l1 (dig w L U r) ≤ nv w U r ∧ l1 (dig w L U r) ≤ 2 * (L * 2 ^ m) := by
  simp only [nok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have a1 := masked hU hm h2
  have a2 := masked hU hm h3
  have b1 := nd_l1 hU hm h2 hw
  have b2 := nd_l1 hU hm h3 hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dig, eval_sub, nd_eval a1.1, nd_eval a2.1, h1]
  · intro i hi
    rw [mem_support_iff, dig, coeff_sub, nd_coeff, nd_coeff] at hi
    by_cases hL : i < L
    · refine ⟨hL, fun hu => hi ?_⟩
      have c1 := a1.2 i
      have c2 := a2.2 i
      rw [if_pos hL, hu, zero_mul] at c1 c2
      rw [if_pos hL, if_pos hL, Nat.le_zero.1 c1, Nat.le_zero.1 c2]; simp
    · rw [if_neg hL, if_neg hL] at hi; simp at hi
  · refine (l1_sub _ _).trans ?_
    unfold nv; push_cast
    have := b1.1; have := b2.1
    push_cast at *; linarith
  · refine (l1_sub _ _).trans ?_
    have := b1.2; have := b2.2; linarith

end Chem

namespace Chem
open Finset Polynomial

/-- evaluation point: slot width and strides, and the real arguments -/
structure Pt where
  w : ℕ
  a : ℕ
  b : ℕ
  s1 : ℝ
  s2 : ℝ
  t : ℝ
  ha : 1 < a
  hb : 1 < b
  hw : 2 < w
  h1 : |s1| ≤ 1
  h2 : |s2| ≤ 1
  h3 : |t| ≤ 1

/-- the packed integer `r` represents the real number `v` -/
def Rp (P : Pt) (D J : ℕ) (M r : ℤ) (v : ℝ) : Prop :=
  ∃ p : ℤ[X], p.eval ((2 : ℤ) ^ P.w) = r ∧ Fit P.a P.b D J p ∧ l1 p ≤ M ∧
    ev P.a P.b P.s1 P.s2 P.t p = v

variable {P : Pt} {D J D' J' : ℕ} {M M' r r' : ℤ} {v v' : ℝ}

lemma Rp.nonneg (h : Rp P D J M r v) : 0 ≤ M := by
  obtain ⟨p, -, -, h, -⟩ := h; exact (l1_nonneg p).trans h

lemma Rp.mono (h : Rp P D J M r v) (hD : D ≤ D') (hJ : J ≤ J') (hM : M ≤ M') : Rp P D' J' M' r v := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨p, h1, fun i hi => ⟨(h2 i hi).1.trans hD, (h2 i hi).2.trans hJ⟩, h3.trans hM, h4⟩

lemma Rp.add (h : Rp P D J M r v) (h' : Rp P D J M' r' v') : Rp P D J (M + M') (r + r') (v + v') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨q, k1, k2, k3, k4⟩ := h'
  refine ⟨p + q, by rw [eval_add, h1, k1], fun i hi => ?_, (l1_add _ _).trans (by linarith),
    by rw [ev_add, h4, k4]⟩
  rcases mem_union.1 (support_add hi) with h | h
  · exact h2 i h
  · exact k2 i h

lemma Rp.neg (h : Rp P D J M r v) : Rp P D J M (-r) (-v) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨-p, by rw [eval_neg, h1], by rw [Fit, support_neg]; exact h2, by rwa [l1_neg],
    by rw [ev_neg, h4]⟩

lemma Rp.sub (h : Rp P D J M r v) (h' : Rp P D J M' r' v') : Rp P D J (M + M') (r - r') (v - v') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma Rp.mul (h : Rp P D J M r v) (h' : Rp P D' J' M' r' v') (hD : D + D' < P.a) (hJ : J + J' < P.b) :
    Rp P (D + D') (J + J') (M * M') (r * r') (v * v') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨q, k1, k2, k3, k4⟩ := h'
  have := ev_mul (s1 := P.s1) (s2 := P.s2) (t := P.t) h2 k2 hD hJ
  exact ⟨p * q, by rw [eval_mul, h1, k1], this.2,
    (l1_mul _ _).trans (mul_le_mul h3 k3 (l1_nonneg _) ((l1_nonneg _).trans h3)), by rw [this.1, h4, k4]⟩

lemma Rp.mon (P : Pt) (i : ℕ) (c : ℤ) :
    Rp P (i % P.a) (i / P.a % P.b) |c| (c * 2 ^ (P.w * i)) (c * mon P.a P.b P.s1 P.s2 P.t i) :=
  ⟨monomial i c, by rw [eval_monomial, pow_mul], fun j hj => by
    have := support_monomial_subset i c hj
    rw [mem_singleton] at this
    subst this; exact ⟨le_rfl, le_rfl⟩, (l1_monomial _ _).le, ev_monomial _ _⟩

lemma Rp.const (P : Pt) (c : ℤ) : Rp P 0 0 |c| c c := by
  have := Rp.mon P 0 c
  simpa [Chem.mon] using this

lemma Rp.smul (h : Rp P D J M r v) (c : ℤ) : Rp P D J (|c| * M) (c * r) (c * v) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  refine ⟨C c * p, by simp [h1], fun i hi => h2 i ?_, ?_, ?_⟩
  · rw [mem_support_iff, coeff_C_mul] at hi
    exact mem_support_iff.2 (right_ne_zero_of_mul hi)
  · refine (l1_mul _ _).trans ?_
    have := l1_monomial 0 c
    rw [monomial_zero_left] at this
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  · rw [← h4, ev_eq (p := C c * p) (s := p.support), ev, mul_sum]
    · exact sum_congr rfl fun i _ => by rw [coeff_C_mul]; push_cast; ring
    · intro i hi
      rw [mem_support_iff, coeff_C_mul] at hi
      exact mem_support_iff.2 (right_ne_zero_of_mul hi)

lemma Rp.time (P : Pt) : Rp P 0 0 1 (2 ^ (P.w * (P.a * P.b))) P.t := by
  have ha : 0 < P.a := by have := P.ha; omega
  have hb : 0 < P.b := by have := P.hb; omega
  have h := Rp.mon P (P.a * P.b) 1
  simpa [Chem.mon, ha, hb] using h

lemma Rp.fst (P : Pt) : Rp P 1 0 1 (2 ^ P.w) P.s1 := by
  have ha := P.ha
  have h := Rp.mon P 1 1
  rw [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] at h
  simpa [Chem.mon, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] using h

lemma Rp.snd (P : Pt) : Rp P 0 1 1 (2 ^ (P.w * P.a)) P.s2 := by
  have ha : 0 < P.a := by have := P.ha; omega
  have h := Rp.mon P P.a 1
  rw [Nat.mod_self, Nat.div_self ha, Nat.mod_eq_of_lt P.hb] at h
  simpa [Chem.mon, ha, Nat.mod_eq_of_lt P.hb, Nat.div_eq_of_lt P.hb] using h

/-- the value of a checked packed integer -/
noncomputable def vl (P : Pt) (L U : ℕ) (r : ℤ) : ℝ := ev P.a P.b P.s1 P.s2 P.t (dig P.w L U r)

lemma cen_abs (w : ℕ) (hw : 0 < w) (r : ℤ) : 2 * |cen w r| ≤ 2 ^ w := by
  have h2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  unfold cen
  push_cast
  have h3 := Int.emod_nonneg (r + 2 ^ (w - 1)) (show (2 : ℤ) ^ w ≠ 0 by positivity)
  have h4 := Int.emod_lt_of_pos (r + 2 ^ (w - 1)) (show (0 : ℤ) < 2 ^ w by positivity)
  rw [h2] at *
  generalize (r + 2 ^ (w - 1)) % (2 * 2 ^ (w - 1)) = x at *
  have : |x - 2 ^ (w - 1)| ≤ 2 ^ (w - 1) := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

section
variable {m L U : ℕ} {u : ℕ → ℕ}

/-- size condition on the masks -/
structure Sz (P : Pt) (m L : ℕ) (u : ℕ → ℕ) (U : ℕ) : Prop where
  msk : Msk P.w L u U
  hm : m ≤ P.w
  hL : 16 * (L * 2 ^ m) ≤ 2 ^ P.w

lemma Sz.lt (S : Sz P m L u U) : L * 2 ^ m < 2 ^ P.w - 1 := by
  have := S.hL
  have h2 : 2 ^ 3 ≤ 2 ^ P.w := Nat.pow_le_pow_right (by norm_num) P.hw
  omega

lemma vl_abs (S : Sz P m L u U) (h : nok P.w m U r = true) : |vl P L U r| ≤ nv P.w U r := by
  have := dig_spec S.msk S.hm S.lt h
  refine (ev_abs P.h1 P.h2 P.h3 _).trans ?_
  exact_mod_cast this.2.2.1

lemma vl_eq (S : Sz P m L u U) (h : nok P.w m U r = true) {c : ℤ} (hr : Rp P D J M (r + c) v)
    (hM : 8 * M ≤ 2 ^ P.w) (hc : 2 * |c| ≤ 2 ^ P.w) : v = vl P L U r + c := by
  obtain ⟨p, h1, -, h3, rfl⟩ := hr
  obtain ⟨k1, -, -, k4⟩ := dig_spec S.msk S.hm S.lt h
  have hL := S.hL
  have hL' : 16 * ((L : ℤ) * 2 ^ m) ≤ 2 ^ P.w := by exact_mod_cast hL
  have hpos : (0 : ℤ) < 2 ^ P.w := by positivity
  have : p - (dig P.w L U r + monomial 0 c) = 0 := by
    refine eval_inj (B := 2 ^ P.w) (by rw [eval_sub, eval_add, h1, k1]; simp) ?_
    refine (l1_sub _ _).trans_lt ?_
    have h5 := l1_add (dig P.w L U r) (monomial 0 c)
    rw [l1_monomial] at h5
    linarith
  have h6 := sub_eq_zero.1 this
  rw [h6, ev_add, ev_monomial]
  simp [Chem.mon, vl]

lemma vl_eq0 (S : Sz P m L u U) (h : nok P.w m U r = true) (hr : Rp P D J M r v)
    (hM : 8 * M ≤ 2 ^ P.w) : v = vl P L U r := by
  have := vl_eq S h (c := 0) (by simpa using hr) hM (by simp)
  simpa using this

lemma Rp.abs_le (S : Sz P m L u U) (h : nok P.w m U r = true) (hr : Rp P D J M r v)
    (hM : 8 * M ≤ 2 ^ P.w) : |v| ≤ nv P.w U r := by
  rw [vl_eq0 S h hr hM]; exact vl_abs S h

lemma Rp.cen_le (S : Sz P m L u U) (h : nok P.w m U (r - cen P.w r) = true) (hr : Rp P D J M r v)
    (hM : 8 * M ≤ 2 ^ P.w) : |v - cen P.w r| ≤ nv P.w U (r - cen P.w r) := by
  have := vl_eq S h (c := cen P.w r) (by simpa using hr) hM (cen_abs _ (by have := P.hw; omega) _)
  rw [this, add_sub_cancel_right]; exact vl_abs S h

lemma Rp.of_nok (S : Sz P m L u U) (h : nok P.w m U r = true)
    (hu : ∀ i, u i ≠ 0 → i % P.a ≤ D ∧ i / P.a % P.b ≤ J) : Rp P D J (nv P.w U r) r (vl P L U r) := by
  obtain ⟨k1, k2, k3, -⟩ := dig_spec S.msk S.hm S.lt h
  exact ⟨_, k1, fun i hi => hu i (k2 i hi).2, k3, rfl⟩

lemma Rp.of_nok' (S : Sz P m L (fun i => if i % P.a ≤ D then 1 else 0) U) (h : nok P.w m U r = true)
    (hL : L ≤ P.a * (J + 1)) :
    Rp P D J (min (nv P.w U r) (2 * (L * 2 ^ m))) r (vl P L U r) := by
  obtain ⟨k1, k2, k3, k4⟩ := dig_spec S.msk S.hm S.lt h
  refine ⟨_, k1, fun i hi => ⟨?_, ?_⟩, le_min k3 k4, rfl⟩
  · by_contra hc; exact (k2 i hi).2 (if_neg hc)
  · refine (Nat.mod_le _ _).trans (Nat.lt_succ_iff.1 ?_)
    exact Nat.div_lt_of_lt_mul ((k2 i hi).1.trans_le hL)
end

/-! lists of Taylor coefficients -/

/-- oldest first Horner value and derivative -/
def ho (C : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: l => x + C * ho C l
def dh (C : ℤ) : List ℤ → ℤ
  | [] => 0
  | _ :: l => ho C l + C * dh C l
def sm : List ℤ → ℤ
  | [] => 0
  | x :: l => x + sm l

noncomputable def rho (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: l => x + t * rho t l
noncomputable def rdh (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | _ :: l => rho t l + t * rdh t l

lemma rho_der : ∀ (l : List ℝ) (t : ℝ), HasDerivAt (fun t => rho t l) (rdh t l) t
  | [], t => hasDerivAt_const t 0
  | x :: l, t => by
    have := ((hasDerivAt_id t).mul (rho_der l t)).const_add x
    simpa [rho, rdh, one_mul] using this

lemma rho_zero (x : ℝ) (l : List ℝ) : rho 0 (x :: l) = x := by simp [rho]

lemma Rp.ho {l : List ℤ} {f : ℤ → ℝ} {n : ℤ → ℤ} (h : ∀ x ∈ l, Rp P D J (n x) x (f x)) (hD : D < P.a)
    (hJ : J < P.b) : Rp P D J (l.map n).sum (ho (2 ^ (P.w * (P.a * P.b))) l) (rho P.t (l.map f)) := by
  induction l with
  | nil => simpa [Chem.ho, rho] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | cons x l ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := (Rp.time P).mul h1 (by omega) (by omega)
    rw [zero_add, zero_add, one_mul] at h2
    exact (h x List.mem_cons_self).add h2

lemma Rp.dh {l : List ℤ} {f : ℤ → ℝ} {n : ℤ → ℤ} (h : ∀ x ∈ l, Rp P D J (n x) x (f x)) (hD : D < P.a)
    (hJ : J < P.b) (hn : ∀ x ∈ l, 0 ≤ n x) :
    Rp P D J (l.length * (l.map n).sum) (dh (2 ^ (P.w * (P.a * P.b))) l) (rdh P.t (l.map f)) := by
  induction l with
  | nil => simpa [Chem.dh, rdh] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | cons x l ih =>
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    have h2 := (Rp.time P).mul h1 (by omega) (by omega)
    rw [zero_add, zero_add, one_mul] at h2
    have h3 := (Rp.ho (fun y hy => h y (List.mem_cons_of_mem _ hy)) hD hJ).add h2
    refine h3.mono le_rfl le_rfl ?_
    have := hn x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    nlinarith [(Int.natCast_nonneg l.length : (0 : ℤ) ≤ l.length)]

lemma Rp.sm {l : List ℤ} {f : ℤ → ℝ} {n : ℤ → ℤ} (h : ∀ x ∈ l, Rp P D J (n x) x (f x)) :
    Rp P D J (l.map n).sum (sm l) (rho 1 (l.map f)) := by
  induction l with
  | nil => simpa [Chem.sm, rho] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | cons x l ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simpa [Chem.sm, rho] using (h x List.mem_cons_self).add h1
end Chem

namespace Chem
open Set

lemma exp_gro {m : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 ≤ Real.exp ((m / 64 : ℝ) * t) ∧ Real.exp ((m / 64 : ℝ) * t) ≤ (64 / 63 : ℝ) ^ m := by
  constructor
  · exact Real.one_le_exp (by positivity)
  · have h2 : Real.exp (1 / 64) ≤ 64 / 63 := by
      have := Real.add_one_le_exp (-(1 / 64 : ℝ))
      rw [Real.exp_neg] at this
      have h3 := Real.exp_pos (1 / 64)
      rw [le_inv_comm₀ (by norm_num) h3] at this
      refine this.trans (by norm_num)
    calc Real.exp ((m / 64 : ℝ) * t) ≤ Real.exp (m * (1 / 64)) := by
          apply Real.exp_le_exp.2
          have : (0 : ℝ) ≤ m / 64 := by positivity
          nlinarith
      _ = Real.exp (1 / 64) ^ m := by rw [Real.exp_nat_mul]
      _ ≤ _ := by gcongr

/-- core estimate: `D ≤ H·(G·A) + r`, with `64 hM max(0,A) + 64 r < m E K` -/
lemma core_est {H hM G A r m E K x : ℝ} (hH : 0 ≤ H) (hHM : H ≤ hM) (hG : 1 ≤ G) (hr : 0 ≤ r)
    (h : 64 * hM * max 0 A + 64 * r < m * E * K) (hx : K * x ≤ H * (G * A) + r) (hK : 0 < K) :
    x < m / 64 * (E * G) := by
  have h1 : H * (G * A) ≤ G * (hM * max 0 A) := by
    calc H * (G * A) = G * (H * A) := by ring
      _ ≤ G * (H * max 0 A) := by gcongr; exact le_max_right _ _
      _ ≤ G * (hM * max 0 A) := by gcongr
  have h2 : r ≤ G * r := le_mul_of_one_le_left hr hG
  have h3 : K * x < K * (m / 64 * (E * G)) := by
    have h4 : hM * max 0 A + r < m * E * K / 64 := by linarith
    calc K * x ≤ G * (hM * max 0 A + r) := by linarith
      _ < G * (m * E * K / 64) := by gcongr
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h3 hK.le

/-- homogenised value: `Q² f(x/Q)` -/
noncomputable def Row.hom (r : Row) (Q x y z : ℝ) : ℝ := r.c0 * (Q * Q) + Q * (r.cx * x + r.cy * y + r.cz * z) +
  (r.cxx * (x * x) + r.cxy * (x * y) + r.cxz * (x * z) + r.cyy * (y * y) + r.cyz * (y * z) + r.czz * (z * z))

/-- gradient of the homogenised value -/
noncomputable def Row.J (r : Row) (Q x y z : ℝ) : Fin 3 → ℝ :=
  ![r.cx * Q + 2 * r.cxx * x + r.cxy * y + r.cxz * z, r.cy * Q + r.cxy * x + 2 * r.cyy * y + r.cyz * z,
    r.cz * Q + r.cxz * x + r.cyz * y + 2 * r.czz * z]

/-- bound for the quadratic remainder -/
noncomputable def Row.qb (r : Row) (F E : Fin 3 → ℝ) : ℝ := |(r.cxx : ℝ)| * (F 0 * E 0) + |(r.cxy : ℝ)| * (F 0 * E 1) +
  |(r.cxz : ℝ)| * (F 0 * E 2) + |(r.cyy : ℝ)| * (F 1 * E 1) + |(r.cyz : ℝ)| * (F 1 * E 2) + |(r.czz : ℝ)| * (F 2 * E 2)

lemma row_step (r : Row) {Q x y z G σ : ℝ} {e E F n : Fin 3 → ℝ} (i : Fin 3) (hG : 0 ≤ G)
    (hσ : σ = 1 ∨ σ = -1) (hE : ∀ j, |e j| ≤ E j * G) (hF : ∀ j, |e j| ≤ F j) (h0 : ∀ j, 0 ≤ E j)
    (he : σ * e i = E i * G) (hJ : ∀ j, r.J Q x y z j ≤ n j) (hJ' : ∀ j, j ≠ i → -n j ≤ r.J Q x y z j) :
    σ * (r.hom Q (x + e 0) (y + e 1) (z + e 2) - r.hom Q x y z) ≤
      G * (n 0 * E 0 + n 1 * E 1 + n 2 * E 2 + r.qb F E) := by
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have lin : ∀ j, σ * (r.J Q x y z j * e j) ≤ G * (n j * E j) := by
    intro j
    have k : 0 ≤ E j * G := mul_nonneg (h0 j) hG
    by_cases hj : j = i
    · subst hj
      calc σ * (r.J Q x y z j * e j) = r.J Q x y z j * (σ * e j) := by ring
        _ = r.J Q x y z j * (E j * G) := by rw [he]
        _ ≤ n j * (E j * G) := mul_le_mul_of_nonneg_right (hJ j) k
        _ = _ := by ring
    · have h1 : |r.J Q x y z j| ≤ n j := abs_le.2 ⟨hJ' j hj, hJ j⟩
      calc σ * (r.J Q x y z j * e j) ≤ |σ * (r.J Q x y z j * e j)| := le_abs_self _
        _ = |r.J Q x y z j| * |e j| := by rw [abs_mul, abs_mul, hs, one_mul]
        _ ≤ n j * (E j * G) := mul_le_mul h1 (hE j) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := by ring
  have qd : ∀ (c : ℝ) (j k : Fin 3), σ * (c * (e j * e k)) ≤ G * (|c| * (F j * E k)) := by
    intro c j k
    calc σ * (c * (e j * e k)) ≤ |σ * (c * (e j * e k))| := le_abs_self _
      _ = |c| * (|e j| * |e k|) := by rw [abs_mul, abs_mul, abs_mul, hs, one_mul]
      _ ≤ |c| * (F j * (E k * G)) := by
        gcongr
        · exact (abs_nonneg _).trans (hF j)
        · exact hF j
        · exact hE k
      _ = _ := by ring
  have a0 := lin 0; have a1 := lin 1; have a2 := lin 2
  have b1 := qd r.cxx 0 0; have b2 := qd r.cxy 0 1; have b3 := qd r.cxz 0 2
  have b4 := qd r.cyy 1 1; have b5 := qd r.cyz 1 2; have b6 := qd r.czz 2 2
  have key : σ * (r.hom Q (x + e 0) (y + e 1) (z + e 2) - r.hom Q x y z) =
      σ * (r.J Q x y z 0 * e 0) + σ * (r.J Q x y z 1 * e 1) + σ * (r.J Q x y z 2 * e 2) +
      (σ * (r.cxx * (e 0 * e 0)) + σ * (r.cxy * (e 0 * e 1)) + σ * (r.cxz * (e 0 * e 2)) +
       σ * (r.cyy * (e 1 * e 1)) + σ * (r.cyz * (e 1 * e 2)) + σ * (r.czz * (e 2 * e 2))) := by
    simp only [Row.hom, Row.J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [key]
  unfold Row.qb
  linarith

end Chem

namespace Chem

/-- configuration: slot bits `w`, strides `a b`, digit bits `m`, precision `q`, time precision `h`,
number of Taylor terms `N`, allowed degrees `D J` (state) and `DH JH` (time steps). -/
structure Cfg where
  w : ℕ
  a : ℕ
  b : ℕ
  m : ℕ
  q : ℕ
  h : ℕ
  N : ℕ
  D : ℕ
  J : ℕ
  DH : ℕ
  JH : ℕ

def cfgOk (c : Cfg) : Bool :=
  decide (2 * c.D + c.DH < c.a) && decide (2 * c.J + c.JH < c.b) && decide (1 < c.a) &&
  decide (1 < c.b) && decide (2 < c.w) && decide (c.m ≤ c.w) &&
  decide (16 * (c.a * c.b * (2 * c.N + 1) * 2 ^ c.m) ≤ 2 ^ c.w)

def Cfg.V (c : Cfg) : ℕ := allow c.w c.a c.D (c.J + 1)
def Cfg.VH (c : Cfg) : ℕ := allow c.w c.a c.DH (c.JH + 1)
def Cfg.UU (c : Cfg) : ℕ := ones c.w (c.a * c.b * (2 * c.N + 1))

def rnd (w U V k : ℕ) (c : ℤ) : ℤ :=
  (((c + (U * 2 ^ (w - 1) : ℕ)).toNat >>> k &&& (V * (2 ^ (w - k) - 1)) : ℕ) : ℤ) - (V * 2 ^ (w - 1 - k) : ℕ)

def conv : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => x * y + conv xs ys

/-- product with a coefficient which is often zero -/
def cm (c x : ℤ) : ℤ := if c = 0 then 0 else c * x
def sel (b : Bool) (x : ℤ) : ℤ := cond b x 0

/-- homogenised value from the variables and their products -/
def Row.hz (r : Row) (Q X Y Z XX XY XZ YY YZ ZZ : ℤ) : ℤ := r.c0 * (Q * Q) + Q * (cm r.cx X + cm r.cy Y + cm r.cz Z) +
  (cm r.cxx XX + cm r.cxy XY + cm r.cxz XZ + cm r.cyy YY + cm r.cyz YZ + cm r.czz ZZ)

def Fd.use (F : Fd) (g : Row → ℤ) : Bool := !(g F.f0 == 0 && g F.f1 == 0 && g F.f2 == 0)

/-- Taylor coefficients (a guess): lists newest first -/
def gen (F : Fd) (w q h U V : ℕ) (H : ℤ) : ℕ → ℕ → List ℤ → List ℤ → List ℤ → List ℤ × List ℤ × List ℤ
  | 0, _, xs, ys, zs => (xs, ys, zs)
  | n + 1, i, xs, ys, zs =>
    let rx := xs.reverse
    let ry := ys.reverse
    let rz := zs.reverse
    let XX := sel (F.use Row.cxx) (rnd w U V q (conv xs rx))
    let XY := sel (F.use Row.cxy) (rnd w U V q (conv ys rx))
    let XZ := sel (F.use Row.cxz) (rnd w U V q (conv zs rx))
    let YY := sel (F.use Row.cyy) (rnd w U V q (conv ys ry))
    let YZ := sel (F.use Row.cyz) (rnd w U V q (conv zs ry))
    let ZZ := sel (F.use Row.czz) (rnd w U V q (conv zs rz))
    let x := xs.headD 0
    let y := ys.headD 0
    let z := zs.headD 0
    let o : ℤ := if i = 0 then 2 ^ q else 0
    let hi := H * ((2 ^ q / (F.d * (i + 1)) : ℕ) : ℤ)
    let f := fun r : Row => rnd w U V (q + h) ((r.c0 * o + (cm r.cx x + cm r.cy y + cm r.cz z) +
      (cm r.cxx XX + cm r.cxy XY + cm r.cxz XZ + cm r.cyy YY + cm r.cyz YZ + cm r.czz ZZ)) * hi)
    gen F w q h U V H n (i + 1) (f F.f0 :: xs) (f F.f1 :: ys) (f F.f2 :: zs)

structure St where
  x : ℤ
  y : ℤ
  z : ℤ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ

/-- largest row size -/
def Fd.S (F : Fd) : ℕ := max F.f0.sz (max F.f1.sz F.f2.sz)

def allOk (w m V : ℕ) (l : List ℤ) : Bool := l.all fun x => nok w m V x
def allNv (w V : ℕ) (l : List ℤ) : ℤ := (l.map fun x => (nv w V x : ℤ)).sum

def eps (F : Fd) (c : Cfg) (r : ℕ) : ℕ := r / (F.d * 2 ^ c.q * 2 ^ c.h) + 1

def gro (m E : ℕ) : ℕ := E * 64 ^ m / 63 ^ m + 1

def okx (w m U : ℕ) (r : ℤ) : Bool := nok w m U (r - cen w r)
def upx (w U : ℕ) (r : ℤ) : ℤ := cen w r + nv w U (r - cen w r)

/-- packed derivatives of an equation -/
def Row.jx (r : Row) (Q X Y Z : ℤ) : ℤ := r.cx * Q + cm (2 * r.cxx) X + cm r.cxy Y + cm r.cxz Z
def Row.jy (r : Row) (Q X Y Z : ℤ) : ℤ := r.cy * Q + cm r.cxy X + cm (2 * r.cyy) Y + cm r.cyz Z
def Row.jz (r : Row) (Q X Y Z : ℤ) : ℤ := r.cz * Q + cm r.cxz X + cm r.cyz Y + cm (2 * r.czz) Z

/-- pack a list of digits -/
def pk (w : ℕ) : List ℤ → ℤ
  | [] => 0
  | x :: l => x + (2 ^ w : ℕ) * pk w l
def pk2 (w a : ℕ) : List (List ℤ) → ℤ
  | [] => 0
  | x :: l => pk w x + (2 ^ (w * a) : ℕ) * pk2 w a l

end Chem

namespace Chem
open Set

lemma ev_t0 {a b : ℕ} {s1 s2 t : ℝ} {p : Polynomial ℤ} (h : ∀ i ∈ p.support, i < a * b) :
    ev a b s1 s2 t p = ev a b s1 s2 0 p := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i / a / b = 0 := by
    rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt (h i hi)
  simp [mon, this]

/-- the square of parameters -/
def Sq (s : ℝ × ℝ) : Prop := |s.1| ≤ 1 ∧ |s.2| ≤ 1

noncomputable def Cfg.val (c : Cfg) (s : ℝ × ℝ) (r : ℤ) : ℝ :=
  ev c.a c.b s.1 s.2 0 (dig c.w (c.a * (c.J + 1)) c.V r)
noncomputable def Cfg.vH (c : Cfg) (s : ℝ × ℝ) (r : ℤ) : ℝ :=
  ev c.a c.b s.1 s.2 0 (dig c.w (c.a * (c.JH + 1)) c.VH r)

lemma Cfg.val_cont (c : Cfg) (r : ℤ) : Continuous fun s => c.val s r := ev_cont _
lemma Cfg.vH_cont (c : Cfg) (r : ℤ) : Continuous fun s => c.vH s r := ev_cont _

structure CfgOk (c : Cfg) : Prop where
  D : 2 * c.D + c.DH < c.a
  J : 2 * c.J + c.JH < c.b
  a : 1 < c.a
  b : 1 < c.b
  w : 2 < c.w
  m : c.m ≤ c.w
  L : 16 * (c.a * c.b * (2 * c.N + 1) * 2 ^ c.m) ≤ 2 ^ c.w

lemma cfgOk_spec {c : Cfg} (h : cfgOk c = true) : CfgOk c := by
  simp only [cfgOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

variable {c : Cfg} {s : ℝ × ℝ}

def Cfg.pt (c : Cfg) (hc : CfgOk c) (s : ℝ × ℝ) (hs : Sq s) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Pt :=
  ⟨c.w, c.a, c.b, s.1, s.2, t, hc.a, hc.b, hc.w, hs.1, hs.2, abs_le.2 ⟨by linarith [ht.1], ht.2⟩⟩

section
variable (hc : CfgOk c) (hs : Sq s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
include hc

lemma Cfg.szV : Sz (c.pt hc s hs t ht) c.m (c.a * (c.J + 1)) (fun i => if i % c.a ≤ c.D then 1 else 0) c.V := by
  have := hc.D; have h2 := hc.J; have h3 := hc.w
  have h4 : 0 < c.w := by omega
  have h5 : c.D < c.a := by omega
  refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
  have h6 : c.a * (c.J + 1) ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
  have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma Cfg.szH : Sz (c.pt hc s hs t ht) c.m (c.a * (c.JH + 1)) (fun i => if i % c.a ≤ c.DH then 1 else 0) c.VH := by
  have := hc.D; have h2 := hc.J; have h3 := hc.w
  have h4 : 0 < c.w := by omega
  have h5 : c.DH < c.a := by omega
  refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
  have h6 : c.a * (c.JH + 1) ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
  have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma Cfg.szU : Sz (c.pt hc s hs t ht) c.m (c.a * c.b * (2 * c.N + 1)) (fun _ => 1) c.UU := by
  have h3 := hc.w
  have h4 : 0 < c.w := by omega
  exact ⟨msk_ones h4 _, hc.m, hc.L⟩

lemma Cfg.rpV {r : ℤ} (h : nok c.w c.m c.V r = true) :
    Rp (c.pt hc s hs t ht) c.D c.J (nv c.w c.V r) r (c.val s r) ∧ (8 : ℤ) * (2 * (↑(c.a * (c.J + 1)) * 2 ^ c.m)) ≤ 2 ^ c.w ∧
      Rp (c.pt hc s hs t ht) c.D c.J (2 * (↑(c.a * (c.J + 1)) * 2 ^ c.m)) r (c.val s r) := by
  have h1 := Rp.of_nok' (J := c.J) (Cfg.szV hc hs ht) h le_rfl
  have h2 := dig_spec (Cfg.szV hc hs ht).msk (Cfg.szV hc hs ht).hm (Cfg.szV hc hs ht).lt h
  have h3 : vl (c.pt hc s hs t ht) (c.a * (c.J + 1)) c.V r = c.val s r := by
    refine ev_t0 fun i hi => (h2.2.1 i hi).1.trans_le ?_
    have := hc.J
    exact Nat.mul_le_mul_left _ (by show c.J + 1 ≤ c.b; omega)
  rw [h3] at h1
  refine ⟨h1.mono le_rfl le_rfl (min_le_left _ _), ?_, h1.mono le_rfl le_rfl (min_le_right _ _)⟩
  have h4 := (Cfg.szV hc hs ht).hL
  have h5 : (16 : ℤ) * (↑(c.a * (c.J + 1)) * 2 ^ c.m) ≤ 2 ^ c.w := by exact_mod_cast h4
  linarith

lemma Cfg.rpH {r : ℤ} (h : nok c.w c.m c.VH r = true) :
    Rp (c.pt hc s hs t ht) c.DH c.JH (nv c.w c.VH r) r (c.vH s r) ∧ (8 : ℤ) * (2 * (↑(c.a * (c.JH + 1)) * 2 ^ c.m)) ≤ 2 ^ c.w ∧
      Rp (c.pt hc s hs t ht) c.DH c.JH (2 * (↑(c.a * (c.JH + 1)) * 2 ^ c.m)) r (c.vH s r) := by
  have h1 := Rp.of_nok' (J := c.JH) (Cfg.szH hc hs ht) h le_rfl
  have h2 := dig_spec (Cfg.szH hc hs ht).msk (Cfg.szH hc hs ht).hm (Cfg.szH hc hs ht).lt h
  have h3 : vl (c.pt hc s hs t ht) (c.a * (c.JH + 1)) c.VH r = c.vH s r := by
    refine ev_t0 fun i hi => (h2.2.1 i hi).1.trans_le ?_
    have := hc.J
    exact Nat.mul_le_mul_left _ (by show c.JH + 1 ≤ c.b; omega)
  rw [h3] at h1
  refine ⟨h1.mono le_rfl le_rfl (min_le_left _ _), ?_, h1.mono le_rfl le_rfl (min_le_right _ _)⟩
  have h4 := (Cfg.szH hc hs ht).hL
  have h5 : (16 : ℤ) * (↑(c.a * (c.JH + 1)) * 2 ^ c.m) ≤ 2 ^ c.w := by exact_mod_cast h4
  linarith
end

lemma cm_eq (c x : ℤ) : cm c x = c * x := by unfold cm; split <;> simp_all

lemma cast_szZ (r : Row) : (r.sz : ℤ) = |r.c0| + |r.cx| + |r.cy| + |r.cz| +
    |r.cxx| + |r.cxy| + |r.cxz| + |r.cyy| + |r.cyz| + |r.czz| := by
  unfold Row.sz; push_cast; rfl

lemma Rp.row {P : Pt} {D J : ℕ} {M Q X Y Z : ℤ} {x y z : ℝ} (r : Row) (hQ : 0 ≤ Q)
    (hX : Rp P D J M X x) (hY : Rp P D J M Y y) (hZ : Rp P D J M Z z) (hD : D + D < P.a) (hJ : J + J < P.b) :
    Rp P (D + D) (J + J) (r.sz * ((M + Q) * (M + Q)))
      (r.hz Q X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z)) (r.hom Q x y z) := by
  have hM := hX.nonneg
  have u : ∀ {X : ℤ} {x : ℝ}, Rp P D J M X x → Rp P (D + D) (J + J) M X x := fun h => h.mono (by omega) (by omega) le_rfl
  have p := fun {X Y : ℤ} {x y : ℝ} (h : Rp P D J M X x) (h' : Rp P D J M Y y) => h.mul h' hD hJ
  have k := (((Rp.const P (r.c0 * (Q * Q))).mono (D' := D + D) (J' := J + J) (Nat.zero_le _) (Nat.zero_le _) le_rfl).add
    ((((((u hX).smul r.cx).add ((u hY).smul r.cy)).add ((u hZ).smul r.cz))).smul Q)).add
    (((((((p hX hX).smul r.cxx).add ((p hX hY).smul r.cxy)).add ((p hX hZ).smul r.cxz)).add ((p hY hY).smul r.cyy)).add
      ((p hY hZ).smul r.cyz)).add ((p hZ hZ).smul r.czz))
  have e1 : r.hz Q X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z) =
      r.c0 * (Q * Q) + Q * (r.cx * X + r.cy * Y + r.cz * Z) + (r.cxx * (X * X) + r.cxy * (X * Y) +
        r.cxz * (X * Z) + r.cyy * (Y * Y) + r.cyz * (Y * Z) + r.czz * (Z * Z)) := by
    unfold Row.hz; simp only [cm_eq]
  rw [e1]
  have e2 : r.hom Q x y z = ((r.c0 * (Q * Q) : ℤ) : ℝ) + Q * (r.cx * x + r.cy * y + r.cz * z) +
      (r.cxx * (x * x) + r.cxy * (x * y) + r.cxz * (x * z) + r.cyy * (y * y) + r.cyz * (y * z) + r.czz * (z * z)) := by
    unfold Row.hom; push_cast; ring
  rw [e2]
  refine k.mono le_rfl le_rfl ?_
  rw [cast_szZ, abs_mul, abs_of_nonneg (mul_nonneg hQ hQ), abs_of_nonneg hQ]
  have h1 : Q * Q ≤ (M + Q) * (M + Q) := by nlinarith
  have h2 : Q * M ≤ (M + Q) * (M + Q) := by nlinarith
  have h3 : M * M ≤ (M + Q) * (M + Q) := by nlinarith
  have a := fun c : ℤ => mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  have b := fun c : ℤ => mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have d := fun c : ℤ => mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
  linarith [a r.c0, b r.cx, b r.cy, b r.cz, d r.cxx, d r.cxy, d r.cxz, d r.cyy, d r.cyz, d r.czz]

lemma Rp.lin4 {P : Pt} {D J : ℕ} {M Q X Y Z : ℤ} {x y z : ℝ} (a b c d : ℤ) (hQ : 0 ≤ Q)
    (hX : Rp P D J M X x) (hY : Rp P D J M Y y) (hZ : Rp P D J M Z z) :
    Rp P D J (|a| * Q + |b| * M + |c| * M + |d| * M) (a * Q + cm b X + cm c Y + cm d Z)
      (a * Q + b * x + c * y + d * z) := by
  have k := (((Rp.const P (a * Q)).mono (D' := D) (J' := J) (Nat.zero_le _) (Nat.zero_le _) le_rfl).add
    (hX.smul b)).add (hY.smul c) |>.add (hZ.smul d)
  simp only [cm_eq]
  rw [abs_mul, abs_of_nonneg hQ] at k
  push_cast at k
  exact k

lemma Fd.S_le (F : Fd) (i : Fin 3) : (F.row i).sz ≤ F.S := by
  unfold Fd.S
  fin_cases i <;> simp [Fd.row]

/-- the state encloses the orbit at time `t0` -/
structure Enc (c : Cfg) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (s : ℝ × ℝ) (S : St)
    (t0 : ℝ) : Prop where
  x : |2 ^ c.q * Φ t0 v 0 - c.val s S.x| ≤ S.e1
  y : |2 ^ c.q * Φ t0 v 1 - c.val s S.y| ≤ S.e2
  z : |2 ^ c.q * Φ t0 v 2 - c.val s S.z| ≤ S.e3

lemma gro_ge (m E : ℕ) : (E : ℝ) * (64 / 63) ^ m ≤ (gro m E : ℕ) := by
  unfold gro
  have h1 := Nat.lt_div_mul_add (a := E * 64 ^ m) (b := 63 ^ m) (by positivity)
  have h2 : (E : ℝ) * 64 ^ m ≤ ((E * 64 ^ m / 63 ^ m : ℕ) : ℝ) * 63 ^ m + 63 ^ m := by
    exact_mod_cast h1.le
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  linarith

lemma sum_nv_nonneg (w V : ℕ) (l : List ℤ) : 0 ≤ allNv w V l := by
  unfold allNv
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  positivity

end Chem

namespace Chem
open Set

/-- the orbits of the enclosed points stay in the big box and arrive in `S'` after time `T` -/
def Good (F : Fd) (c : Cfg) (S S' : St) (T : ℝ × ℝ → ℝ) : Prop :=
  Continuous T ∧ ∀ Φ, CF F Φ → ∀ s, Sq s → ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ t0, 0 ≤ t0 →
    Enc c Φ v s S t0 → 2 ^ 20 / 2 ^ c.h ≤ T s ∧ (∀ σ ∈ Icc 0 (T s), Φ (t0 + σ) v ∈ Box) ∧
      Enc c Φ v s S' (t0 + T s)

lemma Good.comp {F : Fd} {c : Cfg} {S S' S'' : St} {T T' : ℝ × ℝ → ℝ} (h : Good F c S S' T) (h' : Good F c S' S'' T') :
    Good F c S S'' (fun s => T s + T' s) := by
  refine ⟨h.1.add h'.1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
  have hp : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  obtain ⟨b1, b2, b3⟩ := h'.2 Φ C s hs v hv (t0 + T s) (by linarith) a3
  refine ⟨by linarith, fun σ hσ => ?_, by rw [← add_assoc]; exact b3⟩
  by_cases h1 : σ ≤ T s
  · exact a2 σ ⟨hσ.1, h1⟩
  · have := b2 (σ - T s) ⟨by linarith, by linarith [hσ.2]⟩
    rwa [show t0 + T s + (σ - T s) = t0 + σ by ring] at this

/-- there is a continuous arrival time -/
def Goes (F : Fd) (c : Cfg) (S S' : St) : Prop := ∃ T, Good F c S S' T

lemma Goes.trans {F : Fd} {c : Cfg} {S S' S'' : St} (h : Goes F c S S') (h' : Goes F c S' S'') : Goes F c S S'' := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  exact ⟨_, h.comp h'⟩
end Chem

namespace Chem

def smod (r M : ℤ) : ℤ := (r + M / 2) % M - M / 2

/-- Horner evaluation of a curve along a packed polynomial, with an error bound -/
def hor (c : Cfg) (S : ℤ) : List ℤ → ℤ × ℕ × Bool
  | [] => (0, 0, nok c.w c.m c.V 0)
  | g :: l =>
    let r := hor c S l
    let P := r.1 * S
    let W := rnd c.w (ones c.w (c.a * c.b)) c.V c.q P + g
    let R := P - 2 ^ c.q * (W - g)
    (W, 2 * r.2.1 + nv c.w c.UU R / 2 ^ c.q + 1, r.2.2 && nok c.w c.m c.V W && nok c.w c.m c.UU R &&
      decide (8 * ((nv c.w c.V r.1 : ℤ) * nv c.w c.V S + 2 ^ c.q * (nv c.w c.V W + |g|)) ≤ 2 ^ c.w))

/-- a curve `Z = γ(Y)`, given by a polynomial in `κ (Y - C)` -/
structure Crv where
  C : ℤ
  k : ℕ
  G : List ℤ

/-- distance between the packed graph `(y, z)` and the curve -/
def strip (c : Cfg) (g : Crv) (y z : ℤ) : ℕ × Bool :=
  let S := g.k * (y - g.C)
  let r := hor c S g.G
  let R := z - r.1
  (nv c.w c.V R + r.2.1, r.2.2 && nok c.w c.m c.V y && nok c.w c.m c.V z && nok c.w c.m c.V S &&
    nok c.w c.m c.V R && decide (nv c.w c.V S ≤ 2 * 2 ^ c.q) &&
    decide (8 * ((nv c.w c.V z : ℤ) + nv c.w c.V r.1) ≤ 2 ^ c.w) &&
    decide (8 * (g.k * ((nv c.w c.V y : ℤ) + |g.C|)) ≤ 2 ^ c.w))

/-- size and Lipschitz bounds of a curve on `|ξ| ≤ 3` -/
def lp : List ℤ → ℕ × ℕ
  | [] => (0, 0)
  | g :: l => let r := lp l; (g.natAbs + 3 * r.1, r.1 + 3 * r.2)

/-- value at `s1 = σ` (`σ = ±1`): centre and radius -/
def edge (c : Cfg) (y σ : ℤ) : ℤ × ℕ × Bool :=
  let M := 2 ^ c.w - σ
  let Y0 := smod y (2 ^ (c.w * c.a))
  let p := smod Y0 M
  let K := (Y0 - p) / M
  let R := y - p - M * K
  (p, nv c.w c.UU R, nok c.w c.m c.V y && nok c.w c.m c.V K && nok c.w c.m c.UU R &&
    decide (8 * ((nv c.w c.V y : ℤ) + |p| + 2 * nv c.w c.V K) ≤ 2 ^ c.w))

/-- lower and upper bound of a packed polynomial -/
def lo (c : Cfg) (r : ℤ) : ℤ := cen c.w r - nv c.w c.UU (r - cen c.w r)
def hi (c : Cfg) (r : ℤ) : ℤ := cen c.w r + nv c.w c.UU (r - cen c.w r)

/-- the field on the section `x = 1`, packed -/
def Row.sec (r : Row) (Q y z : ℤ) : ℤ := r.hz Q Q y z (Q * Q) (Q * y) (Q * z) (y * y) (y * z) (z * z)

/-- rough bounds for the coordinates and the field on the section -/
def bnd (F : Fd) (c : Cfg) (y z : ℤ) : Bool :=
  let Q : ℤ := 2 ^ c.q
  let M : ℤ := nv c.w c.V y + nv c.w c.V z + Q
  let D : ℤ := F.d * (Q * Q)
  nok c.w c.m c.V y && nok c.w c.m c.V z && okx c.w c.m c.UU y && okx c.w c.m c.UU z &&
  (okx c.w c.m c.UU (F.f0.sec Q y z) && okx c.w c.m c.UU (F.f1.sec Q y z) && okx c.w c.m c.UU (F.f2.sec Q y z)) &&
  decide (8 * ((F.S : ℤ) * ((M + Q) * (M + Q)) + M) ≤ 2 ^ c.w) &&
  (decide (Q ≤ 50 * lo c y) && decide (10 * hi c y ≤ 78 * Q) && decide (Q ≤ 50 * lo c z) && decide (10 * hi c z ≤ 78 * Q)) &&
  (decide (50 * D ≤ 100 * lo c (F.f0.sec Q y z)) && decide (hi c (F.f0.sec Q y z) ≤ 7 * D)) &&
  (decide (-(7 * D) ≤ lo c (F.f1.sec Q y z)) && decide (hi c (F.f1.sec Q y z) ≤ 7 * D)) &&
  (decide (-(7 * D) ≤ lo c (F.f2.sec Q y z)) && decide (hi c (F.f2.sec Q y z) ≤ 7 * D))

/-- the starting box: `x = 1`, `y = cI + rI s₁`, `z = z'(s₁) + dI s₂` -/
structure Bx where
  cI : ℤ
  rI : ℕ
  dI : ℕ

def Bx.z' (c : Cfg) (b : Bx) (S : St) : ℤ := S.z - b.dI * 2 ^ (c.w * c.a)

def iniOk (F : Fd) (c : Cfg) (b : Bx) (S : St) : Bool :=
  let z' := b.z' c S
  let V0 := allow c.w c.a c.D 1
  S.x == 2 ^ c.q && S.y == b.cI + b.rI * 2 ^ c.w && nok c.w c.m c.V S.x && nok c.w c.m c.V S.y &&
  nok c.w c.m c.V S.z && nok c.w c.m V0 z' && nok c.w c.m c.V z' && decide (0 < b.rI) && decide (0 < b.dI) &&
  decide (8 * (|b.cI| + b.rI) ≤ 2 ^ c.w) && decide (8 * ((nv c.w V0 z' : ℤ) + b.dI) ≤ 2 ^ c.w) &&
  decide (8 * (2 : ℤ) ^ c.q ≤ 2 ^ c.w) && bnd F c S.y S.z && decide (1 ≤ c.D) && decide (1 ≤ c.J)

/-- the starting box of configuration `c` lies around the curve `g` -/
def cmpt (c : Cfg) (b : Bx) (S : St) (g : Crv) (B0 : ℕ) : Bool :=
  let r := strip c g S.y (b.z' c S)
  r.2 && decide (r.1 ≤ B0)

/-- distance of the end point to the section -/
def exn (c : Cfg) (S : St) : ℕ := nv c.w c.UU (S.x - 2 ^ c.q) + S.e1

/-- factor between the distance to the section and the error it causes -/
def kq (F : Fd) (c : Cfg) (S : St) : ℕ :=
  if 3 * (F.d * (2 ^ c.q * 2 ^ c.q) : ℤ) ≤ lo c (F.f0.sec (2 ^ c.q) S.y S.z) then 4 else 23

/-- end checks of a run: `x` close to one, `z` close to the curve -/
def finOk (F : Fd) (c : Cfg) (S : St) (g : Crv) (B0 d : ℕ) : Bool :=
  let r := strip c g S.y S.z
  let ex := exn c S
  let κ := kq F c S
  nok c.w c.m c.V S.x && nok c.w c.m c.UU (S.x - 2 ^ c.q) &&
  decide (8 * ((nv c.w c.V S.x : ℤ) + 2 ^ c.q) ≤ 2 ^ c.w) &&
  r.2 && bnd F c S.y S.z &&
  decide (2000000 * ex ≤ 2 ^ c.q) && decide (10000 * S.e2 ≤ 2 ^ c.q) &&
  decide (10000 * S.e3 ≤ 2 ^ c.q) &&
  decide (r.1 + S.e3 + κ * ex + ((lp g.G).2 * g.k * (S.e2 + κ * ex)) / 2 ^ c.q + 1 + B0 ≤ d)

/-- the image stretches over the target box -/
def cov (c : Cfg) (S : St) (b : Bx) : Bool :=
  let p := edge c S.y 1
  let n := edge c S.y (-1)
  let mg : ℤ := S.e2 + 23 * exn c S
  p.2.2 && n.2.2 &&
  ((decide (n.1 + n.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ p.1 - p.2.1 - mg)) ||
   (decide (p.1 + p.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ n.1 - n.2.1 - mg)))
end Chem

namespace Chem
open Set Filter Topology

/-- close to the section `x = 1`, with rough bounds on the coordinates and the field -/
structure Nr (F : Fd) (w : Fin 3 → ℝ) : Prop where
  x : |w 0 - 1| ≤ 5 / 10000000
  b : ∀ i, 1 / 100 ≤ w i ∧ w i ≤ 79 / 10
  s : 48 / 100 ≤ pf F w 0
  m : ∀ i, |pf F w i| ≤ 8

noncomputable def rh : ℝ := 1 / 800000

variable {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w : Fin 3 → ℝ}

lemma pf_lip (hF : FdOk F) {v w : Fin 3 → ℝ} (hv : v ∈ Box) (hw : w ∈ Box) {D : ℝ} (h : ∀ i, |v i - w i| ≤ D)
    (i : Fin 3) : |pf F v i - pf F w i| ≤ 64 * D := by
  rw [mem_Box] at hv hw
  have h1 := row_lip (F.row i) (hv 0) (hv 1) (hv 2) (hw 0) (hw 1) (hw 2) (h 0) (h 1) (h 2)
  have hD : 0 ≤ D := (abs_nonneg _).trans (h 0)
  simp only [pf]
  rw [← sub_div, abs_div, abs_of_pos hF.d, div_le_iff₀ hF.d]
  refine h1.trans ?_
  have := hF.s i
  calc ((F.row i).sz : ℝ) * (32 * D) ≤ 2 * F.d * (32 * D) := by gcongr
    _ = _ := by ring

lemma Nr.near (C : CF F Φ) (h : Nr F w) {t : ℝ} (ht : |t| ≤ rh) :
    Φ t w ∈ Box ∧ 2 / 5 ≤ cfld F (Φ t w) 0 ∧ ∀ i, |cfld F (Φ t w) i| ≤ 9 := by
  have hm : ∀ i, |Φ t w i - w i| ≤ 7 / 10000 := by
    intro i
    have := C.move w 0 t i
    rw [C.F.zero, sub_zero] at this
    unfold rh at ht
    linarith
  have hw : w ∈ Box := mem_Box.2 fun i => ⟨by linarith [(h.b i).1], by linarith [(h.b i).2]⟩
  have hB : Φ t w ∈ Box := mem_Box.2 fun i => by
    have := abs_le.1 (hm i)
    exact ⟨by linarith [(h.b i).1], by linarith [(h.b i).2]⟩
  have hl := pf_lip C.o hB hw hm
  rw [cfld_eq hB]
  refine ⟨hB, ?_, fun i => ?_⟩
  · have := abs_le.1 (hl 0); linarith [h.s]
  · have h1 := abs_le.1 (hl i); have h2 := abs_le.1 (h.m i)
    exact abs_le.2 ⟨by linarith, by linarith⟩

lemma slope_ge {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) {r c : ℝ}
    (h : ∀ t, |t| ≤ r → c ≤ g' t) {s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) (hst : s ≤ t) :
    c * (t - s) ≤ g t - g s := by
  refine (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) s (abs_le.1 hs) t
    (abs_le.1 ht) hst
  rw [(hg x).deriv]
  have hx' : x ∈ Icc (-r) r := interior_subset hx
  exact h x (abs_le.2 hx')

lemma Nr.mono (C : CF F Φ) (h : Nr F w) {s t : ℝ} (hs : |s| ≤ rh) (ht : |t| ≤ rh) :
    |t - s| ≤ 5 / 2 * |Φ t w 0 - Φ s w 0| := by
  have key : ∀ s t, |s| ≤ rh → |t| ≤ rh → s ≤ t → t - s ≤ 5 / 2 * (Φ t w 0 - Φ s w 0) := by
    intro s t hs ht hst
    have := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) hs ht hst
    linarith
  rcases le_total s t with h1 | h1
  · rw [abs_of_nonneg (by linarith)]
    have := le_abs_self (Φ t w 0 - Φ s w 0)
    linarith [key s t hs ht h1]
  · rw [abs_of_nonpos (by linarith)]
    have := neg_abs_le (Φ t w 0 - Φ s w 0)
    linarith [key t s ht hs h1]

lemma Nr.cross (C : CF F Φ) (h : Nr F w) : ∃ t, |t| ≤ 5 / 2 * |w 0 - 1| ∧ |t| ≤ rh ∧ Φ t w 0 = 1 := by
  have hx := h.x
  set e := |w 0 - 1| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have her : 5 / 2 * e ≤ rh := by unfold rh; linarith
  have a1 : |5 / 2 * e| ≤ rh := by rw [abs_of_nonneg (by linarith)]; exact her
  have a2 : |-(5 / 2 * e)| ≤ rh := by rw [abs_neg]; exact a1
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have b1 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a0 a1 (by linarith)
  have b2 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a2 a0 (by linarith)
  rw [C.F.zero] at b1 b2
  have hc : Continuous fun t => Φ t w 0 :=
    continuous_iff_continuousAt.2 fun t => (C.comp w t 0).continuousAt
  have h1 := abs_le.1 (le_of_eq he.symm)
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc (show -(5 / 2 * e) ≤ 5 / 2 * e by linarith) hc.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨t, abs_le.2 ht, (abs_le.2 ht).trans her, h2⟩

lemma Nr.shift (C : CF F Φ) (h : Nr F w) {t : ℝ} (ht : |t| ≤ rh) (i : Fin 3) :
    |Φ t w i - w i| ≤ 9 * |t| := by
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have := (convex_Icc (-rh) rh).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => Φ τ w i) (C := 9) (fun x _ => (C.comp w x i).hasDerivWithinAt)
    (fun x hx => (h.near C (abs_le.2 hx)).2.2 i) (abs_le.1 a0) (abs_le.1 ht)
  simpa [C.F.zero] using this

/-- a faster crossing gives a smaller correction -/
lemma Nr.fast (C : CF F Φ) (h : Nr F w) (h3 : 298 / 100 ≤ pf F w 0) {t : ℝ} (ht : |t| ≤ rh) :
    29 / 10 * |t| ≤ |Φ t w 0 - w 0| := by
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have lw : ∀ t, |t| ≤ rh → 29 / 10 ≤ cfld F (Φ t w) 0 := by
    intro t ht
    have hB := (h.near C ht).1
    have hm : ∀ i, |Φ t w i - w i| ≤ 7 / 10000 := by
      intro i
      have := C.move w 0 t i
      rw [C.F.zero, sub_zero] at this
      unfold rh at ht
      linarith
    have hw : w ∈ Box := mem_Box.2 fun i => ⟨by linarith [(h.b i).1], by linarith [(h.b i).2]⟩
    rw [cfld_eq hB]
    linarith [(abs_le.1 (pf_lip C.o hB hw hm 0)).1]
  rcases le_total 0 t with h1 | h1
  · have := slope_ge (fun t => C.comp w t 0) lw a0 ht h1
    rw [C.F.zero, sub_zero] at this
    rw [abs_of_nonneg h1]; exact this.trans (le_abs_self _)
  · have := slope_ge (fun t => C.comp w t 0) lw ht a0 h1
    rw [C.F.zero, zero_sub] at this
    rw [abs_of_nonpos h1, abs_sub_comm]; exact this.trans (le_abs_self _)

/-- the small correction which brings `w` exactly to the section -/
noncomputable def th (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (w : Fin 3 → ℝ) : ℝ :=
  open Classical in if h : ∃ t, |t| ≤ rh ∧ Φ t w 0 = 1 then h.choose else 0

lemma th_spec (C : CF F Φ) (h : Nr F w) : |th Φ w| ≤ 5 / 2 * |w 0 - 1| ∧ |th Φ w| ≤ rh ∧ Φ (th Φ w) w 0 = 1 := by
  obtain ⟨t, h1, h2, h3⟩ := h.cross C
  have hex : ∃ t, |t| ≤ rh ∧ Φ t w 0 = 1 := ⟨t, h2, h3⟩
  have hs : |th Φ w| ≤ rh ∧ Φ (th Φ w) w 0 = 1 := by
    unfold th; rw [dif_pos hex]; exact hex.choose_spec
  have := h.mono C hs.1 h2
  rw [h3, hs.2, sub_self, abs_zero, mul_zero] at this
  have h4 : t = th Φ w := sub_eq_zero.1 (abs_nonpos_iff.1 this)
  exact ⟨h4 ▸ h1, hs⟩

lemma th_cont (C : CF F Φ) {Y : Type*} [TopologicalSpace Y] {A : Set Y} {f : Y → Fin 3 → ℝ}
    (hf : ContinuousOn f A) (h : ∀ y ∈ A, Nr F (f y)) : ContinuousOn (fun y => th Φ (f y)) A := by
  intro y0 hy0
  have h0 := th_spec C (h y0 hy0)
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : ContinuousOn (fun y => 5 / 2 * |1 - Φ (th Φ (f y0)) (f y) 0|) A := by
    have := (continuous_apply (0 : Fin 3)).comp_continuousOn (C.F.contOn (s := A)
      (continuousOn_const (c := th Φ (f y0))) hf)
    exact continuousOn_const.mul (continuousOn_const.sub this).abs
  have h1 := hg y0 hy0
  rw [ContinuousWithinAt] at h1
  simp only [h0.2.2, sub_self, abs_zero, mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h2 := th_spec C (h y hy)
  have := (h y hy).mono C h0.2.1 h2.2.1
  rwa [h2.2.2] at this
end Chem

namespace Chem
open Set

/-! curves -/

noncomputable def hr (ξ : ℝ) : List ℤ → ℝ
  | [] => 0
  | g :: l => g + ξ * hr ξ l

/-- the curve, in units `2^-q` -/
noncomputable def gam (g : Crv) (Q Y : ℝ) : ℝ := hr (g.k * (Y - g.C) / Q) g.G

lemma lp_sound {ξ ξ' : ℝ} (h : |ξ| ≤ 3) (h' : |ξ'| ≤ 3) : ∀ l : List ℤ, |hr ξ l| ≤ (lp l).1 ∧
    |hr ξ' l| ≤ (lp l).1 ∧ |hr ξ l - hr ξ' l| ≤ (lp l).2 * |ξ - ξ'|
  | [] => by simp [hr, lp]
  | g :: l => by
    obtain ⟨h1, h2, h3⟩ := lp_sound h h' l
    have hg : |(g : ℝ)| = (g.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    simp only [hr, lp]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [hg, abs_mul]; gcongr
    · refine (abs_add_le _ _).trans ?_
      rw [hg, abs_mul]; gcongr
    · rw [show (g : ℝ) + ξ * hr ξ l - (g + ξ' * hr ξ' l) = (ξ - ξ') * hr ξ l + ξ' * (hr ξ l - hr ξ' l) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 : |ξ - ξ'| * |hr ξ l| ≤ |ξ - ξ'| * (lp l).1 := by gcongr
      have a2 : |ξ'| * |hr ξ l - hr ξ' l| ≤ 3 * ((lp l).2 * |ξ - ξ'|) := by gcongr
      linarith

variable {c : Cfg} {s : ℝ × ℝ}

lemma h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- the evaluation point used for the end checks -/
noncomputable abbrev Cfg.p0 (c : Cfg) (hc : CfgOk c) (s : ℝ × ℝ) (hs : Sq s) : Pt := c.pt hc s hs 0 h01

lemma Cfg.rv (hc : CfgOk c) (hs : Sq s) {r : ℤ} (h : nok c.w c.m c.V r = true) :
    Rp (c.p0 hc s hs) c.D c.J (nv c.w c.V r) r (c.val s r) := (Cfg.rpV hc hs h01 h).1

lemma Cfg.val_abs (hc : CfgOk c) (hs : Sq s) {r : ℤ} (h : nok c.w c.m c.V r = true) :
    |c.val s r| ≤ nv c.w c.V r := by
  have := vl_abs (Cfg.szV hc hs h01) h
  exact this

lemma Cfg.val_eq (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : nok c.w c.m c.V r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) : c.val s r = v := by
  have := vl_eq0 (Cfg.szV hc hs h01) h hr hM
  exact this.symm

lemma Cfg.uu_abs (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : nok c.w c.m c.UU r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) : |v| ≤ nv c.w c.UU r := by
  have := hr.abs_le (Cfg.szU hc hs h01) h hM
  exact this

lemma Cfg.uu_cen (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : okx c.w c.m c.UU r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) :
    |v - cen c.w r| ≤ nv c.w c.UU (r - cen c.w r) := by
  have := hr.cen_le (Cfg.szU hc hs h01) h hM
  exact this

lemma hor_sound (hc : CfgOk c) (hs : Sq s) {S : ℤ} (hS : nok c.w c.m c.V S = true)
    (hx : |c.val s S / 2 ^ c.q| ≤ 2) : ∀ l : List ℤ, (hor c S l).2.2 = true →
    nok c.w c.m c.V (hor c S l).1 = true ∧
    |hr (c.val s S / 2 ^ c.q) l - c.val s (hor c S l).1| ≤ (hor c S l).2.1
  | [], h => by
    refine ⟨h, ?_⟩
    have : c.val s 0 = 0 := by
      have := Cfg.val_eq hc hs (r := 0) h (Rp.const _ 0) (by simp)
      simpa using this
    simp [hor, hr, this]
  | g :: l, h => by
    have hD := hc.D; have hJ := hc.J
    simp only [hor, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨k1, k2⟩ := hor_sound hc hs hS hx l h1
    refine ⟨h2, ?_⟩
    generalize (hor c S l).1 = W' at *
    generalize (hor c S l).2.1 = e' at *
    generalize rnd c.w (ones c.w (c.a * c.b)) c.V c.q (W' * S) + g = W at *
    have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
    have r1 := (Cfg.rv hc hs k1).mul (Cfg.rv hc hs hS) (by show c.D + c.D < c.a; omega)
      (by show c.J + c.J < c.b; omega)
    have r2 := (((Cfg.rv hc hs h2).sub ((Rp.const _ g).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl)).smul
      (2 ^ c.q)).mono (D' := c.D + c.D) (J' := c.J + c.J) (by omega) (by omega) le_rfl
    have r3 := Cfg.uu_abs hc hs h3 (r1.sub r2) (by
      rw [abs_of_nonneg (by positivity)]; exact h4)
    push_cast at r3
    set ρ := nv c.w c.UU (W' * S - 2 ^ c.q * (W - g)) with hρ
    have r4 : |c.val s W' * (c.val s S / 2 ^ c.q) + g - c.val s W| ≤ (ρ / 2 ^ c.q : ℕ) + 1 := by
      have e1 : c.val s W' * (c.val s S / 2 ^ c.q) + g - c.val s W =
          (c.val s W' * c.val s S - 2 ^ c.q * (c.val s W - g)) / 2 ^ c.q := by field_simp; ring
      rw [e1, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
      refine r3.trans ?_
      have := Nat.lt_div_mul_add (a := ρ) (b := 2 ^ c.q) (by positivity)
      have h5 : (ρ : ℝ) ≤ ((ρ / 2 ^ c.q : ℕ) : ℝ) * 2 ^ c.q + 2 ^ c.q := by exact_mod_cast this.le
      linarith
    simp only [hr]
    have e2 : (g : ℝ) + c.val s S / 2 ^ c.q * hr (c.val s S / 2 ^ c.q) l - c.val s W =
        c.val s S / 2 ^ c.q * (hr (c.val s S / 2 ^ c.q) l - c.val s W') +
        (c.val s W' * (c.val s S / 2 ^ c.q) + g - c.val s W) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |c.val s S / 2 ^ c.q| * |hr (c.val s S / 2 ^ c.q) l - c.val s W'| ≤ 2 * e' := by gcongr
    push_cast at r4 ⊢
    linarith

lemma strip_sound (hc : CfgOk c) (hs : Sq s) {g : Crv} {y z : ℤ} (h : (strip c g y z).2 = true) :
    |c.val s z - gam g (2 ^ c.q) (c.val s y)| ≤ (strip c g y z).1 ∧
      |g.k * (c.val s y - g.C) / 2 ^ c.q| ≤ 2 := by
  simp only [strip, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hy⟩, hz⟩, hS⟩, hR⟩, h2⟩, h3⟩, h4⟩ := h
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have vS : c.val s (g.k * (y - g.C)) = g.k * (c.val s y - g.C) := by
    have := Cfg.val_eq hc hs hS (((Cfg.rv hc hs hy).sub ((Rp.const _ g.C).mono (Nat.zero_le _)
      (Nat.zero_le _) le_rfl)).smul g.k) (by
        rw [abs_of_nonneg (by positivity)]; exact h4)
    simpa using this
  have hx : |c.val s (g.k * (y - g.C)) / 2 ^ c.q| ≤ 2 := by
    rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    exact (Cfg.val_abs hc hs hS).trans (by exact_mod_cast h2)
  obtain ⟨k1, k2⟩ := hor_sound hc hs hS hx g.G h1
  have vR := Cfg.val_eq hc hs hR ((Cfg.rv hc hs hz).sub (Cfg.rv hc hs k1)) h3
  have vR' := Cfg.val_abs hc hs hR
  rw [vR] at vR'
  rw [vS] at hx k2
  refine ⟨?_, hx⟩
  unfold gam
  push_cast
  rw [abs_le] at *
  constructor <;> linarith

lemma edge_sound (hc : CfgOk c) (hs : Sq s) {y σ : ℤ} (h : (edge c y σ).2.2 = true) (h1 : s.1 = σ)
    (hσ : |σ| ≤ 1) : |c.val s y - (edge c y σ).1| ≤ (edge c y σ).2.1 := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨hy, hK⟩, hR⟩, h2⟩ := h
  generalize smod (smod y (2 ^ (c.w * c.a))) (2 ^ c.w - σ) = p at *
  generalize (smod y (2 ^ (c.w * c.a)) - p) / (2 ^ c.w - σ) = K at *
  have hD := hc.D; have hJ := hc.J
  by_cases hD1 : 1 + c.D < c.a
  · have r1 := (((Rp.fst (c.p0 hc s hs)).sub ((Rp.const _ σ).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl))).mul
      (Cfg.rv hc hs hK) hD1 (by show 0 + c.J < c.b; omega)
    have r2 := ((Cfg.rv hc hs hy).sub ((Rp.const _ p).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl)).mono
      (D' := 1 + c.D) (J' := 0 + c.J) (by omega) (by omega) le_rfl
    have hKn : (0 : ℤ) ≤ nv c.w c.V K := by positivity
    have r3 := Cfg.uu_abs hc hs hR (r2.sub r1) (by nlinarith)
    have e : (c.p0 hc s hs).s1 = σ := h1
    rw [e, sub_self, zero_mul, sub_zero] at r3
    exact r3
  · exfalso
    have := hc.a
    omega

lemma lohi (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : okx c.w c.m c.UU r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) : (lo c r : ℝ) ≤ v ∧ v ≤ hi c r := by
  have a := abs_le.1 (Cfg.uu_cen hc hs h hr hM)
  unfold lo hi
  push_cast
  exact ⟨by linarith [a.1], by linarith [a.2]⟩

/-- rough bounds for the coordinates and the field on the section -/
structure BD (F : Fd) (Q y z : ℝ) : Prop where
  hy : Q / 50 ≤ y ∧ y ≤ 78 / 10 * Q
  hz : Q / 50 ≤ z ∧ z ≤ 78 / 10 * Q
  s : 1 / 2 * (F.d * (Q * Q)) ≤ (F.row 0).hom Q Q y z
  m : ∀ i, |(F.row i).hom Q Q y z| ≤ 7 * (F.d * (Q * Q))

lemma bnd_sound {F : Fd} (hc : CfgOk c) (hs : Sq s) {y z : ℤ} (h : bnd F c y z = true) :
    BD F (2 ^ c.q) (c.val s y) (c.val s z) := by
  simp only [bnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hz⟩, oy⟩, oz⟩, ⟨o0, o1⟩, o2⟩, hM⟩, ⟨⟨y1, y2⟩, z1⟩, z2⟩, a1, a2⟩, b1, b2⟩, c1, c2⟩ := h
  have hD := hc.D; have hJ := hc.J
  have ny : (0 : ℤ) ≤ nv c.w c.V y := by positivity
  have nz : (0 : ℤ) ≤ nv c.w c.V z := by positivity
  have hQ0 : (0 : ℤ) ≤ 2 ^ c.q := by positivity
  generalize hMM : (nv c.w c.V y : ℤ) + nv c.w c.V z + 2 ^ c.q = M at *
  have hS0 : (0 : ℤ) ≤ (F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) := mul_nonneg (by positivity) (mul_self_nonneg _)
  have hM0 : 0 ≤ M := by linarith
  have rQ : Rp (c.p0 hc s hs) c.D c.J M (2 ^ c.q) (2 ^ c.q : ℝ) := by
    have := (Rp.const (c.p0 hc s hs) (2 ^ c.q)).mono (D' := c.D) (J' := c.J) (M' := M) (Nat.zero_le _)
      (Nat.zero_le _) (by rw [abs_of_nonneg hQ0]; linarith)
    push_cast at this; exact this
  have ry := (Cfg.rv hc hs hy).mono (M' := M) le_rfl le_rfl (by linarith)
  have rz := (Cfg.rv hc hs hz).mono (M' := M) le_rfl le_rfl (by linarith)
  have hr : ∀ i : Fin 3, okx c.w c.m c.UU ((F.row i).sec (2 ^ c.q) y z) = true →
      (lo c ((F.row i).sec (2 ^ c.q) y z) : ℝ) ≤ (F.row i).hom (2 ^ c.q) (2 ^ c.q) (c.val s y) (c.val s z) ∧
      (F.row i).hom (2 ^ c.q) (2 ^ c.q) (c.val s y) (c.val s z) ≤ hi c ((F.row i).sec (2 ^ c.q) y z) := by
    intro i ho
    have h1 := rQ.row (F.row i) hQ0 ry rz (by show c.D + c.D < c.a; omega) (by show c.J + c.J < c.b; omega)
    have k1 : ((F.row i).sz : ℤ) ≤ F.S := by exact_mod_cast F.S_le i
    have k2 : ((F.row i).sz : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) ≤
        (F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) := by gcongr
    have h2 := lohi hc hs ho h1 (by linarith)
    push_cast at h2
    exact h2
  have r0 := hr 0 o0
  have r1 := hr 1 o1
  have r2 := hr 2 o2
  have ly := lohi hc hs oy ry (by linarith)
  have lz := lohi hc hs oz rz (by linarith)
  have c' : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have y1 := c' y1; have y2 := c' y2; have z1 := c' z1; have z2 := c' z2
  have a1 := c' a1; have a2 := c' a2; have b1 := c' b1; have b2 := c' b2; have c1 := c' c1; have c2 := c' c2
  change ((_ : ℤ) : ℝ) ≤ ((100 * lo c ((F.row 0).sec (2 ^ c.q) y z) : ℤ) : ℝ) at a1
  change ((hi c ((F.row 0).sec (2 ^ c.q) y z) : ℤ) : ℝ) ≤ _ at a2
  change _ ≤ ((lo c ((F.row 1).sec (2 ^ c.q) y z) : ℤ) : ℝ) at b1
  change ((hi c ((F.row 1).sec (2 ^ c.q) y z) : ℤ) : ℝ) ≤ _ at b2
  change _ ≤ ((lo c ((F.row 2).sec (2 ^ c.q) y z) : ℤ) : ℝ) at c1
  change ((hi c ((F.row 2).sec (2 ^ c.q) y z) : ℤ) : ℝ) ≤ _ at c2
  push_cast at y1 y2 z1 z2 a1 a2 b1 b2 c1 c2
  have hDn : (0 : ℝ) ≤ F.d * (2 ^ c.q * 2 ^ c.q) := by positivity
  refine ⟨⟨by linarith [ly.1], by linarith [ly.2]⟩, ⟨by linarith [lz.1], by linarith [lz.2]⟩, by linarith [r0.1], fun i => ?_⟩
  fin_cases i
  · show |(F.row 0).hom _ _ _ _| ≤ _
    exact abs_le.2 ⟨by linarith [r0.1], by linarith [r0.2]⟩
  · show |(F.row 1).hom _ _ _ _| ≤ _
    exact abs_le.2 ⟨by linarith [r1.1], by linarith [r1.2]⟩
  · show |(F.row 2).hom _ _ _ _| ≤ _
    exact abs_le.2 ⟨by linarith [r2.1], by linarith [r2.2]⟩

/-- lower bound for the crossing speed -/
lemma bnd_lo {F : Fd} (hc : CfgOk c) (hs : Sq s) {y z : ℤ} (h : bnd F c y z = true) :
    (lo c (F.f0.sec (2 ^ c.q) y z) : ℝ) ≤ (F.row 0).hom (2 ^ c.q) (2 ^ c.q) (c.val s y) (c.val s z) := by
  simp only [bnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hz⟩, oy⟩, oz⟩, ⟨o0, o1⟩, o2⟩, hM⟩, ⟨⟨y1, y2⟩, z1⟩, z2⟩, a1, a2⟩, b1, b2⟩, c1, c2⟩ := h
  have hD := hc.D; have hJ := hc.J
  have ny : (0 : ℤ) ≤ nv c.w c.V y := by positivity
  have nz : (0 : ℤ) ≤ nv c.w c.V z := by positivity
  have hQ0 : (0 : ℤ) ≤ 2 ^ c.q := by positivity
  generalize hMM : (nv c.w c.V y : ℤ) + nv c.w c.V z + 2 ^ c.q = M at *
  have hS0 : (0 : ℤ) ≤ (F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) := mul_nonneg (by positivity) (mul_self_nonneg _)
  have hM0 : 0 ≤ M := by linarith
  have rQ : Rp (c.p0 hc s hs) c.D c.J M (2 ^ c.q) (2 ^ c.q : ℝ) := by
    have := (Rp.const (c.p0 hc s hs) (2 ^ c.q)).mono (D' := c.D) (J' := c.J) (M' := M) (Nat.zero_le _)
      (Nat.zero_le _) (by rw [abs_of_nonneg hQ0]; linarith)
    push_cast at this; exact this
  have ry := (Cfg.rv hc hs hy).mono (M' := M) le_rfl le_rfl (by linarith)
  have rz := (Cfg.rv hc hs hz).mono (M' := M) le_rfl le_rfl (by linarith)
  have hr : ∀ i : Fin 3, okx c.w c.m c.UU ((F.row i).sec (2 ^ c.q) y z) = true →
      (lo c ((F.row i).sec (2 ^ c.q) y z) : ℝ) ≤ (F.row i).hom (2 ^ c.q) (2 ^ c.q) (c.val s y) (c.val s z) ∧
      (F.row i).hom (2 ^ c.q) (2 ^ c.q) (c.val s y) (c.val s z) ≤ hi c ((F.row i).sec (2 ^ c.q) y z) := by
    intro i ho
    have h1 := rQ.row (F.row i) hQ0 ry rz (by show c.D + c.D < c.a; omega) (by show c.J + c.J < c.b; omega)
    have k1 : ((F.row i).sz : ℤ) ≤ F.S := by exact_mod_cast F.S_le i
    have k2 : ((F.row i).sz : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) ≤
        (F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) := by gcongr
    have h2 := lohi hc hs ho h1 (by linarith)
    push_cast at h2
    exact h2
  exact (hr 0 o0).1
end Chem

namespace Chem
open Set

/-- value of the first-variable part of `z` -/
noncomputable def Cfg.v0 (c : Cfg) (r : ℤ) (s1 : ℝ) : ℝ :=
  ev c.a c.b s1 0 0 (dig c.w (c.a * 1) (allow c.w c.a c.D 1) r)

lemma Cfg.v0_cont (c : Cfg) (r : ℤ) : Continuous (c.v0 r) := by
  unfold Cfg.v0 ev mon; fun_prop

noncomputable def Q (c : Cfg) : ℝ := 2 ^ c.q

/-- the starting box -/
noncomputable def chart (c : Cfg) (b : Bx) (S : St) (s : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1, (b.cI + b.rI * s.1) / Q c, (c.v0 (b.z' c S) s.1 + b.dI * s.2) / Q c]

noncomputable def inv (c : Cfg) (b : Bx) (S : St) (p : Fin 3 → ℝ) : ℝ × ℝ :=
  ((Q c * p 1 - b.cI) / b.rI, (Q c * p 2 - c.v0 (b.z' c S) ((Q c * p 1 - b.cI) / b.rI)) / b.dI)

lemma Q_pos (c : Cfg) : 0 < Q c := by unfold Q; positivity

lemma chart_cont (c : Cfg) (b : Bx) (S : St) : Continuous (chart c b S) := by
  refine continuous_pi fun i => ?_
  have := c.v0_cont (b.z' c S)
  fin_cases i <;> simp only [chart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

lemma inv_cont (c : Cfg) (b : Bx) (S : St) : Continuous (inv c b S) := by
  have := c.v0_cont (b.z' c S)
  unfold inv; fun_prop

lemma Sq_compact : IsCompact {s : ℝ × ℝ | Sq s} := by
  have : {s : ℝ × ℝ | Sq s} = Icc (-1) 1 ×ˢ Icc (-1) 1 := by
    ext s; simp only [Sq, abs_le, mem_prod, mem_Icc, mem_ofPred_eq]
  rw [this]; exact isCompact_Icc.prod isCompact_Icc

/-- facts about the starting box -/
structure Ini (F : Fd) (c : Cfg) (b : Bx) (S : St) : Prop where
  hc : CfgOk c
  r : 0 < (b.rI : ℝ)
  d : 0 < (b.dI : ℝ)
  vx : ∀ s, Sq s → c.val s S.x = Q c
  vy : ∀ s, Sq s → c.val s S.y = b.cI + b.rI * s.1
  vz : ∀ s, Sq s → c.val s S.z = c.v0 (b.z' c S) s.1 + b.dI * s.2
  vz' : ∀ s, Sq s → c.val s (b.z' c S) = c.v0 (b.z' c S) s.1
  bd : ∀ s, Sq s → BD F (2 ^ c.q) (c.val s S.y) (c.val s S.z)

lemma ini_of {F : Fd} {c : Cfg} {b : Bx} {S : St} (hc : CfgOk c) (h : iniOk F c b S = true) : Ini F c b S := by
  simp only [iniOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, nx⟩, ny⟩, nz⟩, nz0⟩, nz'⟩, hr⟩, hd⟩, h1⟩, h2⟩, h3⟩, hb⟩, hD⟩, hJ⟩ := h
  have h2D := hc.D
  have h2J := hc.J
  have hw := hc.w
  have key : ∀ s (hs : Sq s), Rp (c.p0 hc s hs) c.D 0 (nv c.w (allow c.w c.a c.D 1) (b.z' c S))
      (b.z' c S) (c.v0 (b.z' c S) s.1) := by
    intro s hs
    have h4 : 0 < c.w := by omega
    have h5 : c.D < c.a := by omega
    have Z : Sz (c.p0 hc s hs) c.m (c.a * 1) (fun i => if i % c.a ≤ c.D then 1 else 0)
        (allow c.w c.a c.D 1) := by
      refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
      have h6 : c.a * 1 ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
      have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have r1 := (Rp.of_nok' (J := 0) Z nz0 (by rw [zero_add]; exact le_rfl)).mono le_rfl le_rfl (min_le_left _ _)
    have e : vl (c.p0 hc s hs) (c.a * 1) (allow c.w c.a c.D 1) (b.z' c S) = c.v0 (b.z' c S) s.1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h6 := (dig_spec Z.msk Z.hm Z.lt nz0).2.1 i hi
      have h7 : i / c.a = 0 := Nat.div_eq_of_lt (by omega)
      have h8 : i / (c.p0 hc s hs).a = 0 := h7
      simp only [mon, h7, h8, Nat.zero_mod, Nat.zero_div, pow_zero]
      rfl
    rwa [e] at r1
  have nn : (0 : ℤ) ≤ nv c.w (allow c.w c.a c.D 1) (b.z' c S) := by positivity
  refine ⟨hc, by exact_mod_cast hr, by exact_mod_cast hd, ?_, ?_, ?_, ?_, fun s hs => bnd_sound hc hs hb⟩
  · intro s hs
    have r1 : Rp (c.p0 hc s hs) 0 0 |(2 : ℤ) ^ c.q| S.x ((2 ^ c.q : ℤ) : ℝ) := by
      rw [hx]; exact Rp.const _ _
    have := Cfg.val_eq hc hs nx r1 (by rwa [abs_of_nonneg (by positivity)])
    rw [this]; unfold Q; push_cast; rfl
  · intro s hs
    have r1 := ((Rp.const (c.p0 hc s hs) b.cI).mono (D' := 1) (J' := 0) (Nat.zero_le _) le_rfl le_rfl).add
      ((Rp.fst (c.p0 hc s hs)).smul b.rI)
    have := Cfg.val_eq hc hs ny (hy ▸ r1) (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ b.rI), mul_one]; exact h1)
    rw [this]; push_cast; rfl
  · intro s hs
    have r1 := ((key s hs).mono (J' := 1) le_rfl (Nat.zero_le _) le_rfl).add
      (((Rp.snd (c.p0 hc s hs)).smul b.dI).mono (D' := c.D) (Nat.zero_le _) le_rfl le_rfl)
    have e : b.z' c S + b.dI * 2 ^ (c.w * c.a) = S.z := by unfold Bx.z'; ring
    have r2 : Rp (c.p0 hc s hs) c.D 1 _ S.z _ := e ▸ r1
    have := Cfg.val_eq hc hs nz r2 (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ b.dI), mul_one]; exact h2)
    rw [this]; push_cast; rfl
  · intro s hs
    exact Cfg.val_eq hc hs nz' (key s hs) (by
      have : (0 : ℤ) ≤ b.dI := by positivity
      linarith)

variable {F : Fd} {c : Cfg} {b : Bx} {S : St} {s : ℝ × ℝ}

lemma inv_chart (I : Ini F c b S) (s : ℝ × ℝ) : inv c b S (chart c b S s) = s := by
  have h1 := Q_pos c; have h2 := I.r; have h3 := I.d
  have e : (Q c * ((b.cI + b.rI * s.1) / Q c) - b.cI) / b.rI = s.1 := by field_simp; ring
  ext
  · simp only [inv, chart, Matrix.cons_val_one, Matrix.cons_val_zero, e]
  · simp only [inv, chart, Matrix.cons_val, e]
    field_simp; ring

lemma chart_inv (I : Ini F c b S) {p : Fin 3 → ℝ} (hp : p 0 = 1) : chart c b S (inv c b S p) = p := by
  have h1 := Q_pos c; have h2 := I.r; have h3 := I.d
  ext i
  fin_cases i
  · simp [chart, hp]
  · simp only [inv, chart, Fin.mk_one, Matrix.cons_val]; field_simp; ring
  · simp only [inv, chart, Fin.reduceFinMk, Matrix.cons_val]; field_simp; ring

lemma chart_vals (I : Ini F c b S) (hs : Sq s) : chart c b S s 0 = 1 ∧
    2 ^ c.q * chart c b S s 1 = c.val s S.y ∧ 2 ^ c.q * chart c b S s 2 = c.val s S.z := by
  have h1 := Q_pos c
  rw [I.vy s hs, I.vz s hs]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [chart, Matrix.cons_val]; unfold Q at *; field_simp
  · simp only [chart, Matrix.cons_val]; unfold Q at *; field_simp

/-- from enclosures to closeness to the section -/
lemma nr_of {F : Fd} (hF : FdOk F) {c : Cfg} {w : Fin 3 → ℝ} {y z e : ℝ} (hx : |w 0 - 1| ≤ 5 / 10000000)
    (b1 : BD F (2 ^ c.q) y z)
    (hy : |2 ^ c.q * w 1 - y| ≤ e) (hz : |2 ^ c.q * w 2 - z| ≤ e) (he : 10000 * e ≤ 2 ^ c.q) : Nr F w := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  generalize (2 : ℝ) ^ c.q = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := b1
  have a0 := abs_le.1 hx
  have a1 := abs_le.1 hy
  have a2 := abs_le.1 hz
  have hb : ∀ i, 1 / 100 ≤ w i ∧ w i ≤ 79 / 10 := by
    intro i
    fin_cases i
    · constructor <;> simp only [Fin.zero_eta] <;> linarith
    · constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> simp only [Fin.mk_one] <;> linarith
    · constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> simp only [Fin.reduceFinMk] <;> linarith
  have hw : w ∈ Box := mem_Box.2 fun i => ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩
  have qy : q * (y / q) = y := by field_simp
  have qz : q * (z / q) = z := by field_simp
  have hu : (![1, y / q, z / q] : Fin 3 → ℝ) ∈ Box := by
    refine mem_Box.2 fun i => ?_
    fin_cases i
    · show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 16
      norm_num
    · show 0 ≤ y / q ∧ y / q ≤ 16
      constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> rw [qy] <;> linarith
    · show 0 ≤ z / q ∧ z / q ≤ 16
      constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> rw [qz] <;> linarith
  have hl := pf_lip hF hw hu (D := 2 / 10000) (fun i => by
    fin_cases i
    · exact hx.trans (by norm_num)
    · show |w 1 - y / q| ≤ _
      refine le_of_mul_le_mul_left ?_ hQ
      rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, mul_sub, qy]; linarith
    · show |w 2 - z / q| ≤ _
      refine le_of_mul_le_mul_left ?_ hQ
      rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, mul_sub, qz]; linarith)
  have hd := hF.d
  have hv : ∀ i, F.d * (q * q) * pf F ![1, y / q, z / q] i = (F.row i).hom q q y z := by
    intro i
    simp only [pf, Row.ev, Row.hom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    try ring
  have hD : 0 < F.d * (q * q) := by positivity
  refine ⟨hx.trans (by norm_num), hb, ?_, fun i => ?_⟩
  · have k1 : 1 / 2 ≤ pf F ![1, y / q, z / q] 0 := by
      refine le_of_mul_le_mul_left ?_ hD
      rw [hv]; linarith
    linarith [(abs_le.1 (hl 0)).1]
  · have k1 : |pf F ![1, y / q, z / q] i| ≤ 7 := by
      refine le_of_mul_le_mul_left ?_ hD
      rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD, hv]; linarith [h6 i]
    have k2 := abs_le.1 k1
    have k3 := abs_le.1 (hl i)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- a lower bound for the crossing speed near the section -/
lemma pf_ge {F : Fd} (hF : FdOk F) {c : Cfg} {w : Fin 3 → ℝ} {y z e : ℝ} (hx : |w 0 - 1| ≤ 5 / 10000000)
    (b1 : BD F (2 ^ c.q) y z)
    (hy : |2 ^ c.q * w 1 - y| ≤ e) (hz : |2 ^ c.q * w 2 - z| ≤ e) (he : 10000 * e ≤ 2 ^ c.q)
    (h7 : 3 * (F.d * (2 ^ c.q * 2 ^ c.q)) ≤ (F.row 0).hom (2 ^ c.q) (2 ^ c.q) y z) : 298 / 100 ≤ pf F w 0 := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  generalize (2 : ℝ) ^ c.q = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := b1
  have a0 := abs_le.1 hx
  have a1 := abs_le.1 hy
  have a2 := abs_le.1 hz
  have hb : ∀ i, 1 / 100 ≤ w i ∧ w i ≤ 79 / 10 := by
    intro i
    fin_cases i
    · constructor <;> simp only [Fin.zero_eta] <;> linarith
    · constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> simp only [Fin.mk_one] <;> linarith
    · constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> simp only [Fin.reduceFinMk] <;> linarith
  have hw : w ∈ Box := mem_Box.2 fun i => ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩
  have qy : q * (y / q) = y := by field_simp
  have qz : q * (z / q) = z := by field_simp
  have hu : (![1, y / q, z / q] : Fin 3 → ℝ) ∈ Box := by
    refine mem_Box.2 fun i => ?_
    fin_cases i
    · show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 16
      norm_num
    · show 0 ≤ y / q ∧ y / q ≤ 16
      constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> rw [qy] <;> linarith
    · show 0 ≤ z / q ∧ z / q ≤ 16
      constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> rw [qz] <;> linarith
  have hl := pf_lip hF hw hu (D := 2 / 10000) (fun i => by
    fin_cases i
    · exact hx.trans (by norm_num)
    · show |w 1 - y / q| ≤ _
      refine le_of_mul_le_mul_left ?_ hQ
      rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, mul_sub, qy]; linarith
    · show |w 2 - z / q| ≤ _
      refine le_of_mul_le_mul_left ?_ hQ
      rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, mul_sub, qz]; linarith)
  have hd := hF.d
  have hv : ∀ i, F.d * (q * q) * pf F ![1, y / q, z / q] i = (F.row i).hom q q y z := by
    intro i
    simp only [pf, Row.ev, Row.hom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    try ring
  have hD : 0 < F.d * (q * q) := by positivity
  have k1 : 3 ≤ pf F ![1, y / q, z / q] 0 := by
    refine le_of_mul_le_mul_left ?_ hD
    rw [hv]; linarith
  linarith [(abs_le.1 (hl 0)).1]

lemma chart_nr (hF : FdOk F) (I : Ini F c b S) (hs : Sq s) : Nr F (chart c b S s) := by
  obtain ⟨h0, h1, h2⟩ := chart_vals I hs
  exact nr_of hF (e := 0) (by rw [h0]; norm_num) (I.bd s hs) (by rw [h1]; simp) (by rw [h2]; simp)
    (by simp)

lemma chart_nonneg (hF : FdOk F) (I : Ini F c b S) (hs : Sq s) (i : Fin 3) : 0 ≤ chart c b S s i := by
  have h := chart_nr hF I hs
  linarith [(h.b i).1]

lemma chart_enc {Φ} (C : CF F Φ) (I : Ini F c b S) (hs : Sq s) : Enc c Φ (chart c b S s) s S 0 := by
  obtain ⟨h0, h1, h2⟩ := chart_vals I hs
  refine ⟨?_, ?_, ?_⟩ <;> rw [C.F.zero]
  · rw [h0, I.vx s hs]; simp [Q]
  · rw [h1]; simp
  · rw [h2]; simp

/-- a run together with its end facts -/
structure Fin' (F : Fd) (c : Cfg) (b : Bx) (S S' : St) (T : ℝ × ℝ → ℝ) (g : Crv) (B0 d ex κ : ℝ) : Prop where
  I : Ini F c b S
  G : Good F c S S' T
  hh : (1 : ℝ) / 20000 ≤ 2 ^ 20 / 2 ^ c.h
  x : ∀ s, Sq s → |c.val s S'.x - 2 ^ c.q| + S'.e1 ≤ ex
  exb : 2000000 * ex ≤ 2 ^ c.q
  e2 : 10000 * (S'.e2 : ℝ) ≤ 2 ^ c.q
  e3 : 10000 * (S'.e3 : ℝ) ≤ 2 ^ c.q
  bd : ∀ s, Sq s → BD F (2 ^ c.q) (c.val s S'.y) (c.val s S'.z)
  kq : κ = 23 ∨ (κ = 4 ∧ ∀ s, Sq s → 3 * (F.d * (2 ^ c.q * 2 ^ c.q)) ≤ (F.row 0).hom (2 ^ c.q) (2 ^ c.q) (c.val s S'.y) (c.val s S'.z))
  st : ∃ r : ℝ, (∀ s, Sq s → |c.val s S'.z - gam g (2 ^ c.q) (c.val s S'.y)| ≤ r ∧
      |g.k * (c.val s S'.y - g.C) / 2 ^ c.q| ≤ 2) ∧
      r + S'.e3 + κ * ex + (lp g.G).2 * g.k * (S'.e2 + κ * ex) / 2 ^ c.q + B0 ≤ d

lemma fin_of {F : Fd} {c : Cfg} {b : Bx} {S S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d : ℕ} (I : Ini F c b S)
    (G : Good F c S S' T) (hh : 2 ^ c.h ≤ 2 ^ 20 * 20000) (h : finOk F c S' g B0 d = true) :
    Fin' F c b S S' T g B0 d (exn c S') (kq F c S') := by
  have hc := I.hc
  simp only [finOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h
  refine ⟨I, G, ?_, ?_, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    fun s hs => bnd_sound hc hs h5, ?_, ⟨(strip c g S'.y S'.z).1, fun s hs => strip_sound hc hs h4, ?_⟩⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ c.h ≤ 2 ^ 20 * 20000 := by exact_mod_cast hh
    linarith
  · intro s hs
    have := Cfg.uu_abs hc hs h2 ((Cfg.rv hc hs h1).sub ((Rp.const _ (2 ^ c.q)).mono (Nat.zero_le _)
      (Nat.zero_le _) le_rfl)) (by rwa [abs_of_nonneg (by positivity)])
    unfold exn
    push_cast at this ⊢
    linarith
  · unfold Chem.kq
    split_ifs with h9
    · refine Or.inr ⟨by norm_num, fun s hs => le_trans ?_ (bnd_lo hc hs h5)⟩
      have := (Int.cast_le (R := ℝ)).2 h9
      push_cast at this; exact this
    · exact Or.inl (by norm_num)
  · have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
    generalize Chem.kq F c S' = κ at *
    generalize exn c S' = ex at *
    have a1 : ((lp g.G).2 : ℝ) * g.k * (S'.e2 + κ * ex) / 2 ^ c.q ≤
        (((lp g.G).2 * g.k * (S'.e2 + κ * ex)) / 2 ^ c.q : ℕ) + 1 := by
      rw [div_le_iff₀ hQ]
      have k3 := Nat.lt_div_mul_add (a := (lp g.G).2 * g.k * (S'.e2 + κ * ex))
        (b := 2 ^ c.q) (by positivity)
      have k4 : (((lp g.G).2 * g.k * (S'.e2 + κ * ex) : ℕ) : ℝ) ≤
        (((lp g.G).2 * g.k * (S'.e2 + κ * ex) / 2 ^ c.q * 2 ^ c.q + 2 ^ c.q : ℕ) : ℝ) := by
          exact_mod_cast k3.le
      push_cast at k4 ⊢
      linarith
    have h10' : (((strip c g S'.y S'.z).1 + S'.e3 + κ * ex +
      ((lp g.G).2 * g.k * (S'.e2 + κ * ex)) / 2 ^ c.q + 1 + B0 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast h10
    push_cast at h10' a1 ⊢
    linarith

/-- the return time as a function on phase space -/
noncomputable def tm (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : Cfg) (b : Bx) (S : St) (T : ℝ × ℝ → ℝ)
    (s : ℝ × ℝ) : ℝ := T s + th Φ (Φ (T s) (chart c b S s))

section
variable {S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d ex κ : ℝ} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}

lemma Fin'.arr (R : Fin' F c b S S' T g B0 d ex κ) (C : CF F Φ) (hs : Sq s) :
    Enc c Φ (chart c b S s) s S' (T s) ∧ 1 / 20000 ≤ T s ∧
    (∀ σ ∈ Icc 0 (T s), Φ σ (chart c b S s) ∈ Box) ∧
    2 ^ c.q * |Φ (T s) (chart c b S s) 0 - 1| ≤ ex ∧ Nr F (Φ (T s) (chart c b S s)) := by
  obtain ⟨h1, h2, h3⟩ := R.G.2 Φ C s hs _ (chart_nonneg C.o R.I hs) 0 le_rfl (chart_enc C R.I hs)
  rw [zero_add] at h3
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have h4 : 2 ^ c.q * |Φ (T s) (chart c b S s) 0 - 1| ≤ ex := by
    refine le_trans ?_ (R.x s hs)
    rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ]
    rw [show (2 : ℝ) ^ c.q * (Φ (T s) (chart c b S s) 0 - 1) = (c.val s S'.x - 2 ^ c.q) +
      (2 ^ c.q * Φ (T s) (chart c b S s) 0 - c.val s S'.x) by ring]
    exact (abs_add_le _ _).trans (by linarith [h3.x])
  have h5 : 1 / 20000 ≤ T s := R.hh.trans h1
  refine ⟨h3, h5, fun σ hσ => by simpa using h2 σ hσ, h4, ?_⟩
  refine nr_of C.o (e := max S'.e2 S'.e3) ?_ (R.bd s hs) (h3.y.trans (le_max_left _ _))
    (h3.z.trans (le_max_right _ _)) ?_
  · refine le_of_mul_le_mul_left ?_ hQ
    have := R.exb
    linarith
  · rw [mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le R.e2 R.e3

lemma Fin'.contT (R : Fin' F c b S S' T g B0 d ex κ) (C : CF F Φ) :
    ContinuousOn (tm Φ c b S T) {s | Sq s} := by
  have h1 : Continuous fun s => Φ (T s) (chart c b S s) := C.F.cont' R.G.1 (chart_cont c b S)
  exact R.G.1.continuousOn.add (th_cont C h1.continuousOn fun s hs => (R.arr C hs).2.2.2.2)

lemma Fin'.land (R : Fin' F c b S S' T g B0 d ex κ) (C : CF F Φ) (hs : Sq s) :
    0 < tm Φ c b S T s ∧ (∀ σ ∈ Icc 0 (tm Φ c b S T s), Φ σ (chart c b S s) ∈ Box) ∧
    Φ (tm Φ c b S T s) (chart c b S s) 0 = 1 ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 1 - c.val s S'.y| ≤ S'.e2 + κ * ex ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 2 - c.val s S'.z| ≤ S'.e3 + κ * ex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := R.arr C hs
  obtain ⟨k1, k2, k3⟩ := th_spec C h5
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have k4 := h5.shift C k2
  have hκ : 0 ≤ κ := by rcases R.kq with h | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have h6 : ∀ i, |Φ (th Φ (Φ (T s) (chart c b S s))) (Φ (T s) (chart c b S s)) i - Φ (T s) (chart c b S s) i| ≤
      κ * |Φ (T s) (chart c b S s) 0 - 1| := by
    intro i
    rcases R.kq with h | ⟨h, h7⟩
    · rw [h]; linarith [k4 i, abs_nonneg (Φ (T s) (chart c b S s) 0 - 1)]
    · have h8 := h5.fast C (pf_ge C.o (e := max S'.e2 S'.e3) (h5.x.trans (by norm_num)) (R.bd s hs) (h1.y.trans (le_max_left _ _))
        (h1.z.trans (le_max_right _ _)) (by
          rw [mul_max_of_nonneg _ _ (by norm_num)]
          exact max_le R.e2 R.e3) (h7 s hs)) k2
      rw [k3, abs_sub_comm] at h8
      rw [h]; linarith [k4 i, abs_nonneg (Φ (T s) (chart c b S s) 0 - 1)]
  have k5 : ∀ i, 2 ^ c.q * abs (Φ (th Φ (Φ (T s) (chart c b S s))) (Φ (T s) (chart c b S s)) i - Φ (T s) (chart c b S s) i) ≤ κ * ex := by
    intro i
    generalize Φ (T s) (chart c b S s) = w at *
    have a1 := h6 i
    calc 2 ^ c.q * |Φ (th Φ w) w i - w i| ≤ 2 ^ c.q * (κ * |w 0 - 1|) := by gcongr
      _ = κ * (2 ^ c.q * |w 0 - 1|) := by ring
      _ ≤ κ * ex := by gcongr
  have hx := h5.x
  have hadd : Φ (tm Φ c b S T s) (chart c b S s) = Φ (th Φ (Φ (T s) (chart c b S s))) (Φ (T s) (chart c b S s)) := by
    unfold tm; rw [add_comm, C.F.add]
  have hr := abs_le.1 k2
  unfold rh at hr
  refine ⟨by unfold tm; linarith, ?_, by rw [hadd]; exact k3, ?_, ?_⟩
  · intro σ hσ
    by_cases h6 : σ ≤ T s
    · exact h3 σ ⟨hσ.1, h6⟩
    · have h7 : |σ - T s| ≤ rh := by
        have := hσ.2
        unfold tm at this
        unfold rh
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have := (h5.near C h7).1
      rwa [← C.F.add, sub_add_cancel] at this
  · rw [hadd]
    have ey := h1.y
    generalize Φ (T s) (chart c b S s) = w at *
    rw [show 2 ^ c.q * Φ (th Φ w) w 1 - c.val s S'.y = (2 ^ c.q * w 1 - c.val s S'.y) +
      2 ^ c.q * (Φ (th Φ w) w 1 - w 1) by ring]
    exact (abs_add_le _ _).trans (add_le_add ey (by rw [abs_mul, abs_of_pos hQ]; exact k5 1))
  · rw [hadd]
    have ez := h1.z
    generalize Φ (T s) (chart c b S s) = w at *
    rw [show 2 ^ c.q * Φ (th Φ w) w 2 - c.val s S'.z = (2 ^ c.q * w 2 - c.val s S'.z) +
      2 ^ c.q * (Φ (th Φ w) w 2 - w 2) by ring]
    exact (abs_add_le _ _).trans (add_le_add ez (by rw [abs_mul, abs_of_pos hQ]; exact k5 2))

/-- the return time on the starting box -/
noncomputable def rt (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : Cfg) (b : Bx) (S : St) (T : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) : ℝ := tm Φ c b S T (inv c b S p)

def bset (c : Cfg) (b : Bx) (S : St) : Set (Fin 3 → ℝ) := chart c b S '' {s | Sq s}

lemma Fin'.pc (R : Fin' F c b S S' T g B0 d ex κ) (C : CF F Φ) :
    Pc Φ Box (fun p => p 0 - 1) rh (bset c b S) (rt Φ c b S T) where
  cpt := Sq_compact.image (chart_cont c b S)
  cont := (R.contT C).comp (inv_cont c b S).continuousOn (by
    rintro _ ⟨s, hs, rfl⟩
    rw [inv_chart R.I]; exact hs)
  pos := by
    rintro _ ⟨s, hs, rfl⟩
    unfold rt; rw [inv_chart R.I]; exact (R.land C hs).1
  seg := by
    rintro _ ⟨s, hs, rfl⟩
    unfold rt; rw [inv_chart R.I]; exact (R.land C hs).2.1
  h0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact sub_self _
  tr := by
    rintro _ ⟨s, hs, rfl⟩ t ht h
    have := (chart_nr C.o R.I hs).mono C (s := 0) (by unfold rh; norm_num) ht
    rw [C.F.zero, sub_eq_zero.1 h, show chart c b S s 0 = 1 from rfl, sub_self, abs_zero, mul_zero,
      sub_zero] at this
    exact abs_nonpos_iff.1 this

/-- a run links its starting box to a target box -/
lemma Fin'.link (R : Fin' F c b S S' T g B0 d ex κ) (C : CF F Φ) {c' : Cfg} {b' : Bx} {S1 : St}
    (I' : Ini F c' b' S1) (hq : c'.q = c.q) (hd : d ≤ b'.dI)
    (hB : ∀ s, Sq s → |c'.val s (b'.z' c' S1) - gam g (2 ^ c'.q) (c'.val s S1.y)| ≤ B0 ∧
      |g.k * (c'.val s S1.y - g.C) / 2 ^ c'.q| ≤ 2)
    (hcov : (∀ s, Sq s → (s.1 = -1 → c.val s S'.y + (S'.e2 + 23 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = 1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 23 * ex))) ∨
      (∀ s, Sq s → (s.1 = 1 → c.val s S'.y + (S'.e2 + 23 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = -1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 23 * ex)))) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have hQ' : Q c' = 2 ^ c.q := by unfold Q; rw [hq]
  have hr := I'.r
  have hdI := I'.d
  have e1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e2 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hex : ∀ s, Sq s → κ * ex ≤ 23 * ex := by
    intro s hs
    have := (by positivity : 0 ≤ |c.val s S'.x - 2 ^ c.q| + (S'.e1 : ℝ)).trans (R.x s hs)
    rcases R.kq with h | ⟨h, -⟩ <;> rw [h]
    linarith
  have hhi : ∀ s, Sq s → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 23 * ex) →
      1 ≤ (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 := by
    intro s hs h
    have := abs_le.1 (R.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [le_div_iff₀ hr]
    linarith [hex s hs]
  have hlo : ∀ s, Sq s → c.val s S'.y + (S'.e2 + 23 * ex) ≤ b'.cI - b'.rI →
      (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 ≤ -1 := by
    intro s hs h
    have := abs_le.1 (R.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [div_le_iff₀ hr]
    linarith [hex s hs]
  refine link_of_map (fun s => inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))) ?_ ?_ ?_ ?_
  · exact (inv_cont c' b' S1).comp_continuousOn
      (C.F.contOn (R.contT C) (chart_cont c b S).continuousOn)
  · exact fun s h1 h2 => ⟨s, ⟨h1, h2⟩, rfl⟩
  · intro s h1 h2 h3
    have hs : Sq s := ⟨h1, h2⟩
    obtain ⟨-, -, l0, l1, l2⟩ := R.land C hs
    refine ⟨?_, by unfold rt; rw [inv_chart R.I]; exact (chart_inv I' l0).symm⟩
    obtain ⟨r, st, hsum⟩ := R.st
    obtain ⟨m1, m2⟩ := st s hs
    generalize Φ (tm Φ c b S T s) (chart c b S s) = p at *
    set σ := (Q c' * p 1 - b'.cI) / b'.rI with hσ
    have hsσ : Sq (σ, 0) := ⟨h3, by simp⟩
    obtain ⟨n1, n2⟩ := hB _ hsσ
    rw [I'.vz' _ hsσ] at n1
    have hy : c'.val (σ, 0) S1.y = 2 ^ c.q * p 1 := by
      rw [I'.vy _ hsσ, hσ, hQ']; field_simp; ring
    rw [hy, hq] at n1 n2
    -- Lipschitz estimate along the curve
    have hE : (0 : ℝ) ≤ S'.e2 + κ * ex := (abs_nonneg _).trans l1
    have L1 : |gam g (2 ^ c.q) (2 ^ c.q * p 1) - gam g (2 ^ c.q) (c.val s S'.y)| ≤
        (lp g.G).2 * g.k * (S'.e2 + κ * ex) / 2 ^ c.q := by
      unfold gam
      refine ((lp_sound (n2.trans (by norm_num)) (m2.trans (by norm_num)) g.G).2.2).trans ?_
      rw [show (g.k : ℝ) * (2 ^ c.q * p 1 - g.C) / 2 ^ c.q - g.k * (c.val s S'.y - g.C) / 2 ^ c.q =
        g.k * (2 ^ c.q * p 1 - c.val s S'.y) / 2 ^ c.q by ring, abs_div, abs_mul, abs_of_pos hQ,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ g.k), mul_div_assoc, mul_div_assoc, mul_assoc]
      gcongr
    show |(Q c' * p 2 - c'.v0 (b'.z' c' S1) σ) / b'.dI| ≤ 1
    rw [abs_div, abs_of_pos hdI, div_le_one hdI, hQ']
    refine le_trans ?_ hd
    refine le_trans ?_ hsum
    rw [abs_le] at *
    constructor <;> linarith [l2.1, l2.2, m1.1, m1.2, n1.1, n1.2, L1.1, L1.2]
  · rcases hcov with h | h
    · exact Or.inl fun y hy => ⟨hlo (-1, y) ⟨e1, hy⟩ ((h _ ⟨e1, hy⟩).1 rfl),
        hhi (1, y) ⟨e2, hy⟩ ((h _ ⟨e2, hy⟩).2 rfl)⟩
    · exact Or.inr fun y hy => ⟨hlo (1, y) ⟨e2, hy⟩ ((h _ ⟨e2, hy⟩).1 rfl),
        hhi (-1, y) ⟨e1, hy⟩ ((h _ ⟨e1, hy⟩).2 rfl)⟩
end

/-- packaged version for the data -/
theorem link_of {F : Fd} {Φ} (C : CF F Φ) {c c' : Cfg} {b b' : Bx} {S S' S1 : St} {g : Crv} {B0 : ℕ} (hc : cfgOk c = true)
    (hc' : cfgOk c' = true) (h1 : iniOk F c b S = true) (h2 : iniOk F c' b' S1 = true) (hq : c'.q = c.q)
    (hh : 2 ^ c.h ≤ 2 ^ 20 * 20000) {T : ℝ × ℝ → ℝ} (hG : Good F c S S' T) (h3 : finOk F c S' g B0 b'.dI = true)
    (h4 : cmpt c' b' S1 g B0 = true) (h5 : cov c S' b' = true) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hC := cfgOk_spec hc
  have hC' := cfgOk_spec hc'
  have I := ini_of hC h1
  have I' := ini_of hC' h2
  have R := fin_of I hG hh h3
  refine R.link C I' hq le_rfl ?_ ?_
  · intro s hs
    simp only [cmpt, Bool.and_eq_true, decide_eq_true_eq] at h4
    have := strip_sound hC' hs h4.1
    exact ⟨this.1.trans (by exact_mod_cast h4.2), this.2⟩
  · simp only [cov, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h5
    obtain ⟨⟨k1, k2⟩, h5⟩ := h5
    have mg : (S'.e2 + 23 * (exn c S' : ℝ)) ≤ ((S'.e2 + 23 * exn c S' : ℤ) : ℝ) := by
      push_cast; exact le_rfl
    have P : ∀ s, Sq s → s.1 = 1 → |c.val s S'.y - (edge c S'.y 1).1| ≤ (edge c S'.y 1).2.1 :=
      fun s hs h => edge_sound hC hs k1 (by simpa using h) (by simp)
    have N : ∀ s, Sq s → s.1 = -1 → |c.val s S'.y - (edge c S'.y (-1)).1| ≤ (edge c S'.y (-1)).2.1 :=
      fun s hs h => edge_sound hC hs k2 (by simpa using h) (by simp)
    rcases h5 with ⟨j1, j2⟩ | ⟨j1, j2⟩
    · left
      have j1' := (Int.cast_le (R := ℝ)).2 j1
      have j2' := (Int.cast_le (R := ℝ)).2 j2
      rw [Int.cast_add] at j1'
      rw [Int.cast_sub _ (_ + _)] at j2'
      push_cast at j1' j2' mg
      refine fun s hs => ⟨fun h => ?_, fun h => ?_⟩
      · have := abs_le.1 (N s hs h); linarith
      · have := abs_le.1 (P s hs h); linarith
    · right
      have j1' := (Int.cast_le (R := ℝ)).2 j1
      have j2' := (Int.cast_le (R := ℝ)).2 j2
      push_cast at j1' j2' mg
      refine fun s hs => ⟨fun h => ?_, fun h => ?_⟩
      · have := abs_le.1 (P s hs h); linarith
      · have := abs_le.1 (N s hs h); linarith
end Chem

namespace Chem
open Set

/-- one run of the chain, with everything that is checked by computation -/
structure RunOk (F : Fd) (c : Cfg) (b : Bx) (S S' : St) : Prop where
  k : cfgOk c = true
  i : iniOk F c b S = true
  h : 2 ^ c.h ≤ 2 ^ 20 * 20000
  g : Goes F c S S'

/-- arrow between two boxes -/
structure ArOk (F : Fd) (c : Cfg) (S' : St) (c' : Cfg) (b' : Bx) (S1 : St) (g : Crv) (B0 : ℕ) : Prop where
  q : c'.q = c.q
  f : finOk F c S' g B0 b'.dI = true
  m : cmpt c' b' S1 g B0 = true
  v : cov c S' b' = true

lemma pc_of {F : Fd} {Φ} (C : CF F Φ) {c : Cfg} {b : Bx} {S S' : St} (R : RunOk F c b S S') {T : ℝ × ℝ → ℝ}
    (hT : Good F c S S' T) {g : Crv} {B0 d : ℕ} (f : finOk F c S' g B0 d = true) :
    Pc Φ Box (fun p => p 0 - 1) rh (bset c b S) (rt Φ c b S T) :=
  (fin_of (ini_of (cfgOk_spec R.k) R.i) hT R.h f).pc C

lemma disj_of {F : Fd} {c c' : Cfg} {b b' : Bx} {S S1 : St} (I : Ini F c b S) (I' : Ini F c' b' S1) (hq : c'.q = c.q)
    (h : b.cI + b.rI < b'.cI - b'.rI) : Disjoint (bset c b S) (bset c' b' S1) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
  have h1 := congrFun he 1
  have hQ := Q_pos c
  have hQ' : Q c' = Q c := by unfold Q; rw [hq]
  simp only [chart, Matrix.cons_val, hQ'] at h1
  rw [div_left_inj' hQ.ne'] at h1
  have h2 : (b.cI : ℝ) + b.rI < b'.cI - b'.rI := by exact_mod_cast h
  have h3 := abs_le.1 hs.1
  have h4 := abs_le.1 hs'.1
  nlinarith [I.r, I'.r]

/-- the chain `A → {A, B}`, `B → D → E → {A, B}` -/
theorem ent4_of {F : Fd} {Φ} (C : CF F Φ) {cA cB cD cE : Cfg} {bA bB bD bE : Bx} {sA sB sD sE eA eB eD eE : St}
    {gH gD gE : Crv} {B0 : ℕ} (A : RunOk F cA bA sA eA) (B : RunOk F cB bB sB eB) (D : RunOk F cD bD sD eD)
    (E : RunOk F cE bE sE eE)
    (l1 : ArOk F cA eA cA bA sA gH B0) (l2 : ArOk F cA eA cB bB sB gH B0)
    (l3 : ArOk F cB eB cD bD sD gD B0) (l4 : ArOk F cD eD cE bE sE gE B0)
    (l5 : ArOk F cE eE cA bA sA gH B0) (l6 : ArOk F cE eE cB bB sB gH B0)
    (hq : cB.q = cA.q) (hd : (bA.cI + bA.rI < bB.cI - bB.rI) ∨ (bB.cI + bB.rI < bA.cI - bA.rI)) :
    0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box) := by
  obtain ⟨T1, g1⟩ := A.g
  obtain ⟨T2, g2⟩ := B.g
  obtain ⟨T3, g3⟩ := D.g
  obtain ⟨T4, g4⟩ := E.g
  have pB := ((pc_of C B g2 l3.f).comp C.F (pc_of C D g3 l4.f)).comp C.F (pc_of C E g4 l5.f)
  have hdis : Disjoint (bset cA bA sA) (bset cB bB sB) := by
    rcases hd with hd | hd
    · exact disj_of (ini_of (cfgOk_spec A.k) A.i) (ini_of (cfgOk_spec B.k) B.i) hq hd
    · exact (disj_of (ini_of (cfgOk_spec B.k) B.i) (ini_of (cfgOk_spec A.k) A.i) hq.symm hd).symm
  have m1 := link_of C A.k A.k A.i A.i l1.q A.h g1 l1.f l1.m l1.v
  have m2 := link_of C A.k B.k A.i B.i l2.q A.h g1 l2.f l2.m l2.v
  have m0 := (link_of C B.k D.k B.i D.i l3.q B.h g2 l3.f l3.m l3.v).comp C.F
    (link_of C D.k E.k D.i E.i l4.q D.h g3 l4.f l4.m l4.v)
  exact two_ent C.F isCompact_Icc (by unfold rh; norm_num) (pc_of C A g1 l1.f) pB
    (hdis.mono_right (fun p hp => hp.1.1)) m1 m2
    (m0.comp C.F (link_of C E.k A.k E.i A.i l5.q E.h g4 l5.f l5.m l5.v))
    (m0.comp C.F (link_of C E.k B.k E.i B.i l6.q E.h g4 l6.f l6.m l6.v))

end Chem

/-! one step with an error box in a moving frame -/
namespace Chem
open Set

/-- quadratic part of an equation -/
noncomputable def Row.qd (r : Row) (e : Fin 3 → ℝ) : ℝ := r.cxx * (e 0 * e 0) + r.cxy * (e 0 * e 1) +
  r.cxz * (e 0 * e 2) + r.cyy * (e 1 * e 1) + r.cyz * (e 1 * e 2) + r.czz * (e 2 * e 2)

lemma Row.hom_add (r : Row) (Q x y z : ℝ) (e : Fin 3 → ℝ) : r.hom Q (x + e 0) (y + e 1) (z + e 2) - r.hom Q x y z =
    r.J Q x y z 0 * e 0 + r.J Q x y z 1 * e 1 + r.J Q x y z 2 * e 2 + r.qd e := by
  simp only [Row.hom, Row.J, Row.qd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- entry of the Jacobian in the frame -/
noncomputable def jf (J : Fin 3 → Fin 3 → ℝ) (U V : Fin 3 → Fin 3 → ℝ) (i k : Fin 3) : ℝ :=
  U i 0 * (J 0 0 * V 0 k + J 0 1 * V 1 k + J 0 2 * V 2 k) + U i 1 * (J 1 0 * V 0 k + J 1 1 * V 1 k + J 1 2 * V 2 k) +
  U i 2 * (J 2 0 * V 0 k + J 2 1 * V 1 k + J 2 2 * V 2 k)

noncomputable def sm3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

lemma sm3_abs {a b B : Fin 3 → ℝ} (h : ∀ j, |b j| ≤ B j) : |sm3 a b| ≤ sm3 (fun j => |a j|) B := by
  have q : ∀ j, |a j * b j| ≤ |a j| * B j := fun j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  unfold sm3
  have q0 := abs_le.1 (q 0); have q1 := abs_le.1 (q 1); have q2 := abs_le.1 (q 2)
  exact abs_le.2 ⟨by linarith [q0.1, q1.1, q2.1], by linarith [q0.2, q1.2, q2.2]⟩

end Chem

/-! steps whose error box sits in a moving frame -/
namespace Chem

/-- a row of three integers -/
structure Tr where
  a : ℤ
  b : ℤ
  c : ℤ

/-- a frame: the error is `V ε` -/
structure Fm where
  r0 : Tr
  r1 : Tr
  r2 : Tr

def Tr.dot (u v : Tr) : ℤ := u.a * v.a + u.b * v.b + u.c * v.c
def Tr.adot (u : Tr) (x y z : ℕ) : ℕ := u.a.natAbs * x + u.b.natAbs * y + u.c.natAbs * z
def Tr.crs (u v : Tr) : Tr := ⟨u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a⟩

/-- transposed matrix -/
def Fm.T (V : Fm) : Fm := ⟨⟨V.r0.a, V.r1.a, V.r2.a⟩, ⟨V.r0.b, V.r1.b, V.r2.b⟩, ⟨V.r0.c, V.r1.c, V.r2.c⟩⟩
/-- adjugate and determinant -/
def Fm.adj (V : Fm) : Fm := Fm.T ⟨V.r1.crs V.r2, V.r2.crs V.r0, V.r0.crs V.r1⟩
def Fm.det (V : Fm) : ℤ := V.r0.dot (V.r1.crs V.r2)

/-- `a Q + b X + c Y + d Z` -/
structure Q4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Q4.pk (l : Q4) (Q X Y Z : ℤ) : ℤ := l.a * Q + cm l.b X + cm l.c Y + cm l.d Z
def Q4.sz (l : Q4) (Q M : ℤ) : ℤ := |l.a| * Q + |l.b| * M + |l.c| * M + |l.d| * M

/-- derivative of an equation in the direction `v` -/
def Row.dv (r : Row) (v : Tr) : Q4 := ⟨r.cx * v.a + r.cy * v.b + r.cz * v.c,
  2 * r.cxx * v.a + r.cxy * v.b + r.cxz * v.c, r.cxy * v.a + 2 * r.cyy * v.b + r.cyz * v.c,
  r.cxz * v.a + r.cyz * v.b + 2 * r.czz * v.c⟩

/-- entry of the Jacobian in a frame -/
def Fd.jq (F : Fd) (u v : Tr) : Q4 :=
  let p := F.f0.dv v
  let q := F.f1.dv v
  let r := F.f2.dv v
  ⟨u.a * p.a + u.b * q.a + u.c * r.a, u.a * p.b + u.b * q.b + u.c * r.b,
    u.a * p.c + u.b * q.c + u.c * r.c, u.a * p.d + u.b * q.d + u.c * r.d⟩

/-- state with a frame -/
structure Sf where
  s : St
  V : Fm

/-- one inequality which traps the error in the frame -/
def trF (u : Tr) (K D m E E1 E2 E3 z0 z1 z2 r0 r1 r2 hM : ℕ) (n1 n2 n3 : ℤ) : Bool :=
  decide (64 * (hM : ℤ) * max 0 (n1 * E1 + n2 * E2 + n3 * E3 + u.adot z0 z1 z2) + 64 * u.adot r0 r1 r2 < m * (D * E) * K)

def Tr.beq (u v : Tr) : Bool := u.a == v.a && u.b == v.b && u.c == v.c

/-- `s'` is a rounded copy of `s` with a wider error box -/
def Sf.rnd (c : Cfg) (s s' : Sf) : Bool :=
  let D := s.V.det.toNat
  let U := s.V.adj
  let n := nv c.w c.V
  let ok := nok c.w c.m c.V
  let p := n (s.s.x - s'.s.x)
  let q := n (s.s.y - s'.s.y)
  let r := n (s.s.z - s'.s.z)
  s.V.r0.beq s'.V.r0 && s.V.r1.beq s'.V.r1 && s.V.r2.beq s'.V.r2 && decide (0 < s.V.det) &&
  (ok s.s.x && ok s'.s.x && ok (s.s.x - s'.s.x) && decide (8 * ((n s.s.x : ℤ) + n s'.s.x) ≤ 2 ^ c.w)) &&
  (ok s.s.y && ok s'.s.y && ok (s.s.y - s'.s.y) && decide (8 * ((n s.s.y : ℤ) + n s'.s.y) ≤ 2 ^ c.w)) &&
  (ok s.s.z && ok s'.s.z && ok (s.s.z - s'.s.z) && decide (8 * ((n s.s.z : ℤ) + n s'.s.z) ≤ 2 ^ c.w)) &&
  decide (D * s.s.e1 + U.r0.adot p q r ≤ D * s'.s.e1) && decide (D * s.s.e2 + U.r1.adot p q r ≤ D * s'.s.e2) &&
  decide (D * s.s.e3 + U.r2.adot p q r ≤ D * s'.s.e3)

def idF : Fm := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

/-- the same state with componentwise error bounds -/
def Sf.out (s : Sf) : St := ⟨s.s.x, s.s.y, s.s.z, s.V.r0.adot s.s.e1 s.s.e2 s.s.e3, s.V.r1.adot s.s.e1 s.s.e2 s.s.e3,
  s.V.r2.adot s.s.e1 s.s.e2 s.s.e3⟩
end Chem

/-! soundness of a step with a moving frame -/
namespace Chem
open Set
variable {c : Cfg} {s : ℝ × ℝ}

def Tr.v (u : Tr) : Fin 3 → ℝ := ![u.a, u.b, u.c]
def Fm.mt (V : Fm) : Fin 3 → Fin 3 → ℝ := ![V.r0.v, V.r1.v, V.r2.v]

lemma natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp

lemma adot_cast (u : Tr) (x y z : ℕ) : ((u.adot x y z : ℕ) : ℝ) = sm3 (fun j => |u.v j|) ![(x : ℝ), y, z] := by
  simp only [Tr.adot, sm3, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast [natAbs_cast]; ring

lemma adj_inv (V : Fm) (l j : Fin 3) : V.mt l 0 * V.adj.mt 0 j + V.mt l 1 * V.adj.mt 1 j + V.mt l 2 * V.adj.mt 2 j =
    if l = j then ((V.det : ℤ) : ℝ) else 0 := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h, i⟩⟩ := V
  fin_cases l <;> fin_cases j <;>
    simp [Fm.mt, Tr.v, Fm.adj, Fm.T, Tr.crs, Fm.det, Tr.dot] <;> ring

lemma Rp.jq {P : Pt} {D J : ℕ} {M Q X Y Z : ℤ} {x y z : ℝ} (F : Fd) (u v : Tr) (hQ : 0 ≤ Q)
    (hX : Rp P D J M X x) (hY : Rp P D J M Y y) (hZ : Rp P D J M Z z) :
    Rp P D J ((F.jq u v).sz Q M) ((F.jq u v).pk Q X Y Z)
      (sm3 u.v (fun j => sm3 ((F.row j).J Q x y z) v.v)) := by
  have h := Rp.lin4 (F.jq u v).a (F.jq u v).b (F.jq u v).c (F.jq u v).d hQ hX hY hZ
  have e : sm3 u.v (fun j => sm3 ((F.row j).J Q x y z) v.v) =
      (F.jq u v).a * Q + (F.jq u v).b * x + (F.jq u v).c * y + (F.jq u v).d * z := by
    simp only [sm3, Tr.v, Row.J, Fd.row, Fd.jq, Row.dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  rw [e]; exact h

/-- the framed state encloses the orbit at time `t0` -/
def EnF (c : Cfg) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (s : ℝ × ℝ) (S : Sf) (t0 : ℝ) : Prop :=
  ∃ ε : Fin 3 → ℝ, |ε 0| ≤ S.s.e1 ∧ |ε 1| ≤ S.s.e2 ∧ |ε 2| ≤ S.s.e3 ∧
    2 ^ c.q * Φ t0 v 0 - c.val s S.s.x = S.V.r0.a * ε 0 + S.V.r0.b * ε 1 + S.V.r0.c * ε 2 ∧
    2 ^ c.q * Φ t0 v 1 - c.val s S.s.y = S.V.r1.a * ε 0 + S.V.r1.b * ε 1 + S.V.r1.c * ε 2 ∧
    2 ^ c.q * Φ t0 v 2 - c.val s S.s.z = S.V.r2.a * ε 0 + S.V.r2.b * ε 1 + S.V.r2.c * ε 2

lemma EnF.of_frame {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {S : Sf} {t0 : ℝ} (hd : 0 < S.V.det)
    (h0 : |sm3 S.V.adj.r0.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
      S.V.det.toNat * S.s.e1)
    (h1 : |sm3 S.V.adj.r1.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
      S.V.det.toNat * S.s.e2)
    (h2 : |sm3 S.V.adj.r2.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
      S.V.det.toNat * S.s.e3) : EnF c Φ v s S t0 := by
  set b : Fin 3 → ℝ := fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j with hb
  have hD : ((S.V.det.toNat : ℕ) : ℝ) = (S.V.det : ℤ) := by
    have : ((S.V.det.toNat : ℕ) : ℤ) = S.V.det := Int.toNat_of_nonneg hd.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hD0 : (0 : ℝ) < S.V.det := by exact_mod_cast hd
  rw [hD] at h0 h1 h2
  have dv : ∀ {x E : ℝ}, |x| ≤ S.V.det * E → |x / S.V.det| ≤ E := fun h => by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; linarith
  have key : ∀ l, b l = S.V.mt l 0 * (sm3 S.V.adj.r0.v b / S.V.det) + S.V.mt l 1 * (sm3 S.V.adj.r1.v b / S.V.det) +
      S.V.mt l 2 * (sm3 S.V.adj.r2.v b / S.V.det) := by
    intro l
    have a0 := adj_inv S.V l 0; have a1 := adj_inv S.V l 1; have a2 := adj_inv S.V l 2
    have e : S.V.mt l 0 * (sm3 S.V.adj.r0.v b / S.V.det) + S.V.mt l 1 * (sm3 S.V.adj.r1.v b / S.V.det) +
      S.V.mt l 2 * (sm3 S.V.adj.r2.v b / S.V.det) =
      ((S.V.mt l 0 * S.V.adj.mt 0 0 + S.V.mt l 1 * S.V.adj.mt 1 0 + S.V.mt l 2 * S.V.adj.mt 2 0) * b 0 +
       (S.V.mt l 0 * S.V.adj.mt 0 1 + S.V.mt l 1 * S.V.adj.mt 1 1 + S.V.mt l 2 * S.V.adj.mt 2 1) * b 1 +
       (S.V.mt l 0 * S.V.adj.mt 0 2 + S.V.mt l 1 * S.V.adj.mt 1 2 + S.V.mt l 2 * S.V.adj.mt 2 2) * b 2) / S.V.det := by
      simp only [sm3, Fm.mt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [e, a0, a1, a2, eq_div_iff hD0.ne']
    fin_cases l <;> simp <;> ring
  exact ⟨![_, _, _], dv h0, dv h1, dv h2, key 0, key 1, key 2⟩

lemma EnF.of_enc {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {S : St} {t0 : ℝ} (h : Enc c Φ v s S t0) :
    EnF c Φ v s ⟨S, idF⟩ t0 :=
  ⟨![_, _, _], h.x, h.y, h.z, by simp [idF], by simp [idF], by simp [idF]⟩

lemma EnF.out {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {S : Sf} {t0 : ℝ} (h : EnF c Φ v s S t0) :
    Enc c Φ v s S.out t0 := by
  obtain ⟨ε, e0, e1, e2, w0, w1, w2⟩ := h
  have k : ∀ u : Tr, |(u.a : ℝ) * ε 0 + u.b * ε 1 + u.c * ε 2| ≤ (u.adot S.s.e1 S.s.e2 S.s.e3 : ℕ) := by
    intro u
    rw [adot_cast]
    exact sm3_abs (a := u.v) (b := ε) (B := ![(S.s.e1 : ℝ), S.s.e2, S.s.e3]) (by intro j; fin_cases j; exacts [e0, e1, e2])
  exact ⟨by rw [Sf.out, w0]; exact k _, by rw [Sf.out, w1]; exact k _, by rw [Sf.out, w2]; exact k _⟩

end Chem

/-! one step, every direction of the frame with its own growth rate -/
namespace Chem
open Set Filter Topology

/-- first exit lemma: a box growing like `exp (lam i τ)` is not left -/
lemma no_exit3 {e e' : Fin 3 → ℝ → ℝ} {E lam : Fin 3 → ℝ}
    (hd : ∀ i τ, HasDerivAt (e i) (e' i τ) τ) (h0 : ∀ i, |e i 0| ≤ E i)
    (h : ∀ τ ∈ Ico (0 : ℝ) 1, (∀ j, |e j τ| ≤ E j * Real.exp (lam j * τ)) → ∀ i,
      (e i τ = E i * Real.exp (lam i * τ) → e' i τ < lam i * (E i * Real.exp (lam i * τ))) ∧
      (-e i τ = E i * Real.exp (lam i * τ) → -e' i τ < lam i * (E i * Real.exp (lam i * τ)))) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, |e i τ| ≤ E i * Real.exp (lam i * τ) := by
  have hc : ∀ i, Continuous (e i) := fun i =>
    continuous_iff_continuousAt.2 fun t => (hd i t).continuousAt
  have hG : ∀ i τ, HasDerivAt (fun τ => E i * Real.exp (lam i * τ)) (lam i * (E i * Real.exp (lam i * τ))) τ := by
    intro i τ
    have := (((hasDerivAt_id τ).const_mul (lam i)).exp).const_mul (E i)
    refine this.congr_deriv ?_
    simp; ring
  have hcl : IsClosed {τ | ∀ i, |e i τ| ≤ E i * Real.exp (lam i * τ)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hc i).abs (by fun_prop)
  refine fun τ hτ => (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hcl.inter isClosed_Icc)
    (by simpa using h0) ?_ hτ)
  rintro x ⟨hx, hx1⟩
  have hx' := h x hx1 hx
  have : ∀ i, ∀ᶠ t in 𝓝[>] x, |e i t| ≤ E i * Real.exp (lam i * t) := by
    intro i
    have a1 := right_pos ((hG i x).sub (hd i x)) (sub_nonneg.2 (le_of_abs_le (hx i)))
      (fun h1 => sub_pos.2 ((hx' i).1 (sub_eq_zero.1 h1).symm))
    have a2 := right_pos ((hG i x).add (hd i x)) (by have := neg_le_of_abs_le (hx i); simp; linarith)
      (fun h1 => by have := (hx' i).2 (by simp at h1; linarith); linarith)
    filter_upwards [a1, a2] with t h1 h2
    simp at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact eventually_all.2 this

/-- bound for the quadratic remainder, taking the better pairing for each term -/
noncomputable def Row.qm (r : Row) (F E : Fin 3 → ℝ) : ℝ := |(r.cxx : ℝ)| * (F 0 * E 0) + |(r.cxy : ℝ)| * min (F 0 * E 1) (E 0 * F 1) +
  |(r.cxz : ℝ)| * min (F 0 * E 2) (E 0 * F 2) + |(r.cyy : ℝ)| * (F 1 * E 1) + |(r.cyz : ℝ)| * min (F 1 * E 2) (E 1 * F 2) +
  |(r.czz : ℝ)| * (F 2 * E 2)

lemma Row.qm_le (r : Row) {G : ℝ} {e E F : Fin 3 → ℝ} (hE : ∀ j, |e j| ≤ E j * G) (hF : ∀ j, |e j| ≤ F j) :
    |r.qd e| ≤ G * r.qm F E := by
  have q1 : ∀ (j k : Fin 3), |e j * e k| ≤ G * (F j * E k) := by
    intro j k
    calc |e j * e k| = |e j| * |e k| := abs_mul _ _
      _ ≤ F j * (E k * G) := mul_le_mul (hF j) (hE k) (abs_nonneg _) ((abs_nonneg _).trans (hF j))
      _ = _ := by ring
  have q2 : ∀ (j k : Fin 3), |e j * e k| ≤ G * (E j * F k) := by
    intro j k
    have := q1 k j
    rw [mul_comm (e j)]; refine this.trans (le_of_eq ?_); ring
  have q3 : ∀ (j k : Fin 3), |e j * e k| ≤ G * min (F j * E k) (E j * F k) := by
    intro j k
    rcases min_choice (F j * E k) (E j * F k) with h | h <;> rw [h]
    · exact q1 j k
    · exact q2 j k
  have qd : ∀ (c : ℝ) {x B : ℝ}, |x| ≤ G * B → |c * x| ≤ G * (|c| * B) := by
    intro c x B h
    rw [abs_mul]
    calc |c| * |x| ≤ |c| * (G * B) := by gcongr
      _ = _ := by ring
  have b1 := abs_le.1 (qd r.cxx (q1 0 0)); have b2 := abs_le.1 (qd r.cxy (q3 0 1)); have b3 := abs_le.1 (qd r.cxz (q3 0 2))
  have b4 := abs_le.1 (qd r.cyy (q1 1 1)); have b5 := abs_le.1 (qd r.cyz (q3 1 2)); have b6 := abs_le.1 (qd r.czz (q1 2 2))
  unfold Row.qd Row.qm
  exact abs_le.2 ⟨by linarith [b1.1, b2.1, b3.1, b4.1, b5.1, b6.1], by linarith [b1.2, b2.2, b3.2, b4.2, b5.2, b6.2]⟩

lemma frame_step6 (R : Fin 3 → Row) {U V : Fin 3 → Fin 3 → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hVU : ∀ l j, V l 0 * U 0 j + V l 1 * U 1 j + V l 2 * U 2 j = if l = j then Δ else 0)
    {Q x y z G σ : ℝ} {e E F Eb n : Fin 3 → ℝ} (i : Fin 3) (hG : 0 ≤ G)
    (hσ : σ = 1 ∨ σ = -1) (hf : ∀ k, |sm3 (U k) e| ≤ Δ * E k * G)
    (hEb : ∀ j, |e j| ≤ Eb j * G) (hF : ∀ j, |e j| ≤ F j)
    (he : σ * sm3 (U i) e = Δ * E i * G) (hJ : ∀ k, jf (fun j => (R j).J Q x y z) U V i k ≤ n k)
    (hJ' : ∀ k, k ≠ i → -n k ≤ jf (fun j => (R j).J Q x y z) U V i k) :
    σ * sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) ≤
      G * (sm3 n E + sm3 (fun j => |U i j|) (fun j => (R j).qm F Eb)) := by
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set A := jf (fun j => (R j).J Q x y z) U V i with hA
  have lin : ∀ k, σ * (A k * sm3 (U k) e) ≤ Δ * (G * (n k * E k)) := by
    intro k
    have k0 : 0 ≤ Δ * E k * G := (abs_nonneg _).trans (hf k)
    by_cases hj : k = i
    · subst hj
      calc σ * (A k * sm3 (U k) e) = A k * (σ * sm3 (U k) e) := by ring
        _ = A k * (Δ * E k * G) := by rw [he]
        _ ≤ n k * (Δ * E k * G) := mul_le_mul_of_nonneg_right (hJ k) k0
        _ = _ := by ring
    · have h1 : |A k| ≤ n k := abs_le.2 ⟨hJ' k hj, hJ k⟩
      calc σ * (A k * sm3 (U k) e) ≤ |σ * (A k * sm3 (U k) e)| := le_abs_self _
        _ = |A k| * |sm3 (U k) e| := by rw [abs_mul, abs_mul, hs, one_mul]
        _ ≤ n k * (Δ * E k * G) := mul_le_mul h1 (hf k) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := by ring
  -- the frame inverts
  have inv : ∀ l, Δ * e l = V l 0 * sm3 (U 0) e + V l 1 * sm3 (U 1) e + V l 2 * sm3 (U 2) e := by
    intro l
    have h0 := hVU l 0; have h1 := hVU l 1; have h2 := hVU l 2
    have : V l 0 * sm3 (U 0) e + V l 1 * sm3 (U 1) e + V l 2 * sm3 (U 2) e =
        (V l 0 * U 0 0 + V l 1 * U 1 0 + V l 2 * U 2 0) * e 0 + (V l 0 * U 0 1 + V l 1 * U 1 1 + V l 2 * U 2 1) * e 1 +
        (V l 0 * U 0 2 + V l 1 * U 1 2 + V l 2 * U 2 2) * e 2 := by unfold sm3; ring
    rw [this, h0, h1, h2]
    fin_cases l <;> simp
  have qpart : |sm3 (U i) (fun j => (R j).qd e)| ≤ G * sm3 (fun j => |U i j|) (fun j => (R j).qm F Eb) := by
    refine (sm3_abs (B := fun j => G * (R j).qm F Eb) fun j => (R j).qm_le hEb hF).trans (le_of_eq ?_)
    unfold sm3; ring
  have i0 := inv 0; have i1 := inv 1; have i2 := inv 2
  have hl : Δ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
      sm3 (U i) (fun j => (R j).qd e)) = A 0 * sm3 (U 0) e + A 1 * sm3 (U 1) e + A 2 * sm3 (U 2) e := by
    have h1 : Δ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
        sm3 (U i) (fun j => (R j).qd e)) =
        U i 0 * ((R 0).J Q x y z 0 * (Δ * e 0) + (R 0).J Q x y z 1 * (Δ * e 1) + (R 0).J Q x y z 2 * (Δ * e 2)) +
        U i 1 * ((R 1).J Q x y z 0 * (Δ * e 0) + (R 1).J Q x y z 1 * (Δ * e 1) + (R 1).J Q x y z 2 * (Δ * e 2)) +
        U i 2 * ((R 2).J Q x y z 0 * (Δ * e 0) + (R 2).J Q x y z 1 * (Δ * e 1) + (R 2).J Q x y z 2 * (Δ * e 2)) := by
      simp only [Row.hom_add, sm3]; ring
    rw [h1, i0, i1, i2, hA]
    unfold jf; ring
  have qp : σ * sm3 (U i) (fun j => (R j).qd e) ≤ G * sm3 (fun j => |U i j|) (fun j => (R j).qm F Eb) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul]; exact qpart
  have l0 := lin 0; have l1 := lin 1; have l2 := lin 2
  have fin : Δ * (σ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
      sm3 (U i) (fun j => (R j).qd e))) ≤ Δ * (G * sm3 n E) := by
    calc _ = σ * (Δ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
          sm3 (U i) (fun j => (R j).qd e))) := by ring
      _ = σ * (A 0 * sm3 (U 0) e) + σ * (A 1 * sm3 (U 1) e) + σ * (A 2 * sm3 (U 2) e) := by rw [hl]; ring
      _ ≤ _ := by unfold sm3 at *; linarith
  have := le_of_mul_le_mul_left fin hΔ
  linarith

set_option maxHeartbeats 1600000 in
theorem step_real6 {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) {v : Fin 3 → ℝ}
    (hv : ∀ i, 0 ≤ v i) {t0 Q Qh H hM : ℝ} (ht0 : 0 ≤ t0) (hQ : 0 < Q) (hQh : 0 < Qh) (hH : 0 ≤ H)
    (hHM : H ≤ hM) {X X' : Fin 3 → ℝ → ℝ} (dX : ∀ i t, HasDerivAt (X i) (X' i t) t)
    {U V : Fin 3 → Fin 3 → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hVU : ∀ l j, V l 0 * U 0 j + V l 1 * U 1 j + V l 2 * U 2 j = if l = j then Δ else 0)
    {r N E B : Fin 3 → ℝ} {Ei Eb n : Fin 3 → Fin 3 → ℝ} {m : Fin 3 → ℕ}
    (hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |F.d * (Q * Qh) * X' i t - H * (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)| ≤ r i)
    (hJ : ∀ i k, ∀ t ∈ Icc (0 : ℝ) 1, jf (fun j => (F.row j).J Q (X 0 t) (X 1 t) (X 2 t)) U V i k ≤ n i k)
    (hJ' : ∀ i k, k ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, -n i k ≤ jf (fun j => (F.row j).J Q (X 0 t) (X 1 t) (X 2 t)) U V i k)
    (hN : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |X i t| ≤ N i)
    (hi : ∀ i, |sm3 (U i) (fun j => Q * Φ t0 v j - X j 0)| ≤ Δ * E i)
    (hEi : ∀ i k, E k * (64 / 63) ^ (m k - m i) ≤ Ei i k) (hEii : ∀ i, Ei i i = E i)
    (hEb : ∀ i l, Eb i l = sm3 (fun k => |V l k|) (Ei i))
    (g : ∀ l, sm3 (fun k => |V l k|) (fun k => E k * (64 / 63) ^ m k) ≤ B l)
    (q : ∀ i, 64 * hM * max 0 (sm3 (n i) (Ei i) + sm3 (fun j => |U i j|) (fun j => (F.row j).qm B (Eb i))) +
      64 * sm3 (fun j => |U i j|) r < m i * (Δ * E i) * (F.d * (Q * Qh)))
    (b : ∀ i, N i + B i ≤ 16 * Q) :
    ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, |sm3 (U i) (fun j => Q * Φ (t0 + t * (H / Qh)) v j - X j t)| ≤
        Δ * (E i * (64 / 63) ^ m i)) ∧ (∀ i, |Q * Φ (t0 + t * (H / Qh)) v i - X i t| ≤ B i) ∧
        Φ (t0 + t * (H / Qh)) v ∈ Box := by
  have hE' : ∀ i, 0 ≤ Δ * E i := fun i => (abs_nonneg _).trans (hi i)
  have hE : ∀ i, 0 ≤ E i := fun i => nonneg_of_mul_nonneg_right (hE' i) hΔ
  have hd := C.o.d
  have hK : 0 < F.d * (Q * Qh) := by positivity
  let e : Fin 3 → ℝ → ℝ := fun i t => Q * Φ (t0 + t * (H / Qh)) v i - X i t
  let e' : Fin 3 → ℝ → ℝ := fun i t => Q * (H / Qh * cfld F (Φ (t0 + t * (H / Qh)) v) i) - X' i t
  let f : Fin 3 → ℝ → ℝ := fun i t => sm3 (U i) (fun j => e j t)
  let f' : Fin 3 → ℝ → ℝ := fun i t => sm3 (U i) (fun j => e' j t)
  have hu : ∀ i t, HasDerivAt (fun t => Q * Φ (t0 + t * (H / Qh)) v i)
      (Q * (H / Qh * cfld F (Φ (t0 + t * (H / Qh)) v) i)) t := by
    intro i t
    have h1 : HasDerivAt (fun t : ℝ => t0 + t * (H / Qh)) (H / Qh) t := by
      simpa using ((hasDerivAt_id t).mul_const (H / Qh)).const_add t0
    have h2 := (C.comp v (t0 + t * (H / Qh)) i).comp t h1
    refine (h2.const_mul Q).congr_deriv ?_
    ring
  have he : ∀ i t, HasDerivAt (e i) (e' i t) t := fun i t => (hu i t).sub (dX i t)
  have hfd : ∀ i t, HasDerivAt (f i) (f' i t) t := fun i t =>
    (((he 0 t).const_mul (U i 0)).add ((he 1 t).const_mul (U i 1))).add ((he 2 t).const_mul (U i 2))
  -- from frame bounds to componentwise bounds
  have comp : ∀ (t : ℝ) (A : Fin 3 → ℝ), (∀ k, |f k t| ≤ Δ * A k) → ∀ l, |e l t| ≤ sm3 (fun k => |V l k|) A := by
    intro t A h l
    have h0 := hVU l 0; have h1 := hVU l 1; have h2 := hVU l 2
    have k1 : Δ * e l t = sm3 (V l) (fun k => f k t) := by
      have : sm3 (V l) (fun k => f k t) =
        (V l 0 * U 0 0 + V l 1 * U 1 0 + V l 2 * U 2 0) * e 0 t + (V l 0 * U 0 1 + V l 1 * U 1 1 + V l 2 * U 2 1) * e 1 t +
        (V l 0 * U 0 2 + V l 1 * U 1 2 + V l 2 * U 2 2) * e 2 t := by simp only [f, sm3]; ring
      rw [this, h0, h1, h2]
      fin_cases l <;> simp
    have k2 := sm3_abs (a := V l) (B := fun k => Δ * A k) h
    rw [← k1, abs_mul, abs_of_pos hΔ] at k2
    refine le_of_mul_le_mul_left (k2.trans (le_of_eq ?_)) hΔ
    unfold sm3; ring
  have mono : ∀ (l : Fin 3) {A A' : Fin 3 → ℝ}, (∀ k, A k ≤ A' k) → sm3 (fun k => |V l k|) A ≤ sm3 (fun k => |V l k|) A' := by
    intro l A A' h
    have h0 := mul_le_mul_of_nonneg_left (h 0) (abs_nonneg (V l 0))
    have h1 := mul_le_mul_of_nonneg_left (h 1) (abs_nonneg (V l 1))
    have h2 := mul_le_mul_of_nonneg_left (h 2) (abs_nonneg (V l 2))
    unfold sm3; linarith
  have fB' : ∀ t ∈ Icc (0 : ℝ) 1, (∀ k, |f k t| ≤ Δ * E k * Real.exp ((m k / 64 : ℝ) * t)) → ∀ l, |e l t| ≤ B l := by
    intro t ht h l
    have h1 := comp t (fun k => E k * Real.exp ((m k / 64 : ℝ) * t)) (fun k => by rw [← mul_assoc]; exact h k) l
    refine h1.trans ((mono l fun k => ?_).trans (g l))
    exact mul_le_mul_of_nonneg_left (exp_gro ht.1 ht.2).2 (hE k)
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, |e i t| ≤ B i) → Φ (t0 + t * (H / Qh)) v ∈ Box := by
    intro t ht h1
    have hp : 0 ≤ t0 + t * (H / Qh) := by have := ht.1; positivity
    refine mem_Box.2 fun i => ⟨C.nonneg hv i _ hp, ?_⟩
    refine le_of_mul_le_mul_left ?_ hQ
    have k1 := abs_le.1 (hN i t ht)
    have k2 : |Q * Φ (t0 + t * (H / Qh)) v i - X i t| ≤ B i := h1 i
    have k2 := abs_le.1 k2
    linarith [b i]
  have main := no_exit3 (e := f) (e' := f') (E := fun i => Δ * E i) (lam := fun i => (m i / 64 : ℝ))
    hfd (fun i => by simpa [f, e] using hi i) ?_
  · intro t ht
    have h2 := fB' t ht (main t ht)
    refine ⟨fun i => ?_, h2, hbox t ht h2⟩
    rw [← mul_assoc]
    exact (main t ht i).trans (mul_le_mul_of_nonneg_left (exp_gro ht.1 ht.2).2 (hE' i))
  · intro t ht' hin i
    have ht : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht'
    have fB := fB' t ht hin
    have hB := hbox t ht fB
    have hG := (exp_gro (m := m i) ht.1 ht.2).1
    have hG0 : 0 ≤ Real.exp ((m i / 64 : ℝ) * t) := (Real.exp_pos _).le
    have rat : ∀ k, |f k t| ≤ Δ * Ei i k * Real.exp ((m i / 64 : ℝ) * t) := by
      intro k
      refine (hin k).trans ?_
      have h1 : Real.exp ((m k / 64 : ℝ) * t) ≤ (64 / 63) ^ (m k - m i) * Real.exp ((m i / 64 : ℝ) * t) := by
        rcases le_total (m k) (m i) with h | h
        · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul]
          have : (m k : ℝ) ≤ m i := by exact_mod_cast h
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht.1)
        · have h2 := (exp_gro (m := m k - m i) ht.1 ht.2).2
          rw [Nat.cast_sub h] at h2
          calc _ = Real.exp ((((m k : ℝ) - m i) / 64) * t) * Real.exp ((m i / 64 : ℝ) * t) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ _ := by gcongr
      calc Δ * E k * Real.exp ((m k / 64 : ℝ) * t) ≤ Δ * E k * ((64 / 63) ^ (m k - m i) * Real.exp ((m i / 64 : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left h1 (hE' k)
        _ = Δ * (E k * (64 / 63) ^ (m k - m i)) * Real.exp ((m i / 64 : ℝ) * t) := by ring
        _ ≤ Δ * Ei i k * Real.exp ((m i / 64 : ℝ) * t) := by have := hEi i k; gcongr
    have hc : ∀ l, |e l t| ≤ Eb i l * Real.exp ((m i / 64 : ℝ) * t) := by
      intro l
      have h1 := comp t (fun k => Ei i k * Real.exp ((m i / 64 : ℝ) * t)) (fun k => by rw [← mul_assoc]; exact rat k) l
      refine h1.trans (le_of_eq ?_)
      rw [hEb]; unfold sm3; ring
    have r0 : ∀ j, 0 ≤ r j := fun j => (abs_nonneg _).trans (hr j t ht)
    have rx0 : 0 ≤ sm3 (fun j => |U i j|) r := by
      have := r0 0; have := r0 1; have := r0 2
      unfold sm3; positivity
    have key : ∀ j, F.d * (Q * Qh) * e' j t = H * ((F.row j).hom Q (X 0 t + e 0 t) (X 1 t + e 1 t) (X 2 t + e 2 t) -
        (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) -
        (F.d * (Q * Qh) * X' j t - H * (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) := by
      intro j
      simp only [e', cfld_eq hB, pf, e]
      simp only [Row.hom, Row.ev]
      field_simp
      ring
    have fin : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * f i t = Δ * E i * Real.exp ((m i / 64 : ℝ) * t) →
        σ * f' i t < m i / 64 * (Δ * E i * Real.exp ((m i / 64 : ℝ) * t)) := by
      intro σ hσ hee
      have h1 := frame_step6 F.row hΔ hVU (Q := Q) (x := X 0 t) (y := X 1 t) (z := X 2 t) (n := n i) (F := B)
        (e := fun j => e j t) (Eb := Eb i) (E := Ei i) i hG0 hσ rat hc fB (by rw [hEii]; exact hee) (fun k => hJ i k t ht) (fun k hk => hJ' i k hk t ht)
      refine core_est hH hHM hG rx0 (q i) ?_ hK
      have h2 := mul_le_mul_of_nonneg_left h1 hH
      have h3 : -σ * sm3 (U i) (fun j => F.d * (Q * Qh) * X' j t - H * (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) ≤
          sm3 (fun j => |U i j|) r := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have : |-σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [this, one_mul]; exact sm3_abs fun j => hr j t ht
      have k0 := key 0; have k1 := key 1; have k2 := key 2
      calc F.d * (Q * Qh) * (σ * f' i t) = σ * sm3 (U i) (fun j => F.d * (Q * Qh) * e' j t) := by
            simp only [f', sm3]; ring
        _ = H * (σ * sm3 (U i) (fun j => (F.row j).hom Q (X 0 t + e 0 t) (X 1 t + e 1 t) (X 2 t + e 2 t) -
              (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t))) +
            -σ * sm3 (U i) (fun j => F.d * (Q * Qh) * X' j t - H * (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) := by
              simp only [sm3]; rw [k0, k1, k2]; ring
        _ ≤ _ := add_le_add h2 h3
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have := fin 1 (Or.inl rfl) (by rw [one_mul]; exact he)
      rwa [one_mul] at this
    · have := fin (-1) (Or.inr rfl) (by rw [neg_one_mul]; exact he)
      rwa [neg_one_mul] at this
end Chem

/-! computation: one step with separate growth rates -/
namespace Chem

structure SF6 where
  H : ℤ
  V : Fm
  E1 : ℕ
  E2 : ℕ
  E3 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ

def gr (m E : ℕ) : ℕ := if m = 0 then E else gro m E

def Row.q6 (r : Row) (F1 F2 F3 E1 E2 E3 : ℕ) : ℕ := r.cxx.natAbs * (F1 * E1) + r.cxy.natAbs * min (F1 * E2) (E1 * F2) +
  r.cxz.natAbs * min (F1 * E3) (E1 * F3) + r.cyy.natAbs * (F2 * E2) + r.cyz.natAbs * min (F2 * E3) (E2 * F3) +
  r.czz.natAbs * (F3 * E3)

/-- conditions of one step in a frame, for given Taylor coefficients (oldest first) -/
def stF6 (F : Fd) (c : Cfg) (S : Sf) (d : SF6) (xs ys zs : List ℤ) : Bool × Sf × ℕ :=
  let w := c.w
  let m := c.m
  let V := c.V
  let VH := c.VH
  let UU := c.UU
  let C : ℤ := 2 ^ (w * (c.a * c.b))
  let Q : ℤ := 2 ^ c.q
  let K : ℕ := F.d * (2 ^ c.q * 2 ^ c.h)
  let X := ho C xs
  let Y := ho C ys
  let Z := ho C zs
  let XX := X * X
  let XY := X * Y
  let XZ := X * Z
  let YY := Y * Y
  let YZ := Y * Z
  let ZZ := Z * Z
  let Rx := K * dh C xs - d.H * F.f0.hz Q X Y Z XX XY XZ YY YZ ZZ
  let Ry := K * dh C ys - d.H * F.f1.hz Q X Y Z XX XY XZ YY YZ ZZ
  let Rz := K * dh C zs - d.H * F.f2.hz Q X Y Z XX XY XZ YY YZ ZZ
  let rx := nv w UU Rx
  let ry := nv w UU Ry
  let rz := nv w UU Rz
  let nX := nv w UU X
  let nY := nv w UU Y
  let nZ := nv w UU Z
  let hM := nv w VH d.H
  let M : ℤ := allNv w V xs + allNv w V ys + allNv w V zs
  let L : ℤ := xs.length + ys.length + zs.length
  let U := d.V.adj
  let D := d.V.det.toNat
  let T := d.V.T
  let T' := S.V.T
  let F1 := d.V.r0.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)
  let F2 := d.V.r1.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)
  let F3 := d.V.r2.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)
  let e12 := gr (d.m2 - d.m1) d.E2
  let e13 := gr (d.m3 - d.m1) d.E3
  let e21 := gr (d.m1 - d.m2) d.E1
  let e23 := gr (d.m3 - d.m2) d.E3
  let e31 := gr (d.m1 - d.m3) d.E1
  let e32 := gr (d.m2 - d.m3) d.E2
  let j := fun u v => (F.jq u v).pk Q X Y Z
  let js := fun u v => decide (8 * (F.jq u v).sz Q M ≤ 2 ^ w)
  let j00 := j U.r0 T.r0
  let j01 := j U.r0 T.r1
  let j02 := j U.r0 T.r2
  let j10 := j U.r1 T.r0
  let j11 := j U.r1 T.r1
  let j12 := j U.r1 T.r2
  let j20 := j U.r2 T.r0
  let j21 := j U.r2 T.r1
  let j22 := j U.r2 T.r2
  let ini := fun u : Tr => (Tr.mk (u.dot T'.r0) (u.dot T'.r1) (u.dot T'.r2)).adot S.s.e1 S.s.e2 S.s.e3
  let s' : St := ⟨sm xs, sm ys, sm zs, gro d.m1 d.E1, gro d.m2 d.E2, gro d.m3 d.E3⟩
  let tr := fun (u : Tr) (m E a b c : ℕ) (n1 n2 n3 : ℤ) =>
    let G1 := d.V.r0.adot a b c
    let G2 := d.V.r1.adot a b c
    let G3 := d.V.r2.adot a b c
    trF u K D m E a b c (F.f0.q6 F1 F2 F3 G1 G2 G3) (F.f1.q6 F1 F2 F3 G1 G2 G3) (F.f2.q6 F1 F2 F3 G1 G2 G3) rx ry rz hM n1 n2 n3
  (allOk w m V xs && allOk w m V ys && allOk w m V zs && nok w m VH d.H &&
    nok w m UU Rx && nok w m UU Ry && nok w m UU Rz && nok w m UU X && nok w m UU Y && nok w m UU Z && okx w m VH d.H &&
    decide ((nv w VH (d.H - cen w d.H) : ℤ) + 2 ^ 20 ≤ cen w d.H) &&
    decide (8 * (K * (L * M) + hM * ((F.S : ℤ) * ((M + Q) * (M + Q))) + 2 * F.S * (M + Q) + M) ≤ 2 ^ w) &&
    nok w m V s'.x && nok w m V s'.y && nok w m V s'.z &&
    decide (0 < d.V.det) &&
    (decide (ini U.r0 ≤ D * d.E1) && decide (ini U.r1 ≤ D * d.E2) && decide (ini U.r2 ≤ D * d.E3)) &&
    (decide (nX + F1 ≤ 16 * 2 ^ c.q) && decide (nY + F2 ≤ 16 * 2 ^ c.q) && decide (nZ + F3 ≤ 16 * 2 ^ c.q)) &&
    ((js U.r0 T.r0 && js U.r0 T.r1 && js U.r0 T.r2) && (js U.r1 T.r0 && js U.r1 T.r1 && js U.r1 T.r2) &&
      (js U.r2 T.r0 && js U.r2 T.r1 && js U.r2 T.r2)) &&
    (okx w m UU j00 && nok w m UU j01 && nok w m UU j02) &&
    (nok w m UU j10 && okx w m UU j11 && nok w m UU j12) &&
    (nok w m UU j20 && nok w m UU j21 && okx w m UU j22) &&
    tr U.r0 d.m1 d.E1 d.E1 e12 e13 (upx w UU j00) (nv w UU j01) (nv w UU j02) &&
    tr U.r1 d.m2 d.E2 e21 d.E2 e23 (nv w UU j10) (upx w UU j11) (nv w UU j12) &&
    tr U.r2 d.m3 d.E3 e31 e32 d.E3 (nv w UU j20) (nv w UU j21) (upx w UU j22), ⟨s', d.V⟩, F2)

variable {c : Cfg} {s : ℝ × ℝ}
open Set

lemma trF_cast6 {F : Fd} {u : Tr} {K D m E E1 E2 E3 F1 F2 F3 G1 G2 G3 r0 r1 r2 hM : ℕ} {n1 n2 n3 : ℤ}
    (h : trF u K D m E E1 E2 E3 (F.f0.q6 F1 F2 F3 G1 G2 G3) (F.f1.q6 F1 F2 F3 G1 G2 G3) (F.f2.q6 F1 F2 F3 G1 G2 G3)
      r0 r1 r2 hM n1 n2 n3 = true) :
    64 * (hM : ℝ) * max 0 (sm3 ![(n1 : ℝ), n2, n3] ![(E1 : ℝ), E2, E3] +
      sm3 (fun j => |u.v j|) (fun j => (F.row j).qm ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3])) +
      64 * sm3 (fun j => |u.v j|) ![(r0 : ℝ), r1, r2] < m * (D * E) * K := by
  have qe : ∀ r : Row, r.qm ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3] = (r.q6 F1 F2 F3 G1 G2 G3 : ℕ) := by
    intro r
    simp only [Row.qm, Row.q6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast [natAbs_cast]; ring_nf
  have e : (fun j => (F.row j).qm ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3]) =
      ![((F.f0.q6 F1 F2 F3 G1 G2 G3 : ℕ) : ℝ), (F.f1.q6 F1 F2 F3 G1 G2 G3 : ℕ), (F.f2.q6 F1 F2 F3 G1 G2 G3 : ℕ)] := by
    funext j; fin_cases j <;> exact qe _
  rw [e, ← adot_cast, ← adot_cast]
  simp only [trF, decide_eq_true_eq] at h
  simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact_mod_cast h

lemma gr_ge (m E : ℕ) : (E : ℝ) * (64 / 63) ^ m ≤ (gr m E : ℕ) := by
  unfold gr; split_ifs with h
  · rw [h]; simp
  · exact gro_ge m E

lemma self_ge (m E : ℕ) : (E : ℝ) * (64 / 63) ^ (m - m) ≤ E := by simp

lemma grow_ge (u : Tr) (m1 m2 m3 E1 E2 E3 : ℕ) : sm3 (fun k => |u.v k|)
    (fun k => ![(E1 : ℝ), E2, E3] k * (64 / 63) ^ (![m1, m2, m3] k)) ≤ (u.adot (gro m1 E1) (gro m2 E2) (gro m3 E3) : ℕ) := by
  rw [adot_cast]
  have h1 := mul_le_mul_of_nonneg_left (gro_ge m1 E1) (abs_nonneg (u.v 0))
  have h2 := mul_le_mul_of_nonneg_left (gro_ge m2 E2) (abs_nonneg (u.v 1))
  have h3 := mul_le_mul_of_nonneg_left (gro_ge m3 E3) (abs_nonneg (u.v 2))
  simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

set_option maxHeartbeats 3200000 in
theorem stF6_sound {F : Fd} (hc : CfgOk c) (hs : Sq s) {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) {S : Sf} {d : SF6} {xs ys zs : List ℤ}
    (h : (stF6 F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).1 = true) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (he : EnF c Φ v s S t0) :
    2 ^ 20 / 2 ^ c.h ≤ c.vH s d.H / 2 ^ c.h ∧
    (∀ σ ∈ Icc 0 (c.vH s d.H / 2 ^ c.h), Φ (t0 + σ) v ∈ Box) ∧
    EnF c Φ v s (stF6 F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).2.1 (t0 + c.vH s d.H / 2 ^ c.h) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, |2 ^ c.q * Φ (t0 + t * (c.vH s d.H / 2 ^ c.h)) v 1 - rho t ((S.s.y :: ys).map (c.val s))| ≤
      (stF6 F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).2.2 := by
  unfold stF6 at h ⊢
  generalize hxs : S.s.x :: xs = lx at *
  generalize hys : S.s.y :: ys = ly at *
  generalize hzs : S.s.z :: zs = lz at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ax, ay⟩, az⟩, aH⟩, aRx⟩, aRy⟩, aRz⟩, aX⟩, aY⟩, aZ⟩, aHu⟩, hlow⟩,
    hbig⟩, nx⟩, ny⟩, nz⟩, hdet⟩, ⟨i1, i2⟩, i3⟩, ⟨b1, b2⟩, b3⟩, ⟨⟨⟨s00, s01⟩, s02⟩, ⟨s10, s11⟩, s12⟩, ⟨s20, s21⟩, s22⟩,
    ⟨j00, j01⟩, j02⟩, ⟨j10, j11⟩, j12⟩, ⟨j20, j21⟩, j22⟩, q1⟩, q2⟩, q3⟩ := h
  simp only [allOk, List.all_eq_true] at ax ay az
  have hw0 : 0 < c.w := by have := hc.w; omega
  have hDa := hc.D
  have hJb := hc.J
  -- abbreviations
  set M : ℤ := allNv c.w c.V lx + allNv c.w c.V ly + allNv c.w c.V lz with hM
  set L : ℤ := lx.length + ly.length + lz.length with hL
  have mx := sum_nv_nonneg c.w c.V lx
  have my := sum_nv_nonneg c.w c.V ly
  have mz := sum_nv_nonneg c.w c.V lz
  have M0 : 0 ≤ M := by positivity
  have hQ1 : (1 : ℤ) ≤ 2 ^ c.q := one_le_pow₀ (by norm_num)
  have hQh1 : (1 : ℤ) ≤ 2 ^ c.h := one_le_pow₀ (by norm_num)
  have L0 : 0 ≤ L := by positivity
  have hMnn : (0 : ℤ) ≤ nv c.w c.VH d.H := by positivity
  have hS0 : (0 : ℤ) ≤ F.S := by positivity
  have hMQ : 0 ≤ M + 2 ^ c.q := by positivity
  have t1 : (0 : ℤ) ≤ ((F.d * (2 ^ c.q * 2 ^ c.h) : ℕ) : ℤ) * (L * M) := by positivity
  have t2 : (0 : ℤ) ≤ nv c.w c.VH d.H * ((F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q))) := by positivity
  have t3 : (0 : ℤ) ≤ 2 * F.S * (M + 2 ^ c.q) := by positivity
  -- representations
  have rX : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Rp (c.pt hc s hs t ht) c.D c.J M (ho (2 ^ (c.w * (c.a * c.b))) lx)
      (rho t (lx.map (c.val s))) := fun t ht =>
    (Rp.ho (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (ax x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega)).mono le_rfl le_rfl
      (by rw [hM]; unfold allNv at *; linarith)
  have rY : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Rp (c.pt hc s hs t ht) c.D c.J M (ho (2 ^ (c.w * (c.a * c.b))) ly)
      (rho t (ly.map (c.val s))) := fun t ht =>
    (Rp.ho (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (ay x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega)).mono le_rfl le_rfl
      (by rw [hM]; unfold allNv at *; linarith)
  have rZ : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Rp (c.pt hc s hs t ht) c.D c.J M (ho (2 ^ (c.w * (c.a * c.b))) lz)
      (rho t (lz.map (c.val s))) := fun t ht =>
    (Rp.ho (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (az x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega)).mono le_rfl le_rfl
      (by rw [hM]; unfold allNv at *; linarith)
  have dlem : ∀ l : List ℤ, (∀ x ∈ l, nok c.w c.m c.V x = true) → allNv c.w c.V l ≤ M →
      (l.length : ℤ) ≤ L → ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) c.D c.J (L * M) (dh (2 ^ (c.w * (c.a * c.b))) l)
      (rdh t (l.map (c.val s))) := fun l hl h1 h2 t ht =>
    (Rp.dh (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (hl x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega) (fun _ _ => by positivity)).mono le_rfl le_rfl
      (mul_le_mul h2 h1 (sum_nv_nonneg c.w c.V l) L0)
  have rdX := dlem lx ax (by linarith) (by rw [hL]; linarith [(Int.natCast_nonneg ly.length), (Int.natCast_nonneg lz.length)])
  have rdY := dlem ly ay (by linarith) (by rw [hL]; linarith [(Int.natCast_nonneg lx.length), (Int.natCast_nonneg lz.length)])
  have rdZ := dlem lz az (by linarith) (by rw [hL]; linarith [(Int.natCast_nonneg lx.length), (Int.natCast_nonneg ly.length)])
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the time step
  have hHabs : |c.vH s d.H| ≤ nv c.w c.VH d.H := by
    obtain ⟨-, h1, h2⟩ := Cfg.rpH hc hs h01 aH
    have h3 := h2.abs_le (Cfg.szH hc hs h01) aH h1
    exact h3
  have hHlow : (2 : ℝ) ^ 20 ≤ c.vH s d.H := by
    obtain ⟨-, h1, h2⟩ := Cfg.rpH hc hs h01 aH
    have h3 := abs_le.1 (h2.cen_le (Cfg.szH hc hs h01) aHu h1)
    have h4 : ((nv c.w c.VH (d.H - cen c.w d.H) : ℕ) : ℝ) + 2 ^ 20 ≤ cen c.w d.H := by exact_mod_cast hlow
    have h5 : -((nv c.w c.VH (d.H - cen c.w d.H) : ℕ) : ℝ) ≤ c.vH s d.H - cen c.w d.H := h3.1
    linarith
  have hMw : 8 * M ≤ 2 ^ c.w := by linarith
  have U := fun t ht => Cfg.szU (t := t) hc hs ht
  -- residuals
  have ab : ∀ {D J : ℕ} {M' r : ℤ} {v : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) D J M' r v → nok c.w c.m c.UU r = true → 8 * M' ≤ 2 ^ c.w →
      |v| ≤ (nv c.w c.UU r : ℕ) := fun t ht h1 h2 h3 => by
    have h4 := h1.abs_le (Cfg.szU hc hs ht) h2 h3
    exact h4
  have rH := fun t ht => (Cfg.rpH (t := t) hc hs ht aH).1
  have md2 : ∀ {M' r : ℤ} {v : ℝ} {P : Pt}, Rp P c.D c.J M' r v →
      Rp P (c.DH + (c.D + c.D)) (c.JH + (c.J + c.J)) M' r v :=
    fun h => h.mono (by omega) (by omega) le_rfl
  have aK : |((F.d * (2 ^ c.q * 2 ^ c.h) : ℕ) : ℤ)| = ((F.d * (2 ^ c.q * 2 ^ c.h) : ℕ) : ℤ) := abs_of_nonneg (by positivity)
  generalize hK : F.d * (2 ^ c.q * 2 ^ c.h) = K at *
  have hKr : (K : ℝ) = F.d * (2 ^ c.q * 2 ^ c.h) := by rw [← hK]; push_cast; ring
  generalize hXX : ho (2 ^ (c.w * (c.a * c.b))) lx = X at *
  generalize hYY : ho (2 ^ (c.w * (c.a * c.b))) ly = Y at *
  generalize hZZ : ho (2 ^ (c.w * (c.a * c.b))) lz = Z at *
  have hres : ∀ (i : Fin 3) (l : List ℤ), (∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) c.D c.J (L * M) (dh (2 ^ (c.w * (c.a * c.b))) l) (rdh t (l.map (c.val s)))) →
      nok c.w c.m c.UU (K * dh (2 ^ (c.w * (c.a * c.b))) l -
        d.H * (F.row i).hz (2 ^ c.q) X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z)) = true →
      ∀ t ∈ Icc (0 : ℝ) 1, |F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * rdh t (l.map (c.val s)) - c.vH s d.H *
        (F.row i).hom (2 ^ c.q) (rho t (lx.map (c.val s))) (rho t (ly.map (c.val s))) (rho t (lz.map (c.val s)))| ≤
        (nv c.w c.UU (K * dh (2 ^ (c.w * (c.a * c.b))) l -
        d.H * (F.row i).hz (2 ^ c.q) X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z)) : ℕ) := by
    intro i l hl hn t ht
    have r1 := (rX t ht).row (F.row i) (Q := 2 ^ c.q) (by positivity) (rY t ht) (rZ t ht)
      (by show c.D + c.D < c.a; omega) (by show c.J + c.J < c.b; omega)
    have h1 := ((md2 ((hl t ht).smul K)).sub ((rH t ht).mul r1
      (by show c.DH + (c.D + c.D) < c.a; omega) (by show c.JH + (c.J + c.J) < c.b; omega)))
    have k1 : ((F.row i).sz : ℤ) ≤ F.S := by exact_mod_cast F.S_le i
    have k2 : (nv c.w c.VH d.H : ℤ) * (((F.row i).sz : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q))) ≤
        nv c.w c.VH d.H * ((F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q))) := by gcongr
    have h2 := ab t ht h1 hn (by rw [aK]; linarith)
    push_cast at h2
    rw [hKr] at h2
    exact h2
  have hQc : (((2 : ℤ) ^ c.q : ℤ) : ℝ) = 2 ^ c.q := by push_cast; rfl
  have hj := fun (u v : Tr) t ht => (rX t ht).jq F u v (Q := 2 ^ c.q) (by positivity) (rY t ht) (rZ t ht)
  simp only [hQc] at hj
  have up : ∀ {D J : ℕ} {M' r : ℤ} {v : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) D J M' r v → okx c.w c.m c.UU r = true → 8 * M' ≤ 2 ^ c.w →
      v ≤ (upx c.w c.UU r : ℤ) := fun t ht h1 h2 h3 => by
    have h4 := (abs_le.1 (h1.cen_le (Cfg.szU hc hs ht) h2 h3)).2
    unfold upx
    push_cast at h4 ⊢
    exact sub_le_iff_le_add'.1 h4
  have hnX := fun t ht => ab t ht (rX t ht) aX hMw
  have hnY := fun t ht => ab t ht (rY t ht) aY hMw
  have hnZ := fun t ht => ab t ht (rZ t ht) aZ hMw
  have z1 : rho 0 (lx.map (c.val s)) = c.val s S.s.x := by rw [← hxs]; exact rho_zero _ _
  have z2 : rho 0 (ly.map (c.val s)) = c.val s S.s.y := by rw [← hys]; exact rho_zero _ _
  have z3 : rho 0 (lz.map (c.val s)) = c.val s S.s.z := by rw [← hzs]; exact rho_zero _ _
  have hH0 : 0 < c.vH s d.H := lt_of_lt_of_le (by positivity) hHlow
  obtain ⟨ε, e1, e2, e3, w1, w2, w3⟩ := he
  have hD : ((d.V.det.toNat : ℕ) : ℝ) = (d.V.det : ℤ) := by
    have : ((d.V.det.toNat : ℕ) : ℤ) = d.V.det := Int.toNat_of_nonneg hdet.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hD0 : (0 : ℝ) < d.V.det.toNat := by rw [hD]; exact_mod_cast hdet
  have hini : ∀ (u : Tr) (E : ℕ), (Tr.mk (u.dot S.V.T.r0) (u.dot S.V.T.r1) (u.dot S.V.T.r2)).adot S.s.e1 S.s.e2 S.s.e3 ≤
      d.V.det.toNat * E → |sm3 u.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
        d.V.det.toNat * E := by
    intro u E h
    have h1 : sm3 u.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j) =
        sm3 (Tr.mk (u.dot S.V.T.r0) (u.dot S.V.T.r1) (u.dot S.V.T.r2)).v ε := by
      simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Tr.v, w1, w2, w3, Tr.dot, Fm.T]
      push_cast; ring
    rw [h1]
    have h2 := sm3_abs (a := (Tr.mk (u.dot S.V.T.r0) (u.dot S.V.T.r1) (u.dot S.V.T.r2)).v) (b := ε)
      (B := ![(S.s.e1 : ℝ), S.s.e2, S.s.e3]) (by intro j; fin_cases j; exacts [e1, e2, e3])
    refine h2.trans ?_
    rw [← adot_cast]
    exact_mod_cast h
  have main := step_real6 C hv ht0 (Q := 2 ^ c.q) (Qh := 2 ^ c.h) (H := c.vH s d.H)
    (by positivity) (by positivity) hH0.le ((le_abs_self _).trans hHabs)
    (X := ![fun t => rho t (lx.map (c.val s)), fun t => rho t (ly.map (c.val s)), fun t => rho t (lz.map (c.val s))])
    (X' := ![fun t => rdh t (lx.map (c.val s)), fun t => rdh t (ly.map (c.val s)), fun t => rdh t (lz.map (c.val s))])
    (fun i t => by fin_cases i <;> exact rho_der _ t)
    (U := d.V.adj.mt) (V := d.V.mt) hD0 (by
      intro l j
      have := adj_inv d.V l j
      rw [hD]; exact this)
    (E := ![(d.E1 : ℝ), d.E2, d.E3])
    (Ei := ![![(d.E1 : ℝ), gr (d.m2 - d.m1) d.E2, gr (d.m3 - d.m1) d.E3], ![(gr (d.m1 - d.m2) d.E1 : ℝ), d.E2, gr (d.m3 - d.m2) d.E3],
      ![(gr (d.m1 - d.m3) d.E1 : ℝ), gr (d.m2 - d.m3) d.E2, d.E3]])
    (Eb := ![![(d.V.r0.adot d.E1 (gr (d.m2 - d.m1) d.E2) (gr (d.m3 - d.m1) d.E3) : ℕ), (d.V.r1.adot d.E1 (gr (d.m2 - d.m1) d.E2) (gr (d.m3 - d.m1) d.E3) : ℕ),
        (d.V.r2.adot d.E1 (gr (d.m2 - d.m1) d.E2) (gr (d.m3 - d.m1) d.E3) : ℕ)],
      ![(d.V.r0.adot (gr (d.m1 - d.m2) d.E1) d.E2 (gr (d.m3 - d.m2) d.E3) : ℕ), (d.V.r1.adot (gr (d.m1 - d.m2) d.E1) d.E2 (gr (d.m3 - d.m2) d.E3) : ℕ),
        (d.V.r2.adot (gr (d.m1 - d.m2) d.E1) d.E2 (gr (d.m3 - d.m2) d.E3) : ℕ)],
      ![(d.V.r0.adot (gr (d.m1 - d.m3) d.E1) (gr (d.m2 - d.m3) d.E2) d.E3 : ℕ), (d.V.r1.adot (gr (d.m1 - d.m3) d.E1) (gr (d.m2 - d.m3) d.E2) d.E3 : ℕ),
        (d.V.r2.adot (gr (d.m1 - d.m3) d.E1) (gr (d.m2 - d.m3) d.E2) d.E3 : ℕ)]])
    (B := ![(d.V.r0.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3) : ℝ), d.V.r1.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3),
      d.V.r2.adot (gro d.m1 d.E1) (gro d.m2 d.E2) (gro d.m3 d.E3)]) (m := ![d.m1, d.m2, d.m3])
    (N := ![(nv c.w c.UU X : ℝ), nv c.w c.UU Y, nv c.w c.UU Z])
    (r := ![_, _, _]) (n := ![![_, _, _], ![_, _, _], ![_, _, _]])
    (by intro i; fin_cases i
        · exact hres 0 lx rdX aRx
        · exact hres 1 ly rdY aRy
        · exact hres 2 lz rdZ aRz)
    (by intro i j t ht; fin_cases i <;> fin_cases j
        · exact up t ht (hj d.V.adj.r0 d.V.T.r0 t ht) j00 s00
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r0 d.V.T.r1 t ht) j01 s01)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r0 d.V.T.r2 t ht) j02 s02)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r1 d.V.T.r0 t ht) j10 s10)
        · exact up t ht (hj d.V.adj.r1 d.V.T.r1 t ht) j11 s11
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r1 d.V.T.r2 t ht) j12 s12)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r2 d.V.T.r0 t ht) j20 s20)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r2 d.V.T.r1 t ht) j21 s21)
        · exact up t ht (hj d.V.adj.r2 d.V.T.r2 t ht) j22 s22)
    (by intro i j hij t ht; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r0 d.V.T.r1 t ht) j01 s01)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r0 d.V.T.r2 t ht) j02 s02)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r1 d.V.T.r0 t ht) j10 s10)).1
        · exact absurd rfl hij
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r1 d.V.T.r2 t ht) j12 s12)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r2 d.V.T.r0 t ht) j20 s20)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r2 d.V.T.r1 t ht) j21 s21)).1
        · exact absurd rfl hij)
    (by intro i; fin_cases i
        · exact hnX
        · exact hnY
        · exact hnZ)
    (by
      have hz : (fun j : Fin 3 => (2 : ℝ) ^ c.q * Φ t0 v j - (![fun t => rho t (lx.map (c.val s)), fun t => rho t (ly.map (c.val s)),
          fun t => rho t (lz.map (c.val s))] : Fin 3 → ℝ → ℝ) j 0) =
          fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j := by
        funext j; fin_cases j
        · show _ - rho 0 (lx.map (c.val s)) = _; rw [z1]; rfl
        · show _ - rho 0 (ly.map (c.val s)) = _; rw [z2]; rfl
        · show _ - rho 0 (lz.map (c.val s)) = _; rw [z3]; rfl
      rw [hz]
      intro i; fin_cases i
      · exact hini d.V.adj.r0 d.E1 i1
      · exact hini d.V.adj.r1 d.E2 i2
      · exact hini d.V.adj.r2 d.E3 i3)
    (by intro i k; fin_cases i <;> fin_cases k <;> first | exact gr_ge _ _ | exact self_ge _ _)
    (by intro i; fin_cases i <;> rfl)
    (by intro i l; fin_cases i <;> fin_cases l <;> exact adot_cast _ _ _ _)
    (by intro l; fin_cases l <;> exact grow_ge _ _ _ _ _ _ _)
    (by intro i; rw [← hKr]; fin_cases i
        · exact trF_cast6 (F := F) (u := d.V.adj.r0) q1
        · exact trF_cast6 (F := F) (u := d.V.adj.r1) q2
        · exact trF_cast6 (F := F) (u := d.V.adj.r2) q3)
    (by intro i; fin_cases i
        · show (nv c.w c.UU X : ℝ) + (d.V.r0.adot _ _ _ : ℕ) ≤ 16 * 2 ^ c.q
          exact_mod_cast b1
        · show (nv c.w c.UU Y : ℝ) + (d.V.r1.adot _ _ _ : ℕ) ≤ 16 * 2 ^ c.q
          exact_mod_cast b2
        · show (nv c.w c.UU Z : ℝ) + (d.V.r2.adot _ _ _ : ℕ) ≤ 16 * 2 ^ c.q
          exact_mod_cast b3)
  have hT : 0 < c.vH s d.H / 2 ^ c.h := by positivity
  have sv : ∀ l : List ℤ, (∀ x ∈ l, nok c.w c.m c.V x = true) → allNv c.w c.V l ≤ M →
      nok c.w c.m c.V (sm l) = true → c.val s (sm l) = rho 1 (l.map (c.val s)) := by
    intro l hl h1 h2
    have h3 := Rp.sm (P := c.pt hc s hs 0 h01) (fun x hx => (Cfg.rpV hc hs h01 (hl x hx)).1)
    exact (vl_eq0 (Cfg.szV hc hs h01) h2 h3 (by unfold allNv at h1; show 8 * _ ≤ (2 : ℤ) ^ c.w; linarith)).symm
  refine ⟨by gcongr, fun σ hσ => ?_, ?_, fun t ht => ?_⟩
  · have := (main (σ / (c.vH s d.H / 2 ^ c.h)) ⟨div_nonneg hσ.1 hT.le, (div_le_one hT).2 hσ.2⟩).2.2
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  · obtain ⟨m0, -⟩ := main 1 h11
    simp only [one_mul] at m0
    refine EnF.of_frame (S := ⟨⟨sm lx, sm ly, sm lz, gro d.m1 d.E1, gro d.m2 d.E2, gro d.m3 d.E3⟩, d.V⟩) hdet ?_ ?_ ?_
    · refine (le_of_eq ?_).trans ((m0 0).trans (mul_le_mul_of_nonneg_left (gro_ge d.m1 d.E1) hD0.le))
      show |sm3 d.V.adj.r0.v _| = |sm3 d.V.adj.r0.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
    · refine (le_of_eq ?_).trans ((m0 1).trans (mul_le_mul_of_nonneg_left (gro_ge d.m2 d.E2) hD0.le))
      show |sm3 d.V.adj.r1.v _| = |sm3 d.V.adj.r1.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
    · refine (le_of_eq ?_).trans ((m0 2).trans (mul_le_mul_of_nonneg_left (gro_ge d.m3 d.E3) hD0.le))
      show |sm3 d.V.adj.r2.v _| = |sm3 d.V.adj.r2.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
  · have h2 := (main t ht).2.1 1
    exact h2
end Chem

namespace Chem
open Set

lemma Tr.beq_eq {u v : Tr} (h : u.beq v = true) : u = v := by
  cases u; cases v
  simp only [Tr.beq, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Tr.mk.injEq]; tauto

lemma val_sub_le {c : Cfg} (hc : CfgOk c) {s : ℝ × ℝ} (hs : Sq s) {a b : ℤ} (ha : nok c.w c.m c.V a = true)
    (hb : nok c.w c.m c.V b = true) (hd : nok c.w c.m c.V (a - b) = true)
    (h8 : 8 * ((nv c.w c.V a : ℤ) + nv c.w c.V b) ≤ 2 ^ c.w) : |c.val s a - c.val s b| ≤ nv c.w c.V (a - b) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := ((Cfg.rpV hc hs h01 ha).1).sub (Cfg.rpV hc hs h01 hb).1
  have h2 := vl_eq0 (Cfg.szV hc hs h01) hd h1 (by show 8 * _ ≤ (2 : ℤ) ^ c.w; exact h8)
  rw [h2]
  exact vl_abs (Cfg.szV hc hs h01) hd

lemma adj_mul (V : Fm) (ε : Fin 3 → ℝ) (k : Fin 3) :
    sm3 (V.adj.mt k) (fun l => V.mt l 0 * ε 0 + V.mt l 1 * ε 1 + V.mt l 2 * ε 2) = (V.det : ℤ) * ε k := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h, i⟩⟩ := V
  fin_cases k <;> simp [sm3, Fm.mt, Tr.v, Fm.adj, Fm.T, Tr.crs, Fm.det, Tr.dot] <;> ring

lemma EnF.rnd {c : Cfg} (hc : CfgOk c) {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {s : ℝ × ℝ} (hs : Sq s)
    {S S' : Sf} {t0 : ℝ} (he : EnF c Φ v s S t0) (h : S.rnd c S' = true) : EnF c Φ v s S' t0 := by
  simp only [Sf.rnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨v0, v1⟩, v2⟩, hdet⟩, ⟨⟨x1, x2⟩, x3⟩, x4⟩, ⟨⟨y1, y2⟩, y3⟩, y4⟩, ⟨⟨z1, z2⟩, z3⟩, z4⟩, g1⟩, g2⟩, g3⟩ := h
  have hV : S'.V = S.V := by
    have a0 := Tr.beq_eq v0; have a1 := Tr.beq_eq v1; have a2 := Tr.beq_eq v2
    cases hS : S'.V; cases hS' : S.V; simp_all
  have dx := val_sub_le hc hs x1 x2 x3 x4
  have dy := val_sub_le hc hs y1 y2 y3 y4
  have dz := val_sub_le hc hs z1 z2 z3 z4
  obtain ⟨ε, e1, e2, e3, w1, w2, w3⟩ := he
  have hD : ((S.V.det.toNat : ℕ) : ℝ) = (S.V.det : ℤ) := by
    have : ((S.V.det.toNat : ℕ) : ℤ) = S.V.det := Int.toNat_of_nonneg hdet.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hD0 : (0 : ℝ) < S.V.det.toNat := by rw [hD]; exact_mod_cast hdet
  set δ : Fin 3 → ℝ := ![c.val s S.s.x - c.val s S'.s.x, c.val s S.s.y - c.val s S'.s.y, c.val s S.s.z - c.val s S'.s.z] with hδ
  have key : ∀ (i : Fin 3) (E E' : ℕ), |ε i| ≤ E → S.V.det.toNat * E + (match i with | 0 => S.V.adj.r0 | 1 => S.V.adj.r1 | 2 => S.V.adj.r2).adot
      (nv c.w c.V (S.s.x - S'.s.x)) (nv c.w c.V (S.s.y - S'.s.y)) (nv c.w c.V (S.s.z - S'.s.z)) ≤ S.V.det.toNat * E' →
      |sm3 (S.V.adj.mt i) (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S'.s.x, c.val s S'.s.y, c.val s S'.s.z] j)| ≤
        S.V.det.toNat * E' := by
    intro i E E' hE hg
    have e : sm3 (S.V.adj.mt i) (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S'.s.x, c.val s S'.s.y, c.val s S'.s.z] j) =
        S.V.det.toNat * ε i + sm3 (S.V.adj.mt i) δ := by
      have q0 : (2 : ℝ) ^ c.q * Φ t0 v 0 - c.val s S'.s.x = S.V.mt 0 0 * ε 0 + S.V.mt 0 1 * ε 1 + S.V.mt 0 2 * ε 2 + δ 0 := by
        simp only [hδ, Fm.mt, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      have q1 : (2 : ℝ) ^ c.q * Φ t0 v 1 - c.val s S'.s.y = S.V.mt 1 0 * ε 0 + S.V.mt 1 1 * ε 1 + S.V.mt 1 2 * ε 2 + δ 1 := by
        simp only [hδ, Fm.mt, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      have q2 : (2 : ℝ) ^ c.q * Φ t0 v 2 - c.val s S'.s.z = S.V.mt 2 0 * ε 0 + S.V.mt 2 1 * ε 1 + S.V.mt 2 2 * ε 2 + δ 2 := by
        simp only [hδ, Fm.mt, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      rw [hD, ← adj_mul S.V ε i]
      simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [q0, q1, q2]; ring
    rw [e]
    have h2 := sm3_abs (a := S.V.adj.mt i) (b := δ)
      (B := ![(nv c.w c.V (S.s.x - S'.s.x) : ℝ), nv c.w c.V (S.s.y - S'.s.y), nv c.w c.V (S.s.z - S'.s.z)])
      (by intro j; fin_cases j; exacts [dx, dy, dz])
    have h3 : |(S.V.det.toNat : ℝ) * ε i| ≤ S.V.det.toNat * E := by
      rw [abs_mul, abs_of_pos hD0]; gcongr
    have h4 : (S.V.det.toNat : ℝ) * E + sm3 (fun j => |S.V.adj.mt i j|)
        ![(nv c.w c.V (S.s.x - S'.s.x) : ℝ), nv c.w c.V (S.s.y - S'.s.y), nv c.w c.V (S.s.z - S'.s.z)] ≤ S.V.det.toNat * E' := by
      have h5 : ((S.V.det.toNat * E + (match i with | 0 => S.V.adj.r0 | 1 => S.V.adj.r1 | 2 => S.V.adj.r2).adot
        (nv c.w c.V (S.s.x - S'.s.x)) (nv c.w c.V (S.s.y - S'.s.y)) (nv c.w c.V (S.s.z - S'.s.z)) : ℕ) : ℝ) ≤
          ((S.V.det.toNat * E' : ℕ) : ℝ) := by exact_mod_cast hg
      rw [Nat.cast_add, adot_cast] at h5
      push_cast at h5
      refine le_trans (le_of_eq ?_) h5
      congr 1
      fin_cases i <;> rfl
    exact (abs_add_le _ _).trans ((add_le_add h3 h2).trans h4)
  refine EnF.of_frame (by rw [hV]; exact hdet) ?_ ?_ ?_ <;> rw [hV]
  · exact key 0 _ _ e1 g1
  · exact key 1 _ _ e2 g2
  · exact key 2 _ _ e3 g3

/-- as `Good`, for states with frames -/
def GoodF (F : Fd) (c : Cfg) (S S' : Sf) (T : ℝ × ℝ → ℝ) : Prop :=
  Continuous T ∧ ∀ Φ, CF F Φ → ∀ s, Sq s → ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ t0, 0 ≤ t0 →
    EnF c Φ v s S t0 → 2 ^ 20 / 2 ^ c.h ≤ T s ∧ (∀ σ ∈ Icc 0 (T s), Φ (t0 + σ) v ∈ Box) ∧
      EnF c Φ v s S' (t0 + T s)

lemma GoodF.comp {F : Fd} {c : Cfg} {S S' S'' : Sf} {T T' : ℝ × ℝ → ℝ} (h : GoodF F c S S' T) (h' : GoodF F c S' S'' T') :
    GoodF F c S S'' (fun s => T s + T' s) := by
  refine ⟨h.1.add h'.1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
  have hp : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  obtain ⟨b1, b2, b3⟩ := h'.2 Φ C s hs v hv (t0 + T s) (by linarith) a3
  refine ⟨by linarith, fun σ hσ => ?_, by rw [← add_assoc]; exact b3⟩
  by_cases h1 : σ ≤ T s
  · exact a2 σ ⟨hσ.1, h1⟩
  · have := b2 (σ - T s) ⟨by linarith, by linarith [hσ.2]⟩
    rwa [show t0 + T s + (σ - T s) = t0 + σ by ring] at this

def GoesF (F : Fd) (c : Cfg) (S S' : Sf) : Prop := ∃ T, GoodF F c S S' T

lemma GoesF.trans {F : Fd} {c : Cfg} {S S' S'' : Sf} (h : GoesF F c S S') (h' : GoesF F c S' S'') : GoesF F c S S'' := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  exact ⟨_, h.comp h'⟩

lemma GoesF.goes {F : Fd} {c : Cfg} {S : St} {S' : Sf} (h : GoesF F c ⟨S, idF⟩ S') : Goes F c S S'.out := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T, h1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h2 Φ C s hs v hv t0 ht0 (EnF.of_enc he)
  exact ⟨a1, a2, a3.out⟩
end Chem

/-! the logarithm of the first component along a step -/
namespace Chem
open Set

/-- the first equation is `x' = x (cx + cxy y) / d` -/
def Fd.pure (F : Fd) : Bool := F.f0.c0 == 0 && F.f0.cy == 0 && F.f0.cz == 0 && F.f0.cxx == 0 && F.f0.cxz == 0 &&
  F.f0.cyy == 0 && F.f0.cyz == 0 && F.f0.czz == 0

/-- integral of a polynomial given by its coefficients -/
noncomputable def ri (t : ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | n, x :: l => t ^ (n + 1) / (n + 1) * x + ri t (n + 1) l

lemma ri_der : ∀ (l : List ℝ) (n : ℕ) (t : ℝ), HasDerivAt (fun t => ri t n l) (t ^ n * rho t l) t
  | [], n, t => by simpa [ri, rho] using hasDerivAt_const t (0 : ℝ)
  | x :: l, n, t => by
    have h1 := (((hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)).mul_const x).add (ri_der l (n + 1) t)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    refine (HasDerivAt.congr_deriv (f := fun t => ri t n (x :: l)) h1 ?_)
    simp only [rho, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

lemma ri_zero : ∀ (l : List ℝ) (n : ℕ), ri 0 n l = 0
  | [], _ => rfl
  | x :: l, n => by simp [ri, ri_zero l]

lemma CF.der0 {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) (hF : F.pure = true) {v : Fin 3 → ℝ} {t : ℝ}
    (hb : Φ t v ∈ Box) : HasDerivAt (fun t => Φ t v 0) (Φ t v 0 * ((F.f0.cx + F.f0.cxy * Φ t v 1) / F.d)) t := by
  have h := C.comp v t 0
  rw [cfld_eq hb] at h
  simp only [Fd.pure, Bool.and_eq_true, beq_iff_eq] at hF
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hF
  refine h.congr_deriv ?_
  simp only [pf, Fd.row, Matrix.cons_val_zero, Row.ev, h1, h2, h3, h4, h5, h6, h7, h8]
  push_cast; ring

/-- comparison: a growth rate close to a polynomial -/
lemma log_cmp {g r A a : ℝ → ℝ} {ε P : ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g t * r t) t)
    (hA : ∀ t, HasDerivAt A (a t) t) (hr : ∀ t ∈ Icc (0 : ℝ) 1, |r t - a t| ≤ ε) (g0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t)
    (h0 : g 0 = Real.exp P) (hA0 : A 0 = 0) : ∃ P', g 1 = Real.exp P' ∧ |P' - P - A 1| ≤ ε := by
  have hh : ∀ (σ : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => g t * Real.exp (-P - A t - σ * t))
      (g t * Real.exp (-P - A t - σ * t) * (r t - a t - σ)) t := by
    intro σ t ht
    have h1 : HasDerivAt (fun t => -P - A t - σ * t) (-(a t) - σ) t := by
      exact (((hA t).const_sub (-P)).sub ((hasDerivAt_id t).const_mul σ)).congr_deriv (by simp)
    exact ((hg t ht).mul h1.exp).congr_deriv (by ring)
  have cont : ∀ σ : ℝ, ContinuousOn (fun t => g t * Real.exp (-P - A t - σ * t)) (Icc 0 1) :=
    fun σ t ht => (hh σ t ht).continuousAt.continuousWithinAt
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have up : g 1 ≤ Real.exp (P + A 1 + ε) := by
    have h1 := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) (cont ε)
      (fun t ht => (hh ε t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hh ε t (interior_subset ht)).deriv]
        have := (abs_le.1 (hr t (interior_subset ht))).2
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (g0 t (interior_subset ht)) (Real.exp_pos _).le) (by linarith)) i0 i1 zero_le_one
    simp only [h0, hA0, ← Real.exp_add, mul_zero, mul_one] at h1
    rw [show P + (-P - 0 - 0) = 0 by ring, Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (P + A 1 + ε)).le
    rwa [mul_assoc, ← Real.exp_add, show -P - A 1 - ε + (P + A 1 + ε) = 0 by ring, Real.exp_zero, mul_one, one_mul] at h2
  have lo : Real.exp (P + A 1 - ε) ≤ g 1 := by
    have h1 := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) (cont (-ε))
      (fun t ht => (hh (-ε) t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hh (-ε) t (interior_subset ht)).deriv]
        have := (abs_le.1 (hr t (interior_subset ht))).1
        exact mul_nonneg (mul_nonneg (g0 t (interior_subset ht)) (Real.exp_pos _).le) (by linarith)) i0 i1 zero_le_one
    simp only [h0, hA0, ← Real.exp_add, mul_zero, mul_one] at h1
    rw [show P + (-P - 0 - 0) = 0 by ring, Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (P + A 1 - ε)).le
    rwa [mul_assoc, ← Real.exp_add, show -P - A 1 - -ε + (P + A 1 - ε) = 0 by ring, Real.exp_zero, mul_one, one_mul] at h2
  have pos : 0 < g 1 := (Real.exp_pos _).trans_le lo
  refine ⟨Real.log (g 1), (Real.exp_log pos).symm, abs_le.2 ⟨?_, ?_⟩⟩
  · have := (Real.le_log_iff_exp_le pos).2 lo; linarith
  · have := (Real.log_le_iff_le_exp pos).2 up; linarith

/-- change of the logarithm over a step -/
lemma step_log {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) (hF : F.pure = true) (hd : 0 < F.d) {v : Fin 3 → ℝ}
    (hv : ∀ i, 0 ≤ v i) {t0 Q Qh H hM B P Λ : ℝ} (ht0 : 0 ≤ t0) (hQ : 0 < Q) (hQh : 0 < Qh) (hH : 0 < H) (hHM : H ≤ hM)
    (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) {l : List ℝ}
    (hb : ∀ σ ∈ Icc 0 (H / Qh), Φ (t0 + σ) v ∈ Box)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, |Q * Φ (t0 + t * (H / Qh)) v 1 - rho t l| ≤ B) (h0 : Φ t0 v 0 = Real.exp P) :
    ∃ P', Φ (t0 + H / Qh) v 0 = Real.exp P' ∧
      |F.d * (Q * Qh) * Λ * P' - (F.d * (Q * Qh) * Λ * P + H * (F.f0.cx * (Λ * Q) + F.f0.cxy * (Λ * ri 1 0 l)))| ≤
        hM * (Λ * (|(F.f0.cxy : ℝ)| * B)) := by
  have hdr : (0 : ℝ) < F.d := by exact_mod_cast hd
  have hK : 0 < F.d * (Q * Qh) := by positivity
  have hτ : 0 < H / Qh := by positivity
  obtain ⟨P', h1, h2⟩ := log_cmp (g := fun t => Φ (t0 + t * (H / Qh)) v 0)
    (r := fun t => (F.f0.cx + F.f0.cxy * Φ (t0 + t * (H / Qh)) v 1) / F.d * (H / Qh))
    (A := fun t => H / (F.d * (Q * Qh)) * (F.f0.cx * (Q * t) + F.f0.cxy * ri t 0 l))
    (a := fun t => H / (F.d * (Q * Qh)) * (F.f0.cx * Q + F.f0.cxy * rho t l))
    (ε := H / (F.d * (Q * Qh)) * (|(F.f0.cxy : ℝ)| * B)) (P := P)
    (by
      intro t ht
      have hm : t0 + t * (H / Qh) ∈ (univ : Set ℝ) := trivial
      have e := C.der0 hF (hb (t * (H / Qh)) ⟨mul_nonneg ht.1 hτ.le, by nlinarith [ht.2]⟩)
      have e2 : HasDerivAt (fun t => t0 + t * (H / Qh)) (H / Qh) t := by
        simpa using ((hasDerivAt_id t).mul_const (H / Qh)).const_add t0
      have e3 := HasDerivAt.comp t e e2
      exact e3.congr_deriv (by ring))
    (by
      intro t
      have e1 := ((((hasDerivAt_id t).const_mul Q).const_mul (F.f0.cx : ℝ)).add ((ri_der l 0 t).const_mul (F.f0.cxy : ℝ))).const_mul
        (H / (F.d * (Q * Qh)))
      exact e1.congr_deriv (by simp))
    (by
      intro t ht
      have e : (F.f0.cx + F.f0.cxy * Φ (t0 + t * (H / Qh)) v 1) / F.d * (H / Qh) -
          H / (F.d * (Q * Qh)) * (F.f0.cx * Q + F.f0.cxy * rho t l) =
          H / (F.d * (Q * Qh)) * (F.f0.cxy * (Q * Φ (t0 + t * (H / Qh)) v 1 - rho t l)) := by
        field_simp; ring
      rw [e, abs_mul, abs_of_pos (div_pos hH hK), abs_mul]
      gcongr
      exact hy t ht)
    (fun t ht => C.nonneg hv 0 _ (add_nonneg ht0 (mul_nonneg ht.1 hτ.le)))
    (by simpa using h0) (by simp [ri_zero])
  refine ⟨P', by simpa using h1, ?_⟩
  have e : F.d * (Q * Qh) * Λ * P' - (F.d * (Q * Qh) * Λ * P + H * (F.f0.cx * (Λ * Q) + F.f0.cxy * (Λ * ri 1 0 l))) =
      F.d * (Q * Qh) * Λ * (P' - P - H / (F.d * (Q * Qh)) * (F.f0.cx * (Q * 1) + F.f0.cxy * ri 1 0 l)) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ F.d * (Q * Qh) * Λ * (H / (F.d * (Q * Qh)) * (|(F.f0.cxy : ℝ)| * B)) := by gcongr
    _ = H * (Λ * (|(F.f0.cxy : ℝ)| * B)) := by field_simp
    _ ≤ _ := by gcongr
end Chem

/-! computation: runs which also follow the logarithm of the first component -/
namespace Chem

/-- least common multiple of `1, .., n` -/
def lcu : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcu n) (n + 1)

/-- `L` times the integral over a step -/
def ig (L : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | n, x :: l => ((L / (n + 1) : ℕ) : ℤ) * x + ig L (n + 1) l

/-- state with a frame, and `U ≈ D0 log x` with `l1 U ≤ M` and error `e` -/
structure SU where
  s : Sf
  U : ℤ
  M : ℤ
  e : ℕ

def Cfg.VV (c : Cfg) : ℕ := allow c.w c.a (c.D + c.DH) (c.J + c.JH + 1)
def Fd.D0 (F : Fd) (c : Cfg) : ℕ := F.d * (2 ^ c.q * 2 ^ c.h) * lcu (c.N + 1)

/-- what is done after a step: nothing, round `U`, forget `x ≤ e^(-n)` (`k`: keeping the frame), restore `x` near `e^(-n)` -/
inductive Ev
  | no
  | u (r : ℕ)
  | z (n : ℕ)
  | k (n : ℕ)
  | t (n sh r : ℕ)

/-- `2^150 / e` -/
def cE : ℕ := 525055083605898956341513190315239211749778945

/-- rounding of all digits to multiples of `2^k` -/
def rnn (w U V k : ℕ) (c : ℤ) : ℤ := rnd w U V k (c + (U * 2 ^ (k - 1) : ℕ))

def evU (F : Fd) (c : Cfg) : Ev → SU → Bool × SU
  | .no, S => (true, S)
  | .u r, S =>
    let V := c.VV
    let R := rnn c.w V V r S.U
    let n := nv c.w V R
    (nok c.w c.m V R && nok c.w c.m V (S.U - 2 ^ r * R) && decide (8 * (S.M + 2 ^ r * n) ≤ 2 ^ c.w),
      ⟨S.s, 2 ^ r * R, 2 ^ r * n, S.e + nv c.w V (S.U - 2 ^ r * R)⟩)
  | .z n, S =>
    let V := c.VV
    let g := cen c.w S.U
    (nok c.w c.m V (S.U - g) && decide (8 * S.M ≤ 2 ^ c.w) && nok c.w c.m c.V 0 &&
      decide (g + nv c.w V (S.U - g) + S.e ≤ -((n * F.D0 c : ℕ) : ℤ)),
      ⟨⟨⟨0, S.s.s.y, S.s.s.z, (cE + 1) ^ n * 2 ^ c.q / 2 ^ (150 * n) + 1, S.s.out.e2, S.s.out.e3⟩, idF⟩, S.U, S.M, S.e⟩)
  | .k n, S =>
    let V := c.VV
    let g := cen c.w S.U
    (nok c.w c.m V (S.U - g) && decide (8 * S.M ≤ 2 ^ c.w) && nok c.w c.m c.V 0 &&
      decide (g + nv c.w V (S.U - g) + S.e ≤ -((n * F.D0 c : ℕ) : ℤ)) &&
      decide (S.s.s.x = 0 ∧ S.s.V.r0.b = 0 ∧ S.s.V.r0.c = 0 ∧ S.s.V.r0.a ≠ 0),
      ⟨⟨⟨0, S.s.s.y, S.s.s.z, ((cE + 1) ^ n * 2 ^ c.q / 2 ^ (150 * n) + 1) / S.s.V.r0.a.natAbs + 1, S.s.s.e2, S.s.s.e3⟩,
        S.s.V⟩, S.U, S.M, S.e⟩)
  | .t n sh r, S =>
    let V := c.VV
    let D := F.D0 c
    let R := rnn c.w V V r S.U
    let nR := nv c.w V R
    let e := S.e + nv c.w V (S.U - 2 ^ r * R)
    let A := cE ^ n * 2 ^ (c.q - sh) / 2 ^ (150 * n)
    let Dr := D / 2 ^ r
    let R0 := A * (R + ((n + 1) * Dr : ℕ))
    let N := rnn c.w V c.V 170 (R0 * (2 ^ 170 / Dr : ℕ))
    let nN := nv c.w c.V N
    let r1 := nv c.w V (N * Dr - R0) * 2 ^ r
    let W := nv c.w V (R + (n * Dr : ℕ)) * 2 ^ r + e
    (nok c.w c.m V R && nok c.w c.m V (S.U - 2 ^ r * R) && decide (8 * (S.M + 2 ^ r * nR) ≤ 2 ^ c.w) &&
      decide (sh ≤ c.q) && decide ((cE + 1) ^ n * 2 ^ (c.q - sh) ≤ (A + 1) * 2 ^ (150 * n)) && decide (Dr * 2 ^ r = D) &&
      nok c.w c.m c.V N && nok c.w c.m V (N * Dr - R0) && nok c.w c.m V (R + (n * Dr : ℕ)) && nok c.w c.m c.V (2 ^ sh * N) &&
      decide (W ≤ D) && decide (8 * (nN * Dr + A * (nR + (n + 1) * Dr)) ≤ 2 ^ c.w) && decide (8 * (nR + n * Dr) ≤ 2 ^ c.w) &&
      decide (8 * (2 ^ sh * nN) ≤ 2 ^ c.w),
      ⟨⟨⟨2 ^ sh * N, S.s.s.y, S.s.s.z, ((r1 * D + A * e * D + (A + 1) * W ^ 2 + 2 * D ^ 2) / D ^ 2 + 1) * 2 ^ sh,
        S.s.out.e2, S.s.out.e3⟩, idF⟩, 2 ^ r * R, 2 ^ r * nR, e⟩)

/-- one step for the given coefficients -/
def stU (F : Fd) (c : Cfg) (S : SU) (d : SF6) (xs ys zs : List ℤ) : Bool × SU :=
  let L := lcu (c.N + 1)
  let r := stF6 F c S.s d xs ys zs
  let h := nv c.w c.VH d.H
  (r.1 && decide (ys.length ≤ c.N + 1), ⟨r.2.1, S.U + d.H * (F.f0.cx * (L * 2 ^ c.q) + F.f0.cxy * ig L 0 ys),
    S.M + h * (|F.f0.cx| * (L * 2 ^ c.q) + |F.f0.cxy| * (L * allNv c.w c.V ys)), S.e + h * (L * (F.f0.cxy.natAbs * r.2.2))⟩)

def stepU (F : Fd) (c : Cfg) (S : SU) (d : SF6) : Bool × SU :=
  let g := gen F c.w c.q c.h (ones c.w (c.a * c.b)) c.V d.H c.N 0 [S.s.s.x] [S.s.s.y] [S.s.s.z]
  stU F c S d (S.s.s.x :: g.1.reverse.tail) (S.s.s.y :: g.2.1.reverse.tail) (S.s.s.z :: g.2.2.reverse.tail)

def step6 (F : Fd) (c : Cfg) (s : Sf) (d : SF6) : Bool × Sf :=
  let g := gen F c.w c.q c.h (ones c.w (c.a * c.b)) c.V d.H c.N 0 [s.s.x] [s.s.y] [s.s.z]
  let r := stF6 F c s d (s.s.x :: g.1.reverse.tail) (s.s.y :: g.2.1.reverse.tail) (s.s.z :: g.2.2.reverse.tail)
  (r.1, r.2.1)

def SU.rnd (c : Cfg) (S S' : SU) : Bool :=
  let V := c.VV
  S.s.rnd c S'.s && nok c.w c.m V S'.U && nok c.w c.m V (S.U - S'.U) && decide (8 * (S.M + nv c.w V S'.U) ≤ 2 ^ c.w) &&
    decide (S.e + nv c.w V (S.U - S'.U) ≤ S'.e) && decide (nv c.w V S'.U ≤ S'.M)

/-- runs which follow the logarithm -/
def runU (F : Fd) (c : Cfg) : List (SF6 × Ev) → SU → SU → Bool
  | [], S, S' => S.rnd c S'
  | d :: l, S, S' =>
    let r := stepU F c S d.1
    let t := evU F c d.2 r.2
    r.1 && t.1 && runU F c l t.2 S'

/-- runs which don't -/
def run6 (F : Fd) (c : Cfg) : List SF6 → Sf → Sf → Bool
  | [], s, s' => s.rnd c s'
  | d :: l, s, s' =>
    let r := step6 F c s d
    r.1 && run6 F c l r.2 s'

/-- start on the section `x = 1` -/
def startOk (c : Cfg) (S : St) : Bool := S.x == 2 ^ c.q && S.e1 == 0 && nok c.w c.m c.V (2 ^ c.q) && decide (8 * 2 ^ c.q ≤ 2 ^ c.w)
end Chem

/-! soundness of the runs which follow the logarithm of the first component -/
namespace Chem
open Set
variable {c : Cfg} {s : ℝ × ℝ} {F : Fd}

lemma cE_spec : (cE : ℝ) ≤ 2 ^ 150 * Real.exp (-1) ∧ 2 ^ 150 * Real.exp (-1) ≤ cE + 1 := by
  have h := Real.exp_bound (x := -1) (by norm_num) (n := 42) (by norm_num)
  have h1 : ((cE : ℚ) + 1 / 4) / 2 ^ 150 ≤ ∑ m ∈ Finset.range 42, (-1 : ℚ) ^ m / m.factorial := by decide +kernel
  have h2 : ∑ m ∈ Finset.range 42, (-1 : ℚ) ^ m / m.factorial ≤ ((cE : ℚ) + 3 / 4) / 2 ^ 150 := by decide +kernel
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  have h3 : |(-1 : ℝ)| ^ 42 * ((Nat.succ 42 : ℕ) / ((Nat.factorial 42 : ℕ) * (42 : ℕ))) ≤ 1 / 4 / 2 ^ 150 := by
    norm_num [Nat.factorial]
  have h4 := abs_le.1 (h.trans h3)
  have p : (0 : ℝ) < 2 ^ 150 := by positivity
  rw [div_le_iff₀ p] at h1'
  rw [le_div_iff₀ p] at h2'
  have h5 : (1 : ℝ) / 4 / 2 ^ 150 * 2 ^ 150 = 1 / 4 := by field_simp
  constructor <;> nlinarith [h4.1, h4.2]

lemma expn_ub (n k : ℕ) : 2 ^ k * Real.exp (-n) ≤ ((cE + 1) ^ n * 2 ^ k / 2 ^ (150 * n) + 1 : ℕ) := by
  have h1 := pow_le_pow_left₀ (by positivity) cE_spec.2 n
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg_one, ← pow_mul] at h1
  have h2 := Nat.lt_div_mul_add (a := (cE + 1) ^ n * 2 ^ k) (b := 2 ^ (150 * n)) (by positivity)
  have h3 : ((cE : ℝ) + 1) ^ n * 2 ^ k ≤ ((((cE + 1) ^ n * 2 ^ k / 2 ^ (150 * n) : ℕ) : ℝ) + 1) * 2 ^ (150 * n) := by
    have : (((cE + 1) ^ n * 2 ^ k : ℕ) : ℝ) ≤ (((cE + 1) ^ n * 2 ^ k / 2 ^ (150 * n) * 2 ^ (150 * n) + 2 ^ (150 * n) : ℕ) : ℝ) := by
      exact_mod_cast h2.le
    push_cast at this ⊢; linarith
  have p : (0 : ℝ) < 2 ^ (150 * n) := by positivity
  push_cast at h3 ⊢
  refine le_of_mul_le_mul_right (le_trans ?_ h3) p
  have : (2 : ℝ) ^ k * (2 ^ (150 * n) * Real.exp (-n)) ≤ 2 ^ k * ((cE : ℝ) + 1) ^ n := by gcongr
  linarith

lemma expn_bd {n k A : ℕ} (hA : A = cE ^ n * 2 ^ k / 2 ^ (150 * n)) (h : (cE + 1) ^ n * 2 ^ k ≤ (A + 1) * 2 ^ (150 * n)) :
    (A : ℝ) ≤ 2 ^ k * Real.exp (-n) ∧ 2 ^ k * Real.exp (-n) ≤ A + 1 := by
  have p : (0 : ℝ) < 2 ^ (150 * n) := by positivity
  have h1 := pow_le_pow_left₀ (by positivity) cE_spec.2 n
  have h0 := pow_le_pow_left₀ (by positivity) cE_spec.1 n
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg_one, ← pow_mul] at h1 h0
  have h2 : (((cE + 1) ^ n * 2 ^ k : ℕ) : ℝ) ≤ (((A + 1) * 2 ^ (150 * n) : ℕ) : ℝ) := by exact_mod_cast h
  have h3 : ((A * 2 ^ (150 * n) : ℕ) : ℝ) ≤ ((cE ^ n * 2 ^ k : ℕ) : ℝ) := by
    rw [hA]; exact_mod_cast Nat.div_mul_le_self _ _
  push_cast at h2 h3
  constructor
  · refine le_of_mul_le_mul_right (h3.trans ?_) p
    have : (2 : ℝ) ^ k * (cE : ℝ) ^ n ≤ 2 ^ k * (2 ^ (150 * n) * Real.exp (-n)) := by gcongr
    linarith
  · refine le_of_mul_le_mul_right (le_trans ?_ h2) p
    have : (2 : ℝ) ^ k * (2 ^ (150 * n) * Real.exp (-n)) ≤ 2 ^ k * ((cE : ℝ) + 1) ^ n := by gcongr
    linarith

/-- the exponential near an integer point -/
lemma rest_real {E A D P u n e W r1 N : ℝ} (hA : 0 ≤ A) (h1 : A ≤ E) (h2 : E ≤ A + 1) (hD : 0 < D) (hP : |D * P - u| ≤ e)
    (hW : |u + n * D| + e ≤ W) (hWD : W ≤ D) (hN : |N * D - A * (u + (n + 1) * D)| ≤ r1) :
    |E * Real.exp (P + n) - N| * D ^ 2 ≤ r1 * D + A * e * D + (A + 1) * W ^ 2 + 2 * D ^ 2 := by
  have w1 : |D * (P + n)| ≤ W := by
    have : D * (P + n) = (D * P - u) + (u + n * D) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  have w2 : |P + n| * D ≤ W := by rwa [abs_mul, abs_of_pos hD, mul_comm] at w1
  have w3 : |P + n| ≤ 1 := by
    by_contra h; push Not at h; nlinarith
  have hθ := Real.abs_exp_sub_one_sub_id_le w3
  have hE : 0 ≤ E := hA.trans h1
  have hWn : 0 ≤ |P + n| * D := by positivity
  have t1 : |E * (Real.exp (P + n) - 1 - (P + n))| * D ^ 2 ≤ (A + 1) * W ^ 2 := by
    rw [abs_mul, abs_of_nonneg hE, mul_assoc]
    refine mul_le_mul h2 ?_ (by positivity) (by linarith)
    calc _ ≤ (P + n) ^ 2 * D ^ 2 := by gcongr
      _ = (|P + n| * D) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ _ := by gcongr
  have t2 : |(E - A) * (1 + (P + n))| ≤ 2 := by
    rw [abs_mul]
    have a1 : |E - A| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |1 + (P + n)| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    calc _ ≤ 1 * 2 := mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have t3 : |A * (D * P - u)| ≤ A * e := by rw [abs_mul, abs_of_nonneg hA]; gcongr
  have key : (E * Real.exp (P + n) - N) * D = E * (Real.exp (P + n) - 1 - (P + n)) * D + (E - A) * (1 + (P + n)) * D +
      A * (D * P - u) - (N * D - A * (u + (n + 1) * D)) := by ring
  have t4 : |E * Real.exp (P + n) - N| * D ≤ |E * (Real.exp (P + n) - 1 - (P + n))| * D + 2 * D + A * e + r1 := by
    calc _ = |(E * Real.exp (P + n) - N) * D| := by rw [abs_mul, abs_of_pos hD]
      _ ≤ |E * (Real.exp (P + n) - 1 - (P + n)) * D| + |(E - A) * (1 + (P + n)) * D| + |A * (D * P - u)| +
          |N * D - A * (u + (n + 1) * D)| := by
        rw [key]
        refine (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := by
        rw [abs_mul _ D, abs_mul _ D, abs_of_pos hD]
        have := mul_le_mul_of_nonneg_right t2 hD.le
        linarith
  have t5 := mul_le_mul_of_nonneg_right t4 hD.le
  nlinarith

lemma lcu_dvd : ∀ (n k : ℕ), k < n → (k + 1) ∣ lcu n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => by
    rw [lcu]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact (lcu_dvd n k h).trans (Nat.dvd_lcm_left _ _)
    · subst h; exact Nat.dvd_lcm_right _ _

lemma lcu_pos (n : ℕ) : 0 < lcu n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

lemma Rp.ig {P : Pt} {D J L : ℕ} : ∀ (l : List ℤ) (n : ℕ) {f : ℤ → ℝ} {m : ℤ → ℤ} (_ : ∀ x ∈ l, Rp P D J (m x) x (f x))
    (_ : ∀ k < l.length, (n + k + 1) ∣ L), Rp P D J (L * (l.map m).sum) (ig L n l) (L * ri 1 n (l.map f))
  | [], n, f, m, _, _ => by
    simpa [Chem.ig, ri] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | x :: l, n, f, m, h, hL => by
    have ih := Rp.ig l (n + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun k hk => by
      have := hL (k + 1) (by simpa using hk)
      rwa [show n + (k + 1) + 1 = n + 1 + k + 1 by ring] at this)
    have hx := h x List.mem_cons_self
    have h0 := hL 0 (by simp)
    rw [add_zero] at h0
    have h1 := (hx.smul ((L / (n + 1) : ℕ) : ℤ)).mono (D' := D) (J' := J) (M' := L * m x) le_rfl le_rfl (by
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ hx.nonneg
      exact_mod_cast Nat.div_le_self _ _)
    have h2 := h1.add ih
    have e : (((L / (n + 1) : ℕ) : ℤ) : ℝ) * f x + L * ri 1 (n + 1) (l.map f) = L * ri 1 n ((x :: l).map f) := by
      obtain ⟨k, rfl⟩ := h0
      rw [Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [List.map_cons, ri, one_pow]
      push_cast
      field_simp
    rw [e] at h2
    refine h2.mono le_rfl le_rfl (le_of_eq ?_)
    simp only [List.map_cons, List.sum_cons]; ring

lemma z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

section
variable (hc : CfgOk c) (hs : Sq s)
include hc

lemma Cfg.szVV : Sz (c.pt hc s hs 0 z01) c.m (c.a * (c.J + c.JH + 1)) (fun i => if i % c.a ≤ c.D + c.DH then 1 else 0) c.VV := by
  have := hc.D; have h2 := hc.J; have h3 := hc.w
  have h4 : 0 < c.w := by omega
  have h5 : c.D + c.DH < c.a := by omega
  refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
  have h6 : c.a * (c.J + c.JH + 1) ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
  have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma vv_rp {r : ℤ} (h : nok c.w c.m c.VV r = true) :
    ∃ x, Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) (nv c.w c.VV r) r x :=
  ⟨_, (Rp.of_nok' (J := c.J + c.JH) (Cfg.szVV hc hs) h le_rfl).mono le_rfl le_rfl (min_le_left _ _)⟩

lemma vv_abs {r M : ℤ} {D J : ℕ} {x : ℝ} (h : nok c.w c.m c.VV r = true) (hr : Rp (c.pt hc s hs 0 z01) D J M r x)
    (hM : 8 * M ≤ 2 ^ c.w) : |x| ≤ nv c.w c.VV r := by
  have h4 := hr.abs_le (Cfg.szVV hc hs) h hM
  exact h4

lemma v_eq {r M : ℤ} {D J : ℕ} {x : ℝ} (h : nok c.w c.m c.V r = true) (hr : Rp (c.pt hc s hs 0 z01) D J M r x)
    (hM : 8 * M ≤ 2 ^ c.w) : c.val s r = x := by
  have h1 : x = _ := vl_eq0 (Cfg.szV hc hs z01) h hr hM
  have h2 := vl_eq0 (Cfg.szV hc hs z01) h (Cfg.rpV hc hs z01 h).2.2 (Cfg.rpV hc hs z01 h).2.1
  rw [h1, h2]
end

/-- the state encloses the orbit and the logarithm of the first component at time `t0` -/
def EnU (F : Fd) (hc : CfgOk c) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (hs : Sq s) (S : SU) (t0 : ℝ) : Prop :=
  EnF c Φ v s S.s t0 ∧ ∃ P u : ℝ, Φ t0 v 0 = Real.exp P ∧ Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) S.M S.U u ∧
    |(F.D0 c : ℝ) * P - u| ≤ S.e

variable {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {t0 : ℝ}

lemma D0_pos (C : CF F Φ) (c : Cfg) : 0 < F.D0 c := by
  have h1 := lcu_pos (c.N + 1)
  have h2 : 0 < F.d := by exact_mod_cast C.o.d
  unfold Fd.D0; positivity

lemma EnU.round {hc : CfgOk c} {hs : Sq s} {S : SU} {U' : ℤ} (he : EnU F hc Φ v hs S t0) {M' : ℤ} (hM : (nv c.w c.VV U' : ℤ) ≤ M')
    (h1 : nok c.w c.m c.VV U' = true) (h2 : nok c.w c.m c.VV (S.U - U') = true)
    (h3 : 8 * (S.M + nv c.w c.VV U') ≤ 2 ^ c.w) : EnU F hc Φ v hs ⟨S.s, U', M', S.e + nv c.w c.VV (S.U - U')⟩ t0 := by
  obtain ⟨h0, P, u, a, b, d⟩ := he
  obtain ⟨u', b'⟩ := vv_rp hc hs h1
  have h4 := vv_abs hc hs h2 (b.sub b') h3
  refine ⟨h0, P, u', a, b'.mono le_rfl le_rfl hM, ?_⟩
  push_cast
  calc _ = |((F.D0 c : ℝ) * P - u) + (u - u')| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add d h4)

lemma EnU.round' {hc : CfgOk c} {hs : Sq s} {S : SU} {R : ℤ} {r : ℕ} (he : EnU F hc Φ v hs S t0)
    (h1 : nok c.w c.m c.VV R = true) (h2 : nok c.w c.m c.VV (S.U - 2 ^ r * R) = true)
    (h3 : 8 * (S.M + 2 ^ r * nv c.w c.VV R) ≤ 2 ^ c.w) :
    ∃ P x : ℝ, Φ t0 v 0 = Real.exp P ∧ Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) (nv c.w c.VV R) R x ∧
      |(F.D0 c : ℝ) * P - 2 ^ r * x| ≤ (S.e + nv c.w c.VV (S.U - 2 ^ r * R) : ℕ) := by
  obtain ⟨h0, P, u, a, b, d⟩ := he
  obtain ⟨x, b'⟩ := vv_rp hc hs h1
  have b2 := b'.smul (2 ^ r)
  rw [abs_of_nonneg (by positivity)] at b2
  have h4 := vv_abs hc hs h2 (b.sub b2) h3
  refine ⟨P, x, a, b', ?_⟩
  push_cast at h4 ⊢
  calc _ = |((F.D0 c : ℝ) * P - u) + (u - 2 ^ r * x)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add d h4)

set_option maxHeartbeats 1600000 in
lemma evU_sound {hc : CfgOk c} {hs : Sq s} (C : CF F Φ) {S : SU} {e : Ev} (h : (evU F c e S).1 = true)
    (he : EnU F hc Φ v hs S t0) : EnU F hc Φ v hs (evU F c e S).2 t0 := by
  have hD := D0_pos C c
  have hDr : (0 : ℝ) < F.D0 c := by exact_mod_cast hD
  have hq : (0 : ℝ) < 2 ^ c.q := by positivity
  have ho := he.1.out
  cases e with
  | no => exact he
  | u r =>
    simp only [evU, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨P, x, a, b, d⟩ := he.round' h1 h2 h3
    have b2 := b.smul (2 ^ r)
    rw [abs_of_nonneg (by positivity)] at b2
    refine ⟨he.1, P, 2 ^ r * x, a, by push_cast at b2; exact b2, d⟩
  | z n =>
    simp only [evU, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨-, P, u, a, b, d⟩ := he
    have v0 : c.val s 0 = 0 := v_eq hc hs h3 (by simpa using Rp.const (c.pt hc s hs 0 z01) 0) (by simp)
    have b1 := b.cen_le (Cfg.szVV hc hs) h1 h2
    have b2 : u - cen c.w S.U ≤ nv c.w c.VV (S.U - cen c.w S.U) := (abs_le.1 b1).2
    have h5 : (cen c.w S.U : ℝ) + nv c.w c.VV (S.U - cen c.w S.U) + S.e ≤ -(n * F.D0 c) := by exact_mod_cast h4
    have hP : P ≤ -n := by
      have := (abs_le.1 d).2
      have h6 : (F.D0 c : ℝ) * P ≤ F.D0 c * (-n) := by linarith
      exact le_of_mul_le_mul_left h6 hDr
    refine ⟨EnF.of_enc ⟨?_, ho.y, ho.z⟩, P, u, a, b, d⟩
    show |2 ^ c.q * Φ t0 v 0 - c.val s 0| ≤ _
    rw [v0, sub_zero, a, abs_of_pos (by positivity)]
    refine le_trans ?_ (expn_ub n c.q)
    gcongr
  | k n =>
    simp only [evU, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6, h7, h8⟩ := h
    obtain ⟨⟨ε, e1, e2, e3, f1, f2, f3⟩, P, u, a, b, d⟩ := he
    have v0 : c.val s 0 = 0 := v_eq hc hs h3 (by simpa using Rp.const (c.pt hc s hs 0 z01) 0) (by simp)
    have b1 := b.cen_le (Cfg.szVV hc hs) h1 h2
    have b2 : u - cen c.w S.U ≤ nv c.w c.VV (S.U - cen c.w S.U) := (abs_le.1 b1).2
    have h5' : (cen c.w S.U : ℝ) + nv c.w c.VV (S.U - cen c.w S.U) + S.e ≤ -(n * F.D0 c) := by exact_mod_cast h4
    have hP : P ≤ -n := by
      have := (abs_le.1 d).2
      have h6 : (F.D0 c : ℝ) * P ≤ F.D0 c * (-n) := by linarith
      exact le_of_mul_le_mul_left h6 hDr
    have f1' := f1
    rw [h5, v0, h6, h7, sub_zero, Int.cast_zero, zero_mul, zero_mul, add_zero, add_zero] at f1'
    refine ⟨⟨ε, ?_, e2, e3, by rw [← h5]; exact f1, f2, f3⟩, P, u, a, b, d⟩
    have hA : 0 < S.s.V.r0.a.natAbs := Int.natAbs_pos.2 h8
    have hAr : (0 : ℝ) < (S.s.V.r0.a.natAbs : ℕ) := by exact_mod_cast hA
    have k1 : ((S.s.V.r0.a.natAbs : ℕ) : ℝ) * |ε 0| = 2 ^ c.q * Φ t0 v 0 := by
      rw [natAbs_cast, ← abs_mul, ← f1', a, abs_of_pos (by positivity)]
    have k2 : (2 : ℝ) ^ c.q * Φ t0 v 0 ≤ ((cE + 1) ^ n * 2 ^ c.q / 2 ^ (150 * n) + 1 : ℕ) := by
      refine le_trans ?_ (expn_ub n c.q)
      rw [a]; gcongr
    generalize (cE + 1) ^ n * 2 ^ c.q / 2 ^ (150 * n) + 1 = X at *
    generalize S.s.V.r0.a.natAbs = A at *
    have k3 : (X : ℝ) ≤ ((X / A * A + A : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_div_mul_add hA).le
    refine le_of_mul_le_mul_left ?_ hAr
    push_cast at k3 ⊢
    linarith
  | t n sh r =>
    simp only [evU] at h ⊢
    generalize hR : rnn c.w c.VV c.VV r S.U = R at *
    generalize hA : cE ^ n * 2 ^ (c.q - sh) / 2 ^ (150 * n) = A at *
    generalize hDr' : F.D0 c / 2 ^ r = Dr at *
    generalize hN : rnn c.w c.VV c.V 170 (↑A * (R + ↑((n + 1) * Dr)) * ((2 ^ 170 / Dr : ℕ) : ℤ)) = N at *
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩ := h
    obtain ⟨P, x, a, b, d⟩ := he.round' a1 a2 a3
    generalize S.e + nv c.w c.VV (S.U - 2 ^ r * R) = e at *
    have b2 := b.smul (2 ^ r)
    rw [abs_of_nonneg (by positivity)] at b2
    have hD2 : (Dr : ℝ) * 2 ^ r = F.D0 c := by exact_mod_cast a6
    have rN := (Cfg.rpV hc hs z01 a7).1
    have k : ∀ m : ℕ, Rp (c.pt hc s hs 0 z01) (c.D + c.DH) (c.J + c.JH) (nv c.w c.VV R + m) (R + (m : ℤ)) (x + m) := fun m => by
      have := b.add ((Rp.const (c.pt hc s hs 0 z01) m).mono (Nat.zero_le (c.D + c.DH)) (Nat.zero_le (c.J + c.JH)) le_rfl)
      rw [Nat.abs_cast] at this; exact_mod_cast this
    have rR := vv_abs hc hs a8 (((rN.mono (Nat.le_add_right _ c.DH) (Nat.le_add_right _ c.JH) le_rfl).smul Dr).sub
      ((k ((n + 1) * Dr)).smul A) |> fun h => by rw [mul_comm N]; exact h) (by
        rw [Nat.abs_cast, Nat.abs_cast]; push_cast at a12 ⊢; linarith)
    have rW := vv_abs hc hs a9 (k (n * Dr)) (by push_cast at a13 ⊢; linarith)
    have vN : c.val s (2 ^ sh * N) = 2 ^ sh * c.val s N := by
      have := rN.smul (2 ^ sh)
      rw [abs_of_nonneg (by positivity)] at this
      have h := v_eq hc hs a10 this (by exact_mod_cast a14)
      push_cast at h; exact h
    obtain ⟨E1, E2⟩ := expn_bd (k := c.q - sh) hA.symm a5
    push_cast at rR rW
    have key := rest_real (E := 2 ^ (c.q - sh) * Real.exp (-n)) (A := A) (D := F.D0 c) (P := P) (u := 2 ^ r * x) (n := n) (e := e)
      (W := (nv c.w c.VV (R + (n * Dr : ℕ)) * 2 ^ r + e : ℕ)) (r1 := (nv c.w c.VV (N * Dr - A * (R + ((n + 1) * Dr : ℕ))) * 2 ^ r : ℕ)) (N := c.val s N)
      (by positivity) E1 E2 hDr d (by
        have : (2 : ℝ) ^ r * x + n * F.D0 c = (x + n * Dr) * 2 ^ r := by rw [← hD2]; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
        push_cast
        gcongr) (by exact_mod_cast a11) (by
        have : c.val s N * F.D0 c - A * (2 ^ r * x + (n + 1) * F.D0 c) = (Dr * c.val s N - A * (x + (n + 1) * Dr)) * 2 ^ r := by
          rw [← hD2]; ring
        rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
        push_cast
        gcongr)
    have e3 : (2 : ℝ) ^ c.q * Φ t0 v 0 = 2 ^ sh * (2 ^ (c.q - sh) * Real.exp (-n) * Real.exp (P + n)) := by
      rw [a, mul_assoc, ← Real.exp_add, show -(n : ℝ) + (P + n) = P by ring, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' a4]
    refine ⟨EnF.of_enc ⟨?_, ho.y, ho.z⟩, P, 2 ^ r * x, a, by push_cast at b2; exact b2, d⟩
    show |2 ^ c.q * Φ t0 v 0 - c.val s (2 ^ sh * N)| ≤ (((_ : ℕ) * 2 ^ sh : ℕ) : ℝ)
    rw [vN, e3, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ sh), mul_comm, Nat.cast_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_of_mul_le_mul_right (key.trans ?_) (by positivity : (0 : ℝ) < (F.D0 c : ℝ) ^ 2)
    have dv : ∀ a : ℕ, (a : ℝ) ≤ (((a / F.D0 c ^ 2 : ℕ) : ℝ) + 1) * (F.D0 c : ℝ) ^ 2 := fun a => by
      have := (Nat.lt_div_mul_add (a := a) (b := F.D0 c ^ 2) (by positivity)).le
      have h2 : (a : ℝ) ≤ ((a / F.D0 c ^ 2 * F.D0 c ^ 2 + F.D0 c ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2 ⊢; linarith
    refine le_trans (le_of_eq ?_) (dv _)
    push_cast; ring
end Chem

namespace Chem
open Set
variable {c : Cfg} {s : ℝ × ℝ} {F : Fd}
variable {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {t0 : ℝ}

lemma stU_sound {hc : CfgOk c} {hs : Sq s} (C : CF F Φ) (hF : F.pure = true) (hv : ∀ i, 0 ≤ v i) {S : SU} {d : SF6}
    {xs ys zs : List ℤ} (h : (stU F c S d (S.s.s.x :: xs) (S.s.s.y :: ys) (S.s.s.z :: zs)).1 = true) (ht0 : 0 ≤ t0)
    (he : EnU F hc Φ v hs S t0) :
    2 ^ 20 / 2 ^ c.h ≤ c.vH s d.H / 2 ^ c.h ∧
    (∀ σ ∈ Icc 0 (c.vH s d.H / 2 ^ c.h), Φ (t0 + σ) v ∈ Box) ∧
    EnU F hc Φ v hs (stU F c S d (S.s.s.x :: xs) (S.s.s.y :: ys) (S.s.s.z :: zs)).2 (t0 + c.vH s d.H / 2 ^ c.h) := by
  simp only [stU, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := stF6_sound hc hs C hv h1 ht0 he.1
  obtain ⟨-, P, u, a, b, e⟩ := he
  have hy : ∀ x ∈ S.s.s.y :: ys, nok c.w c.m c.V x = true := by
    simp only [stF6, Bool.and_eq_true, allOk, List.all_eq_true] at h1
    tauto
  have hH : nok c.w c.m c.VH d.H = true := by
    simp only [stF6, Bool.and_eq_true] at h1
    tauto
  generalize (stF6 F c S.s d (S.s.s.x :: xs) (S.s.s.y :: ys) (S.s.s.z :: zs)).2.2 = B at *
  generalize S.s.s.y :: ys = ly at *
  have p20 : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  have hHp : 0 < c.vH s d.H := by
    have := p20.trans_le g1
    exact (div_pos_iff_of_pos_right (by positivity)).1 this
  have rH := (Cfg.rpH hc hs z01 hH).1
  have hHa : c.vH s d.H ≤ nv c.w c.VH d.H := by
    obtain ⟨-, k1, k2⟩ := Cfg.rpH hc hs z01 hH
    have h3 := k2.abs_le (Cfg.szH hc hs z01) hH k1
    exact (le_abs_self _).trans h3
  have hd : 0 < F.d := by exact_mod_cast C.o.d
  obtain ⟨P', a', e'⟩ := step_log C hF hd hv ht0 (Q := 2 ^ c.q) (Qh := 2 ^ c.h) (H := c.vH s d.H) (hM := nv c.w c.VH d.H)
    (B := B) (Λ := lcu (c.N + 1)) (l := ly.map (c.val s)) (by positivity) (by positivity) hHp hHa (by positivity) (by positivity) g2 g4 a
  refine ⟨g1, g2, g3, P', u + c.vH s d.H * (F.f0.cx * (lcu (c.N + 1) * 2 ^ c.q) + F.f0.cxy * (lcu (c.N + 1) * ri 1 0 (ly.map (c.val s)))), a', ?_, ?_⟩
  · have r1 := Rp.ig (P := c.pt hc s hs 0 z01) (D := c.D) (J := c.J) (L := lcu (c.N + 1)) ly 0 (f := c.val s) (m := fun x => (nv c.w c.V x : ℤ))
      (fun x hx => (Cfg.rpV hc hs z01 (hy x hx)).1) (fun k hk => by
        rw [zero_add]; exact lcu_dvd _ _ (hk.trans_le h2))
    have r2 := ((Rp.const (c.pt hc s hs 0 z01) (F.f0.cx * (lcu (c.N + 1) * 2 ^ c.q))).mono (Nat.zero_le c.D) (Nat.zero_le c.J)
      (M' := |F.f0.cx| * (lcu (c.N + 1) * 2 ^ c.q)) (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ lcu (c.N + 1) * 2 ^ c.q)])).add (r1.smul F.f0.cxy)
    have hDa := hc.D; have hJb := hc.J
    have r3 := rH.mul r2 (by show c.DH + c.D < c.a; omega) (by show c.JH + c.J < c.b; omega)
    rw [add_comm c.DH, add_comm c.JH] at r3
    have r4 := b.add r3
    push_cast at r4
    exact r4
  · have eD : (F.D0 c : ℝ) = F.d * (2 ^ c.q * 2 ^ c.h) * lcu (c.N + 1) := by unfold Fd.D0; push_cast; ring
    rw [eD] at e ⊢
    push_cast [natAbs_cast]
    calc _ = |(F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * lcu (c.N + 1) * P - u) + (F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * lcu (c.N + 1) * P' -
        (F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * lcu (c.N + 1) * P + c.vH s d.H * (F.f0.cx * (lcu (c.N + 1) * 2 ^ c.q) + F.f0.cxy * (lcu (c.N + 1) * ri 1 0 (ly.map (c.val s))))))| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add e e')

lemma SU.rnd_sound {hc : CfgOk c} {hs : Sq s} {S S' : SU} (he : EnU F hc Φ v hs S t0) (h : S.rnd c S' = true) : EnU F hc Φ v hs S' t0 := by
  simp only [SU.rnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h7 : ((S.e + nv c.w c.VV (S.U - S'.U) : ℕ) : ℝ) ≤ S'.e := by exact_mod_cast h5
  obtain ⟨-, P, u, a, b, e⟩ := he.round h6 h2 h3 h4
  exact ⟨he.1.rnd hc hs h1, P, u, a, b, e.trans h7⟩

/-- as `GoodF`, for states with the logarithm -/
def GoodU (F : Fd) (c : Cfg) (hc : CfgOk c) (S S' : SU) (T : ℝ × ℝ → ℝ) : Prop :=
  Continuous T ∧ ∀ Φ, CF F Φ → ∀ s, ∀ hs : Sq s, ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ t0, 0 ≤ t0 →
    EnU F hc Φ v hs S t0 → 2 ^ 20 / 2 ^ c.h ≤ T s ∧ (∀ σ ∈ Icc 0 (T s), Φ (t0 + σ) v ∈ Box) ∧
      EnU F hc Φ v hs S' (t0 + T s)

lemma GoodU.comp {hc : CfgOk c} {S S' S'' : SU} {T T' : ℝ × ℝ → ℝ} (h : GoodU F c hc S S' T) (h' : GoodU F c hc S' S'' T') :
    GoodU F c hc S S'' (fun s => T s + T' s) := by
  refine ⟨h.1.add h'.1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
  have hp : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  obtain ⟨b1, b2, b3⟩ := h'.2 Φ C s hs v hv (t0 + T s) (by linarith) a3
  refine ⟨by linarith, fun σ hσ => ?_, by rw [← add_assoc]; exact b3⟩
  by_cases h1 : σ ≤ T s
  · exact a2 σ ⟨hσ.1, h1⟩
  · have := b2 (σ - T s) ⟨by linarith, by linarith [hσ.2]⟩
    rwa [show t0 + T s + (σ - T s) = t0 + σ by ring] at this

lemma GoodU.post {hc : CfgOk c} {S S' S'' : SU} {T : ℝ × ℝ → ℝ} (h : GoodU F c hc S S' T)
    (h' : ∀ Φ, CF F Φ → ∀ s, ∀ hs : Sq s, ∀ v t0, EnU F hc Φ v hs S' t0 → EnU F hc Φ v hs S'' t0) : GoodU F c hc S S'' T :=
  ⟨h.1, fun Φ C s hs v hv t0 ht0 he => by
    obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
    exact ⟨a1, a2, h' Φ C s hs v _ a3⟩⟩

lemma stepU_good {hc : CfgOk c} (hF : F.pure = true) {S : SU} {d : SF6 × Ev} (h : (stepU F c S d.1).1 = true)
    (h' : (evU F c d.2 (stepU F c S d.1).2).1 = true) :
    GoodU F c hc S (evU F c d.2 (stepU F c S d.1).2).2 (fun s => c.vH s d.1.H / 2 ^ c.h) :=
  GoodU.post (S' := (stepU F c S d.1).2)
    ⟨(c.vH_cont d.1.H).div_const _, fun _ C _ _ _ hv _ ht0 he => stU_sound C hF hv h ht0 he⟩
    (fun _ C _ _ _ _ he => evU_sound C h' he)

lemma runU_good (hc : CfgOk c) (hF : F.pure = true) : ∀ (l : List (SF6 × Ev)) (d : SF6 × Ev) (S S' : SU),
    runU F c (d :: l) S S' = true → ∃ T, GoodU F c hc S S' T
  | [], d, S, S', h => by
    simp only [runU, Bool.and_eq_true] at h
    exact ⟨_, (stepU_good hF h.1.1 h.1.2).post fun _ _ _ _ _ _ he => SU.rnd_sound he h.2⟩
  | e :: l, d, S, S', h => by
    rw [runU] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨T, hT⟩ := runU_good hc hF l e _ S' h.2
    exact ⟨_, (stepU_good hF h.1.1 h.1.2).comp hT⟩

def GoesU (F : Fd) (c : Cfg) (S S' : SU) : Prop := ∃ hc : CfgOk c, ∃ T, GoodU F c hc S S' T

lemma goesU_of (hc : cfgOk c = true) (hF : F.pure = true) {l : List (SF6 × Ev)} {S S' : SU} (hl : l ≠ [])
    (h : runU F c l S S' = true) : GoesU F c S S' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => exact ⟨cfgOk_spec hc, runU_good (cfgOk_spec hc) hF l d S S' h⟩

lemma GoesU.trans {S S' S'' : SU} (h : GoesU F c S S') (h' : GoesU F c S' S'') : GoesU F c S S'' := by
  obtain ⟨hc, T, h⟩ := h
  obtain ⟨_, T', h'⟩ := h'
  exact ⟨hc, _, h.comp h'⟩

lemma step6_good (hc : CfgOk c) {S : Sf} {d : SF6} (h : (step6 F c S d).1 = true) :
    GoodF F c S (step6 F c S d).2 (fun s => c.vH s d.H / 2 ^ c.h) :=
  ⟨(c.vH_cont d.H).div_const _, fun _ C _ hs _ hv _ ht0 he => by
    obtain ⟨a, b, e, -⟩ := stF6_sound hc hs C hv h ht0 he
    exact ⟨a, b, e⟩⟩

lemma run6_good (hc : CfgOk c) : ∀ (l : List SF6) (d : SF6) (S S' : Sf),
    run6 F c (d :: l) S S' = true → ∃ T, GoodF F c S S' T
  | [], d, S, S', h => by
    simp only [run6, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := step6_good hc h.1
    refine ⟨_, h1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h2 Φ C s hs v hv t0 ht0 he
    exact ⟨a1, a2, a3.rnd hc hs h.2⟩
  | e :: l, d, S, S', h => by
    rw [run6] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨T, hT⟩ := run6_good hc l e _ S' h.2
    exact ⟨_, (step6_good hc h.1).comp hT⟩

lemma goes6_of (hc : cfgOk c = true) {l : List SF6} {S S' : Sf} (hl : l ≠ []) (h : run6 F c l S S' = true) : GoesF F c S S' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => exact run6_good (cfgOk_spec hc) l d S S' h

lemma EnU.start (hc : CfgOk c) (hs : Sq s) {S : St} (h : startOk c S = true) (he : Enc c Φ v s S t0) :
    EnU F hc Φ v hs ⟨⟨S, idF⟩, 0, 0, 0⟩ t0 := by
  simp only [startOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨EnF.of_enc he, 0, 0, ?_, ?_, by simp⟩
  · have h5 := v_eq hc hs h3 (Rp.const (c.pt hc s hs 0 z01) (2 ^ c.q)) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h4)
    have h6 := he.x
    rw [h1, h2, h5] at h6
    push_cast at h6
    have h7 := abs_eq_zero.1 (le_antisymm h6 (abs_nonneg _))
    have p : (0 : ℝ) < 2 ^ c.q := by positivity
    rw [Real.exp_zero]
    nlinarith [mul_left_cancel₀ p.ne' (show (2 : ℝ) ^ c.q * Φ t0 v 0 = 2 ^ c.q * 1 by linarith)]
  · simpa using (Rp.const (c.pt hc s hs 0 z01) 0).mono (Nat.zero_le (c.D + c.DH)) (Nat.zero_le (c.J + c.JH)) (M' := 0) (by simp)

/-- from the section through the runs with and without the logarithm -/
lemma GoesU.goes {S : St} {S1 : SU} {S' : Sf} (h0 : startOk c S = true) (h : GoesU F c ⟨⟨S, idF⟩, 0, 0, 0⟩ S1)
    (h' : GoesF F c S1.s S') : Goes F c S S'.out := by
  obtain ⟨hc, T, h1, h2⟩ := h
  have g : GoodF F c ⟨S, idF⟩ S1.s T := ⟨h1, fun Φ C s hs v hv t0 ht0 he => by
    obtain ⟨a1, a2, a3⟩ := h2 Φ C s hs v hv t0 ht0 (EnU.start hc hs h0 (by simpa [Sf.out, idF, Tr.adot] using he.out))
    exact ⟨a1, a2, a3.1⟩⟩
  exact GoesF.goes (GoesF.trans ⟨T, g⟩ h')
set_option maxRecDepth 100000 in
def fd : Fd := ⟨400,⟨0,-400,0,0,0,400,0,0,0,0⟩,⟨0,0,0,20,0,-160,0,-1,0,0⟩,⟨0,0,0,-100,0,0,0,10,0,0⟩⟩
set_option maxRecDepth 100000 in
def cfgA : Cfg := ⟨290,67,7,266,112,34,34,24,2,18,2⟩
set_option maxRecDepth 100000 in
def bxA : Bx := ⟨26221099135601823997375580391604224,2222303055452301762101245114318848,31153781151208966560438812672⟩
set_option maxRecDepth 100000 in
def ggA : Crv := ⟨30894166308282224389756453158859571,1,[0x3b8b9df0e8ecb2000000000000000,0x11bce0235d2c93000000000000000,0x145845e5a4d2ee00000000000000,-0x2d762e3bcf8266000000000000,0x21652ae5f6d88600000000000,-0x31938b343cb4880000000000,0x715681a3033030000000000,-0x12fc9d6c62dc83000000000,0x35fafa165b907800000000,-0x9c01ab1a29cf780000000,0x1615bb7e3d63250000000]⟩
set_option maxRecDepth 100000 in
def stA_0 : St := ⟨2^112*pk2 290 67 [[1]],2^72*pk2 290 67 [[0x50ccccccccd,470590976688]],pk2 290 67 [[0x2c9ea9b7b26db979cb0cd7338fc46,0x6999409eb0978d20616824a0764b,0x3d2bcca9438ea9f6827d49e91ef,-0x451b33e08bd96d58e5d7a8738,0x1dc2af4718cc9fc6b008940b,-0x1bb4f1ad91ae67d5035ba13,0x2346c10e91e349ccd37f07,-0x2e33181d0045fd4202d8c,0x34d4917dc7f6fc3e580a,-0x2bc53f1066a19a8ffeb,0x12a8c10dc2dc12b91b],[0x64a9cdc44391500000000000]],0,0,16777216⟩
set_option maxRecDepth 100000 in
def sA_0 : SU := ⟨⟨stA_0,idF⟩,0,0,0⟩
set_option maxRecDepth 100000 in
def sA_1 : SU := ⟨⟨⟨2^32*pk2 290 67 [[0x6532d444860c6a280dd76,0x9c594f1ee5307d65595d,0xf50a51ba57abb96b70,0x4a99a00605b48ea913,-0x3c575d6da6afb5e5b,0x3ed882752bb09515,-0x73d6e7adb707d38,0xff67370345c01c,-0x7dfe71da31cf3d,0xf46efcdcabef6,0x46f96b9911467,-0x1f34dfc288e4,0x1406b9a254c,-142681408176,10601351594,-1254811868,-38164734,82633935,-13429326,331413,-24879,-4344,414,-47,8],[0x428d6a8efe9b82d,-0x3160e66413f5ad,0x5d220a5d2ac31,-0x6c26f2e598e1,0x780a9eca697,-616391294025,45363527389,-2351211806,-2687612300,940264233,-58714084,3471868,-149442,-9253,3261,-595,88,-10,1],[3976727485,-753524415,116286137,-15821371,1977872,-237335,27846,-3217,330,-22,1]],2^31*pk2 290 67 [[0x427f487390ee51e0bd65b,0x664bada7d14eacd19755,-0x2772cdc6b27f9a69fc0,-0x20f1ef9528141ba9ae,0x56351ecb8a069b5b,0x1a9ca00f255dae9b,-0x368bc6b1c3be33d,0x42de1f5300055f,0x88ea7421e66a6c,-0x1d9104fa7112e3,-0x3311491a6476f,0xe3e59902230,-700434439821,109511424393,-10320001127,1525066945,-110589236,-29670904,6247759,-206150,25726,2248,-135,10,-3],[0x220bbe511f5e188,-0x2ceae7cdf9e740,0x2aec60b4483af,-0x3f73e6f0fb8d,0x5e0d1bb476e,-575797042698,53565087262,-5369505322,1459690360,-350022948,18778147,-1437436,116963,-4953,12,53,-13,2],[-3721033588,751552013,-123772151,18030553,-2432665,316397,-40365,5089,-597,58,-5]],2^29*pk2 290 67 [[0x14b68f47e3aaec4e5a9d2a,0x33f1fe82f6577f8eb7ff9,0x1d9706b7e59fcceff1f7,-0x1bdcd7dc35b53ca54a,-0xd5578afdae05f299,0x2dc5578cf040e149,-0x65cf9ac02afbbb0,0xc592a0fc7964b9,0x23cb5b08580d83,-0xc58f617f7d4be,-0xb6bb3570ad1b,-0x1e6be949797,-203938328778,5173965919,425249568,24302048,-37120503,12962978,-938575,-166421,6456,-50,30,-5,1],[0x2ab3820ece4ce0c32,0x8793c4889fb7531,-0xdd5b9041e292dc,0x1585ec6a9eb5b4,-0x22b538acee4f8,0x3b189c3edd53,-0x6939b6baf05,821347194906,-54826136525,-4583051351,405119812,-34994905,2943528,-234294,16075,-629,-55,13,-1],[289793338,-65542869,9425592,-1208364,142765,-15829,1670,-168,18,-2]],67724454969,23955841656,2296433679⟩,⟨⟨-1024,-1024,-355⟩,⟨631,-572,-329⟩,⟨52,-216,1024⟩⟩⟩,2^125*pk2 290 67 [[0x2f50464c9ce34c8408a7,0x27a1624d3acbb8d6be6,-0x1abb61a4ffcdec708a,0x2c7184f4d515dcd16,-0x4812d890a58623df,0x71957f7f6726e2c,-0xc21f9acd04f5f9,0x16a789c4150fb4,-0x43b460a9f31c6,0xa94e91ffc2b0,0x15fe4a30c38,-580597361947,36587143504,-3984344013,559782267,-76549545,6534782,783676,-214751,4209,-148,1,2,-1],[0x10de8bb8fc41f0,-0x26942bfc293d3,0x50a831372618,-0x9e9fa73e9b2,0x12dc9a2fe36,-153427486951,18262056332,-2185866104,238011257,-19640394,1684599,-160546,15583,-1552,160,-17,2],[-30063107,8582706,-1832429,330510,-53966,8281,-1220,175,-24,3]],10024675632567274815570689917013251106339812807494807901437952,0x372f49255e1e76d9ce170f706bb8ddfdb0⟩
set_option maxRecDepth 100000 in
def dtA_0 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[2782624366,-103801787,11177927,-876004,70802,-6611,561,-74,38]],⟨⟨-1024,-1024,-235⟩,⟨510,-729,-239⟩,⟨24,-177,1024⟩⟩,1344362496,1041052672,184995840,116,27,39⟩,.no),
(⟨pk2 290 67 [[2327093409,-141152863,12232694,-1122341,100237,-9603,1062,-90,-25]],⟨⟨-1024,-1024,-279⟩,⟨532,-693,-278⟩,⟨31,-200,1024⟩⟩,127469*2^16,1883500544,421238784,52,20,19⟩,.no),
(⟨pk2 290 67 [[2117151545,-173307913,16362915,-1575342,155149,-15798,1667,-190,26]],⟨⟨-1024,-1024,-309⟩,⟨556,-659,-301⟩,⟨36,-212,1024⟩⟩,286815*2^16,3159085056,640733184,36,27,19⟩,.no),
(⟨pk2 290 67 [[2060358021,-201808193,22261142,-2363846,255998,-28386,3215,-363,38]],⟨⟨-1024,-1024,-346⟩,⟨611,-593,-324⟩,⟨48,-217,1024⟩⟩,491137*2^16,6894698496,1014980608,26,32,20⟩,.no),
(⟨pk2 290 67 [[2097212197,-236813420,30692486,-3691028,449135,-55018,6871,-859,55]],⟨⟨-1024,-1024,-355⟩,⟨631,-572,-329⟩,⟨52,-216,1024⟩⟩,741763*2^16,13135724544,1611427840,21,38,22⟩,.no)]
set_option maxRecDepth 100000 in
def sA_2 : SU := ⟨⟨⟨2^51*pk2 290 67 [[0xc2394de9e2d003c3,0x23bc318b44f49357,-0x656295441acf65,-0x3638f54402bccb,0xd20444a877af7,-0x6282a32988d4,-0x7670f2588573,0x126aa3967e27,0x2e06cb626b9,-650813217300,-11493092168,21293494502,-1239409638,-531402166,81434448,11566628,-3285781,-250767,98378,2693,-2861,73,84,-6,-2],[992554403289,-17585110166,-4373646655,1106595763,-55226138,-21428764,4197185,308470,-192872,5049,3002,-171,-47,2,1],[8504,-2127,397,-65,7]],2^49*pk2 290 67 [[0x2b9936591552d228,0x597c8fc06797e19,0x18d1f90d19432f,-0x2e6557a4deaaff,0x8cda671cc6a6,0x1072adf6383d6,-0x2240bd9d7586,-0x80dce4e8fa8,0x270cee2fd54,621228641639,-56233675994,-16828800061,1941464292,379381280,-87531069,-9566506,3627298,309033,-108729,-5063,3347,-24,-105,6,3],[436512279191,-67538876250,9698336766,-786476521,-20058218,15005357,494106,-693870,46576,1181,-430,-286,28,14,-2],[-25856,7725,-1664,287,-36,2]],2^44*pk2 290 67 [[0x230844a6772586e786,0x66faad532b8118c9b,0x36b005ec835cbb55,-0x3568f1ac21566fa,0x7bb17c2867a748,0xd1524425daf8,-0x50f1031b95237,0x8646459ba479,0x26b17e3017cb,60333557136,-198604799953,24457822895,635260504,-660646706,29023759,12609775,-663313,-196118,21227,4921,-654,-140,24,4,-1],[0x47ab8db09d9be,0x2de5a656eab1,-0x553af96880d,151516890763,75587719761,-11237331169,-1538543372,564993585,9545527,-3941789,136415,41914,-5320,-547,148,-1,-1],[-2151,-164,158,-47,7]],0x35d528b6066171,0xb206a18f40553,0x60b53d8bcb70⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^125*pk2 290 67 [[0x2e4197c0e38bf22f0599,0x4b834a9fb9133273be8,-0x7c89db2ccd554217d8,0x8ef94933d170e544f,0xb3f1cecb0f08b0c1,-0x42ef8b5aeedc0fe9,-0xaeea46ac34fd42,0x2a2f2f1524f3fa7,-0x3d090243d78f54,-0x3f69af01da5ab,0x15596595c9231,0x1108e49d9fc6,-0x8ea17392e39,-155037392673,330439908682,-5005537399,-11926745126,153782202,331217576,-12619764,-8840059,730599,242674,-30917,-6412,2435,18,-51,8],[0x1e8565fbe4b95d,-0x6280342aa11d7,0x10f78e95b6312,-0x23ee04d56c23,0x2f2b967dd55,-12978748027,-10025660751,-7791943644,1911275705,-314609236,28154124,268584,-310500,-13056,8794,-159,-87,-19,8],[-231031472,90941465,-24097698,4784454,-716697,77450,-6290,738,-151,38,-7,1]],10344861234076386595030116111796421132998510704644090293649408,0x210982b0dea06cafb323fad919140875e48b50⟩
set_option maxRecDepth 100000 in
def dtA_1 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[2224993766,-291708435,44906343,-6204258,855368,-115203,15264,-1921,142]],⟨⟨-423,-1024,1024⟩,⟨-339,-891,-428⟩,⟨1024,-311,7⟩⟩,32503*2^17,238503*2^17,337321*2^18,25,12,30⟩,.no),
(⟨pk2 290 67 [[2275934904,-352082547,64013675,-9924040,1454234,-186638,18112,99,-516]],⟨⟨-75,-1024,-453⟩,⟨1024,6,-314⟩,⟨210,-112,1024⟩⟩,508569*2^18,280813*2^20,885867*2^15,30,60,29⟩,.no),
(⟨pk2 290 67 [[2300165573,-411366146,81757461,-11897574,1120646,89372,-80042,26763,-5501]],⟨⟨-75,-1024,-453⟩,⟨1024,6,-314⟩,⟨210,-112,1024⟩⟩,235917*2^26,698433*2^26,238543*2^25,29,56,25⟩,.no),
(⟨pk2 290 67 [[2451216847,-451107851,75212892,-1927621,-2888060,1062909,-186177,-8302,12296]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,762877*2^31,504431*2^30,295247*2^27,50,20,12⟩,.no),
(⟨pk2 290 67 [[2816787597,-395585007,16616945,16968485,-4055159,-91495,264052,-44046,-5684]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,483943*2^34,556747*2^32,577251*2^27,38,17,20⟩,.no)]
set_option maxRecDepth 100000 in
def sA_3 : SU := ⟨⟨⟨2^54*pk2 290 67 [[0x5288e6ca5002acc,0xf01a070e67d5c6,0x908059fd5ed44,-0x125c5d3cb2a76,-0x1c3f26752e58,0x1635ab9a76b,304970641461,-7208003222,-2833895805,30775254,23386654,755893,-140210,-10221,849,84,-4,-1],[87119564005,4711377194,-248908347,-16576888,2346206,26219,-11380,-1026,159,8,-2],[4591,-488,26,1]],2^51*pk2 290 67 [[0x380bd293ade78dd,-0x255f6e3f320ba1,0x9d4c7677deafa,-0xed9cba52f2fe,0x1a131adfcdb4,-0x19a0ab0fcc4,13008928590,5021773651,-337816025,33760923,-6322801,858858,-107014,7775,-396,47,-5],[312151075902,-23997925692,1249576552,46679428,-7223656,-449673,124333,-9899,810,-137,19,-2],[-32555,4994,-552,43,-5,1]],2^46*pk2 290 67 [[0x590dd8f2dd353bb04,0x105f8fe9f3d6a6f57,0xc2d3afdb9b4df14,-0x5195bb795efdd1,-0x86ea03bdf2162,0x3c6f5d62882e,0xfd3cbf76064,-571629644370,-134768441277,5222297696,921461215,13267805,-2659881,-108461,12500,886,-94,-2],[0xb623dd2bba74,0x752c53345d2,-445606082621,-15534464387,-159675190,224884994,1775150,-2460633,86733,9711,-55,-15,-2],[19728,-3264,295,5,-5,1]],0x17a0dc63470f657,0x13483387eb5a2,0x30834989215e0e⟩,⟨⟨1024,0,0⟩,⟨0,-5,1024⟩,⟨0,-1024,-3⟩⟩⟩,2^125*pk2 290 67 [[0x68627cf18cb860f8fa8,0x4a9f35044419e689568,-0x3fa194d1ce580428cf,-0xb720c9a7ab330e56,0x69d5a82ebe44887,0x6232f90f6e96bae,-0x52bf8318581401,-0x83de4fb345688,0x7ef129ac2343,0x15164ac3953c,-0x263f2182804,270741496029,-24206452376,1695446392,-100839639,5822314,-315805,7335,3766,-3345,3046,-3109,1776,2223,-1665,1394,-63,-23,9,-1],[0x64ddd2f4ed6c86,-0xce27519ec7428,0x15d596007bad2,-0x176f2dcf0dcf,0x1dbb24cabf7,-272525453808,33169662144,-2929771835,228239613,-22560036,2535108,-256613,17442,1499,3329,1972,-1418,192,21,-9,1],[-1830975435,418960186,-67780945,8257093,-969927,118657,-14630,1425,-11,-33,8,-1]],2297815819906071597383643121273695000158178854505682730745856,0x35d61cc58afccff7e375d0ae2ec80df6d75ad00⟩
set_option maxRecDepth 100000 in
def dtA_2 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[3764558064,-231507202,-34537608,12819036,939610,-588765,-5997,27410,-1662]],⟨⟨1024,0,0⟩,⟨0,-1024,-10⟩,⟨0,7,-1024⟩⟩,934405*2^34,402919*2^33,1008577*2^27,27,21,11⟩,.no),
(⟨pk2 290 67 [[4893935177,-64640830,-32321134,4043112,760562,-74945,-21932,1117,576]],⟨⟨1024,0,0⟩,⟨0,-1024,-9⟩,⟨0,6,-1024⟩⟩,714961*2^35,280577*2^34,617405*2^28,28,20,10⟩,.no),
(⟨pk2 290 67 [[5996140128,12929634,-30046753,2053546,363026,-38210,-5127,538,77]],⟨⟨1024,0,0⟩,⟨0,-1024,-9⟩,⟨0,6,-1024⟩⟩,277807*2^37,768957*2^33,722747*2^28,25,16,8⟩,.no),
(⟨pk2 290 67 [[7425190187,81384891,-33190998,1167468,363805,-22578,-4136,368,47]],⟨⟨1024,0,0⟩,⟨0,-1024,-9⟩,⟨0,6,-1024⟩⟩,411859*2^37,30919*2^38,819841*2^28,22,15,10⟩,.no),
(⟨pk2 290 67 [[9113075959,185480632,-35189181,51967,376296,-4967,-4062,84,43]],⟨⟨1024,0,0⟩,⟨0,-5,1024⟩,⟨0,-1024,-3⟩⟩,145601*2^39,538605*2^29,626613*2^34,18,10,15⟩,.no)]
set_option maxRecDepth 100000 in
def sA_4 : SU := ⟨⟨⟨2^30*pk2 290 67 [[0x12c155b82245ad876822,744168411163,621942859387,56113434270,668837260698,-964555140536,0x125dbffba37,614599686675,0x16f2951732d,0x11b6e71cce7,0x155adc96963,217287637839,-38712633087,2944882253,-209421326,13159811,-684981,19430,5466,-2136,2239,-2272,1299,1625,-1217],[0xf646775bd1,-594375165915,0x1483eada880,0x19111de4f2e,0xfcd08068a1,-369117082260,51993818884,-4464900043,371303227,-31209992,1561753,-321586,7213,2373,2416,1438,-1038,141,15,-7,1],[51632508083,2028016398,103389282,5326782,-518758,212926,-11746,-352,53,-26,7,-1]],2^54*pk2 290 67 [[0xecc687da932c83,0x16f9baf79ceeaa,0x2415f7c3bde30,-0x2a6d289dfcca,0x2f96ee77c7a,-171689176251,4365268543,173524439,-50187357,6507717,-876496,45613,-7278,855,-67,6],[118440269508,441082162,-156284404,7799381,-542216,-31257,7618,-1359,153,-17,2],[-1929,-836,-120,2,-1]],2^51*pk2 290 67 [[0xc68614aaf5ecd99,0x1672b38cf7529fa,-0x82dda9182a561,-0x15ca141b76e53,0x52b88e6c330,-472338234338,13497381742,-22582471,66904879,852716,5451364,1411388,-10966,-5612,27,2,-1],[0x12d2538be96,-119858979546,-8317966733,414373415,-16937877,-260882,96999,-5933,1306,-141,21,-1],[-756507,18472,1602,211,-5]],0x957618ab80000000,0x889a99aed62e25fa7,0x115bc37fd55dd775e⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 67 [[-0x19a6b69bb998bc51bb7e09fd,0x3b3e38ce21a46d,0x318340f2e490bb,0x47798d7e4bcaa,0x353ef74b7dcdd5,-0x4cc9b95cf3370a,0x647a0cd65912ae,0x30ed996279663d,0x7d8a4facecb553,0x60e945d714898f,0x74d3c6ff5137f9,0x114c57a7c35840,-0x314f793029400,0x3c04588aa572,-0x4449d5dfb04,294887026805,-15349147835,435382991,122472762,-47864646,50161487,-50914561,29097612,36421400,-27279330,22839300,-1032192,-376832,147456,-16384],[0x5434eceb8fb2fe,-0x2f516be9883a66,0x703bdf866de01c,0x8922602bea1450,0x5671504eb221cc,-0x1d62a404b0994a,0x423a38ec0d498,-0x5afebd9fac07,0x79133a948a7,-699358185785,34995991277,-7206144907,161624383,53175179,54139070,32231750,-23254234,3150782,344019,-147460,16382],[0x41c467d463511,0x2954c72b1898,0x21b69ceab31,119363325099,-11624409258,4771277481,-263204221,-7891886,1191878,-575033,166229,-22897,470,19,1,-1],[-112830747,-8013149,-1780339,16957,-21033,1683,-197,6,1]],20609963769446578706208779117567993025906017979688231934885888,0x6635387fe4bd6022eb837b6f98ed7b211eba0ea0⟩
set_option maxRecDepth 100000 in
def dtA_3 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[11820083125,364981453,-34887948,-1444050,339660,13193,-2977,-144,20]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,96795*2^40,795237*2^34,88319*2^32,18,26,13⟩,.no),
(⟨pk2 290 67 [[14291210586,597312997,-23196964,-2697044,188714,21452,-788,-182,-19]],⟨⟨-504,-346,-1024⟩,⟨-1024,-609,-86⟩,⟨-84,1024,1⟩⟩,472277*2^36,94273*2^35,143811*2^40,24,39,21⟩,.no),
(⟨pk2 290 67 [[17796039228,925200234,1247993,-2836701,21046,14777,410,-82,-33]],⟨⟨-504,-346,-1024⟩,⟨-1024,-609,-86⟩,⟨-84,1024,1⟩⟩,86153*2^39,696947*2^33,800741*2^38,18,18,13⟩,.no),
(⟨pk2 290 67 [[21111874942,1289496126,37479493,-863549,-23126,4985,2799,-183,-1309]],⟨⟨-193,-72,-1024⟩,⟨-1024,-289,-94⟩,⟨-49,1024,1⟩⟩,481259*2^37,37773*2^38,530567*2^39,18,7,7⟩,.no),
(⟨pk2 290 67 [[23246485208,1721899418,73724064,2533933,128310,10402,-2373,292,1352,5,-1],[35666,1290,175,-3,1]],⟨⟨-70,-22,-1024⟩,⟨-1024,-230,-109⟩,⟨-47,1024,2⟩⟩,327*2^48,90265*2^37,76665*2^42,13,6,3⟩,.t 4 30 111)]
set_option maxRecDepth 100000 in
def sA_5 : SU := ⟨⟨⟨2^15*pk2 290 67 [[0x1be6c6fdafadc27350b8,571623893511,-284333907261,-518546332540,0x242768d5408,0x16819768474,0x1de9eb7d128,466570439681,111946430035,0x174e5832a7c,-0x2686ba52631,581855628916,-74095209148,7818516015,-757752571,69764569,-2887148,359427,-8947,-1322,3140,-3285,1888,2337,-1770],[0x25736e5bd74,0x1fd3a439259,-822025222096,0x1955f2f0bbd,-235013909646,-236868265490,291709787075,-27808065402,2114539025,-176514090,18660584,-366331,54180,3959,3617,2059,-1509,209,22,-10,1],[645920318984,35333411735,2181235763,83446591,5492500,-547762,-124337,-1397,216,-100,19,-1]],2^55*pk2 290 67 [[0x9c38f133004bd7,0x100564576f91c2,0x1119fe103da4b,-0x190b42664021,0x187391c172f,-86009991460,2626371794,83414413,-22548519,3105862,-361060,37522,-3690,350,-32,3],[75737556655,-991315969,-174799810,8271356,-171309,-9352,4809,-715,89,-10,1],[-9197,-421,-32,8,-1]],2^53*pk2 290 67 [[0x29bef85ad7e401,0x306e99db65d49,-0x2234c8aa35a9,0x71432bd8fb2,0x144d4bcb5cb,-89126680824,618545763,-255048226,8335586,289069,-41448,19019,-1521,55,-8,1],[11058134896,-1267987581,401216812,32740783,-3682583,-147263,11916,-1012,37,3,1],[5055,6620,-51,-90,-1]],0xb0f6998fc8000,0xcc7e07dd69e1d7e7a,0x2d30d264a5022e498⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 67 [[-0x59c77f210aeb597e3e5a2b70,0x1e96e54467028a,-0xf37331619964b,-0x1bbfc401cea438,0x84f3d91af9ba22,0x52c3adf73a04bd,0x6e013d2393e059,0x18f7ba580140a7,0x5fd98e2384f37,0x55b4a3801de003,-0x8dad336656c794,0x1f231065d17343,-0x3f70f0b755574,0x6b1bde1ee6fa,-0xa61786ef81a,0xf4aad471ea,-43488043315,5413911295,-134763408,-19906548,47299031,-49475572,28436356,35198332,-26664885,22861551,-1029059,-376810,147471,-16384],[0x89b8d30dcb9207,0x750a2431969e9f,-0x2bfd3d5bf74c2b,0x5d2b6eb2bf35fb,-0xc938bc2abe985,-0xcacf310abc679,0xf9c3e9c2b58af,-0x17cf410f0706f,0x1cf7c734c54a,-0x26b0adb5d59,281077524423,-5517915198,816090703,59639178,54488552,31015940,-22734486,3150400,334363,-146221,16248,-18,-15,-4,2],[0x2290b5fc745fda,0x1e40bc67a6506,0x1de1afba95bb,0x124a696da20,82731513627,-8250738708,-1872845670,-21046705,3257682,-1499190,286542,-22234,1731,26,2,-5,2],[-1390140170,-159293750,-23194650,-582780,-172340,-2504,-1054,8,-5]],72134873190944998249711354675752310013656248659887293353426944,0x28ac39cffd1ec8e7d85d304436a03e0fff8788f90⟩
set_option maxRecDepth 100000 in
def dtA_4 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[29456893913,886517346,109964409,-360385,571767,-15933,2795,-128,14]],⟨⟨-25,-8,-1024⟩,⟨-1024,-213,-125⟩,⟨-49,1024,3⟩⟩,574915*2^38,778927*2^35,900249*2^34,4,2,63⟩,.no),
(⟨pk2 290 67 [[37892146801,1399699026,168195951,1786388,836994,-13010,3742,-165,23]],⟨⟨-7,-2,-1024⟩,⟨-1024,-206,-142⟩,⟨-53,1024,4⟩⟩,613423*2^38,824291*2^35,652505*2^36,4,3,12⟩,.no),
(⟨pk2 290 67 [[48846736855,2030824422,237466838,3790702,1116925,-15042,4633,-213,24]],⟨⟨-1,0,-1024⟩,⟨-1024,-204,-158⟩,⟨-57,1024,5⟩⟩,81927*2^41,221729*2^37,804421*2^36,4,4,4⟩,.no),
(⟨pk2 290 67 [[59974541781,2645629177,301544048,5100794,1356783,-18556,5738,-246,9]],⟨⟨0,0,-1024⟩,⟨-1024,-204,-170⟩,⟨-59,1024,5⟩⟩,700141*2^38,956447*2^35,429731*2^37,3,4,1⟩,.no),
(⟨pk2 290 67 [[64200194599,2906031607,326049566,5635359,1474109,-14955,6697,-201,31,-4,1],[168676,12796,1442,56,8]],⟨⟨0,0,-1024⟩,⟨-1024,-204,-177⟩,⟨-61,1024,6⟩⟩,367605*2^39,258293*2^37,218281*2^38,3,4,1⟩,.t 14 15 111)]
set_option maxRecDepth 100000 in
def sA_6 : SU := ⟨⟨⟨pk2 290 67 [],2^56*pk2 290 67 [[0x50ceb6b4c3f623,0x887540031ec5a,0x9ab43dd6f2e5,-0xae49174f633,0xea50ecbcac,-39096631999,2257860640,58482203,-4352285,1671680,-143842,19046,-1797,180,-16,2],[39747692404,-282536955,-50697989,5555697,-32849,-4639,3667,-362,53,-5,1],[-3267,-24,-19,2,-1]],2^54*pk2 290 67 [[0xa243c396ac1e3,0x22211bd54b3ae,0x434999dc973f,0x1500716a1f9,90476519777,-5697171861,2232488823,-134440617,15115463,-284648,23600,4330,-481,74,-8,1],[9944244688,969494719,52743280,-5799004,522552,-4506,428,100,6],[7793,-229,-34,3]],0x62611c7f2981540,0xfa1d6a07890b21b6c,0x5532c56cbdab8aab7⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^125*pk2 290 67 [[-0x3cebf1b1d98c49835034b,0x534768a2b24,-0x1f570f89f98,-0x28213fe60880,-0xab3ede5b72a,0x93e6e954042e,0x1aa5e8a50d01,-0xcc323f33f113,-0x1cd03329ee5d,0x5b558a3cfbc5,0x904e3b51f0a,647151219440,-103416000836,17735312222,-1796158874,198754016,-6865086,1266971,-46080,4417,2665,-2989,1735,2148,-1627,1395,-63,-23,9,-1],[0x1f7a57a135d0bd40,0x121d6ea683efdab,0x1965c2b4e326fa,0x12054fe5f4ee8,0x304d9dd36903,656201331943,719942966874,-32033812975,6397290401,-409680951,48056425,-344086,289633,-2394,4924,1847,-1378,192,20,-9,1],[357658802131,18452409822,-376055921,98709535,-34064882,-1819844,-353441,-5740,-1250,-111,10,-1],[-84847,-9723,-1416,-36,-11]],195794756097588603785043955552600729675643004498019862100049920,0x9667b26dcda4e27d5a8ac3a3e913fe08edb13aee0⟩
set_option maxRecDepth 100000 in
def dtA_5 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[67684176776,3064122379,342254252,6175046,1629228,-6948,7940,-162,36]],⟨⟨0,0,-1024⟩,⟨-1024,-204,-181⟩,⟨-62,1024,6⟩⟩,864065*2^38,14563*2^42,800837*2^24,1,1,63⟩,.no),
(⟨pk2 290 67 [[86012535628,3933570445,441168859,8911146,2214029,4958,11361,-113,59]],⟨⟨0,0,1024⟩,⟨1024,-204,183⟩,⟨63,1024,-6⟩⟩,877621*2^38,475113*2^37,539983*2^26,1,2,4⟩,.no),
(⟨pk2 290 67 [[110909632465,5134286557,582181568,13575941,3111498,30249,17002,41,91]],⟨⟨0,0,1024⟩,⟨1024,-204,184⟩,⟨63,1024,-6⟩⟩,891561*2^38,980645*2^36,575125*2^26,1,2,1⟩,.no),
(⟨pk2 290 67 [[147194091967,6926410213,798921767,21949098,4606185,86823,27471,487,167]],⟨⟨0,0,-1024⟩,⟨-1024,-204,-186⟩,⟨-63,1024,7⟩⟩,905723*2^38,1012039*2^36,146187*2^28,2,3,1⟩,.no),
(⟨pk2 290 67 [[186798023885,8982934827,1060146058,34805597,6716905,201997,45049,1597,317]],⟨⟨0,0,1024⟩,⟨1024,-204,188⟩,⟨64,1024,-7⟩⟩,934535*2^38,66539*2^40,148687*2^28,2,5,1⟩,.z 37)]
set_option maxRecDepth 100000 in
def sA_7 : SU := ⟨⟨⟨pk2 290 67 [],2^56*pk2 290 67 [[0x5b9852ccd261c3,0x949e852d94c41,0x8c38956d71ab,-0x10f9ce0cc083,0x122d70035f7,30730469521,2932441920,-1290995019,-60832302,39559605,5133131,76164,-26392,645,440,-10,-3],[50985047232,-789276724,-168936981,3519313,1743547,101412,-24142,-3271,441,124,3,-1],[7387,-1916,-46,29,-3]],2^55*pk2 290 67 [[0x6823684bbf7b4,0x150c8940b9731,0x24c33b8479a9,-464172671386,-25996826657,6607747178,2857445732,-245773684,-23388568,3596808,1393815,114154,-3122,-503,88,10,-1],[7221022269,613057818,6863934,-7812224,593780,62394,-1494,-1272,-15,37,4],[8114,-399,-73,3,1]],0x61e05c10c9c2a92,0x3965807db92c782,0x1b08aaaaaaaab⟩,⟨⟨0,0,1024⟩,⟨1024,-203,220⟩,⟨71,1024,-10⟩⟩⟩,2^125*pk2 290 67 [[-0xddf1e445973f8d1f4004a,0x1e30ca7f8331d32f0f859,-0x6349fb6bb82b90531e8,-0x53232bd3a6916123344,0xa38d0ffa1830749ab1,-0x118b679dc2fd769d07,0x1c8bf5ce11535707c,0x247f68e5b65b13c1,-0x113172aad50494b2,0xd437ca4c939905,0xa52f3b5d95103,-0x15c2eed978b3a,0xfc5fa908c75,356343443701,174777069494,-17742459128,-2288008170,151574183,49808849,2413846,-417855,-2222,5163,2272,-1644,1391,-63,-23,9,-1],[0xbe4ef9b9f7cff9b3,-0x16206252baac2e05,-0x3950bab0d54493,0x422ba995006277,-0x535f710221217,0xc1a0ecbe063a,-0x19585da8ba55,-0x29de1167a43,0xf6e2842e74,-431447525,-3699294474,-151148810,38552919,2521291,-189661,-47094,-4724,1657,95,-24,1],[717486945494,-243358344069,20526894112,5225609464,-1283714045,106492885,-5694984,-684051,434966,-60256,-532,592,-49,4,-1],[-84847,-9723,-1416,-36,-11]],812766720063197354847006152492657091173771580774058285129007104,0x3b536925d10570815b0dc0547b7ff29a3b38c8f550⟩
set_option maxRecDepth 100000 in
def dtA_6 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[258886856221,-33259192528,-397589441,245429243,-33131527,6592005,-453698,-78018,14309]],⟨⟨0,0,-1024⟩,⟨-1024,-204,-190⟩,⟨-64,1024,7⟩⟩,540419*2^39,815921*2^37,201483*2^31,3,5,1⟩,.no),
(⟨pk2 290 67 [[314295047401,-40851362033,-474308419,312945747,-39475582,7787817,-602677,-92723,18660]],⟨⟨0,0,1024⟩,⟨1024,-204,193⟩,⟨65,1024,-7⟩⟩,8851*2^45,442483*2^38,818733*2^29,3,6,1⟩,.no),
(⟨pk2 290 67 [[396933276207,-52364631833,-577494382,420542851,-48953858,9416027,-842655,-111201,25814]],⟨⟨0,0,1024⟩,⟨1024,-203,197⟩,⟨66,1024,-8⟩⟩,37125*2^43,975039*2^37,415869*2^30,4,8,1⟩,.no),
(⟨pk2 290 67 [[531271875713,-71504625864,-713676390,611344996,-64771607,11667406,-1261664,-130991,38755]],⟨⟨0,0,1024⟩,⟨1024,-203,203⟩,⟨67,1024,-8⟩⟩,316265*2^40,138573*2^40,844949*2^29,5,12,1⟩,.no),
(⟨pk2 290 67 [[548351029570,-75602167094,-629289595,694952614,-67538605,10627783,-1431579,-101605,44815]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-211⟩,⟨-69,1024,9⟩⟩,684103*2^39,672249*2^38,429185*2^30,5,11,1⟩,.no),
(⟨pk2 290 67 [[548351044142,-77533574501,-472632244,765539079,-70589750,8893184,-1498153,-53410,48304]],⟨⟨0,0,1024⟩,⟨1024,-203,220⟩,⟨71,1024,-10⟩⟩,369941*2^40,802275*2^38,218001*2^31,5,10,1⟩,.no)]
set_option maxRecDepth 100000 in
def sA_8 : SU := ⟨⟨⟨pk2 290 67 [],2^57*pk2 290 67 [[0x354a608f9c5477,0x4f1374e7c4c82,0x3323be717ced,-0xb87392d8777,0x1160cd9bcff,40456674436,-9464163257,-1140975274,213751923,67437960,3121130,-218444,-10701,6264,176,-119,-1,2],[34438942582,-1133047737,-194539974,11351206,3140179,-172230,-62707,4297,1236,104,-14,-1],[15792,-3696,-12,68,-5,-1]],2^57*pk2 290 67 [[0x2336121beb7e5,0x68153b22aaeb,0x8fa0fa2af46,-622492378525,10798468559,8554144150,323973565,-236794972,7361254,7745517,848141,1249,-4843,703,100,-11,-2],[2833117868,166456135,-14326713,-3256594,592314,26135,-9661,-499,208,35,-1],[4513,-403,-57,7,1]],0x9a8b2ccea196452,0x76cf018fd559662,0x1d400a28a28a3⟩,⟨⟨0,0,1024⟩,⟨1024,-203,279⟩,⟨82,1024,-16⟩⟩⟩,2^125*pk2 290 67 [[-0x17b24ebcf60679784476a2,0x3fd28bf2c40d66aa6f6b8,-0x17fb52f4cee72b28a8c0,-0xc03efc1cb6233d1bbe7,0x1b110f882409a0dd57b,-0x1d168aefa75dbb84dd,0x1cf8549b1151fc0ba,0xf6626d8fbfd8579,-0x184d000d4ae82a6c,0x1c353faf51bb7d4,0x2931c366eb34c,-0x29d0db915f9f8,0x44e5775f1ff5,0x2de76a7d8e4,-396336486355,-111511909293,8953887229,2239866009,60148713,-7564464,-5362,217702,45,-1056,-1606,1440,-63,-23,9,-1],[0x19af532ff1d3d17a1,-0x3d368534cd8a0371,-0x3a6785f68e1e7b,0xd844385ae3a174,-0x10c1f8f8490614,0x54ea5d835227,-0x2c06f5f03fee,0x46181eb5bed,0x1d192abac20,-67242941053,-13719497173,614113591,259583866,-20363660,-2729209,199904,40514,2513,-484,-10,9],[0x504a336295c,-0x1ead8072949,186051424520,34089449849,-8842519476,508666908,30730930,-2136533,370405,-189375,13335,1879,-226,-28,2,1],[-84847,-9723,-1416,-36,-11]],1431236255616619881749480365819374440894108000958456344430510080,0x905ff81bb76db09ff2b3d649422afffc2c610be1f0⟩
set_option maxRecDepth 100000 in
def dtA_7 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[548351028826,-79561268527,-259894291,840246459,-76687988,6942687,-1462424,6850,48807]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-230⟩,⟨-73,1024,10⟩⟩,100199*2^42,943887*2^38,885855*2^29,5,10,1⟩,.no),
(⟨pk2 290 67 [[548351030213,-81670834787,16714110,916670381,-86480335,4932925,-1287694,73139,44637]],⟨⟨0,0,1024⟩,⟨1024,-203,240⟩,⟨75,1024,-12⟩⟩,866953*2^39,554131*2^39,449963*2^30,6,9,1⟩,.no),
(⟨pk2 290 67 [[548351048157,-83841160849,364050454,991467592,-100489047,3101376,-946327,134849,34511]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-252⟩,⟨-77,1024,13⟩⟩,952529*2^39,640371*2^39,228555*2^31,6,9,1⟩,.no),
(⟨pk2 290 67 [[548351030395,-86043162717,787084194,1060344361,-118980957,1762226,-431332,177188,18236]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-265⟩,⟨-79,1024,14⟩⟩,523277*2^40,184983*2^41,928741*2^29,6,9,1⟩,.no),
(⟨pk2 290 67 [[548351022407,-88238594420,1287699292,1118189387,-141818928,1281227,231288,183265,-2572]],⟨⟨0,0,1024⟩,⟨1024,-203,279⟩,⟨82,1024,-16⟩⟩,287411*2^41,26749*2^44,943493*2^29,6,8,1⟩,.no)]
set_option maxRecDepth 100000 in
def sA_9 : SU := ⟨⟨⟨pk2 290 67 [],2^58*pk2 290 67 [[0x1fd75135af65b6,0x27499b63d44ee,0xae458d1af65,-0x5f68c8a19ea,0xe9c75c870f,-27319203085,-9433698793,977581840,95359414,2462207,54930,267941,-23864,-700,363,-26,-1],[24513519064,-1572054507,-153696042,27265235,1496610,-583050,2588,12835,-1162,-21,18,-1],[21821,-6033,236,118,-18,-1]],2^57*pk2 290 67 [[0x32348050b3c96,0x7b4f7859438d,0x6d34e38c788,-0x102b0db8875,100526363839,8023748061,-1547008227,-99132231,46037356,2867066,-267904,68129,1400,-647,9,11,-1],[4808734455,57311050,-47644806,-807373,1424620,-113591,-19092,3758,108,-43,2,1],[10766,-1703,-92,42,0,-1]],0x103f2c8291efbb95,0xe3a5b8f43b053ea,0x1fa5ebaebaebb⟩,⟨⟨0,0,1024⟩,⟨1024,-203,381⟩,⟨97,1024,-34⟩⟩⟩,2^125*pk2 290 67 [[-0x206b457a9c994a4594dea8,0x61a51b1dca4cf33d577d0,-0x3b8bab13b8fc5ad0bac7,-0x12077e5166f8c6f8d301,0x3658cb9a8362afc7dd8,-0x3f36b2ee3c8cb1b228,-0xede45cb3c0a40ac7,0xb543a27b73b3b002,-0x173e690f15e38aed,0xbdcbac6e6c9070,0x125a0080dfb52c,-0x16ddfa7874574,-0xc9b0e200ff5,0x29aee04ca5f,472297834878,-142729096351,13729949475,562602462,-299776365,39916717,525986,-757871,75836,7796,-3289,1462,-41,-25,9,-1],[0x2ccf68892bfc7278d,-0x8081e6889f000242,0x2411a8ca5ffbd1d,0x1ee5ca5e70448a0,-0x3ebdc7ff97aa40,0x6480952a110e,0x7ef4dc477c6a,-747687201210,-0x1c5d5990b45,253893349767,13969169036,-5491608061,176445122,53732047,-2167413,-954395,108250,6026,-2125,69,30,-1],[0x128c6503b2cd,-0x7b6e4d5687d,0xec1d41548a,101452800628,-43908776088,3740747363,338710319,-96607908,2637487,1458736,-152673,-15439,3966,-56,-58,6,1],[-84847,-9723,-1416,-36,-11]],1997188715445353941237666716600702837525089886990744016541188096,0x121e6a5326e9c448512e3ca64d4ce1963fb004bfbd0⟩
set_option maxRecDepth 100000 in
def dtA_8 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[548351049437,-90379021297,1863306971,1159405892,-168322564,2024153,973525,138161,-24105]],⟨⟨0,0,1024⟩,⟨1024,-203,295⟩,⟨85,1024,-18⟩⟩,632877*2^40,7641*2^46,958479*2^29,6,8,1⟩,.no),
(⟨pk2 290 67 [[548351037823,-92405193433,2505390426,1178481546,-197180353,4279776,1685221,34486,-40714]],⟨⟨0,0,1024⟩,⟨1024,-203,313⟩,⟨87,1024,-21⟩⟩,347677*2^41,556061*2^40,973703*2^29,6,8,1⟩,.no),
(⟨pk2 290 67 [[548351032877,-94247096146,3198191401,1170792326,-226464395,8169006,2227924,-122213,-46277]],⟨⟨0,0,1024⟩,⟨1024,-203,333⟩,⟨90,1024,-24⟩⟩,47741*2^44,632975*2^40,989169*2^29,7,8,1⟩,.no),
(⟨pk2 290 67 [[548351016771,-95824809007,3917831276,1133563512,-253792016,13564351,2464199,-310780,-36384]],⟨⟨0,0,1024⟩,⟨1024,-203,355⟩,⟨94,1024,-28⟩⟩,852267*2^40,90163*2^43,1004881*2^29,7,8,1⟩,.no),
(⟨pk2 290 67 [[548351042259,-97050514619,4632224029,1066823976,-276648907,20052230,2297121,-497051,-10549]],⟨⟨0,0,1024⟩,⟨1024,-203,381⟩,⟨97,1024,-34⟩⟩,118887*2^43,410489*2^41,510421*2^30,7,8,1⟩,.no)]
set_option maxRecDepth 100000 in
def sA_10 : SU := ⟨⟨⟨pk2 290 67 [],2^59*pk2 290 67 [[0x13c2542e576421,0x10ab92d0e63b6,-984042908111,-0x22fce7dc7bb,532496051907,-45035914583,-822958267,709240331,-98226417,24529019,3819423,-383281,-10870,6831,-365,-99,21,-2],[18793964253,-2117494679,-34019411,35976765,-3181208,-250670,77731,-3293,-1314,404,-15,-8,2],[28582,-9964,1045,113,-47,5]],2^58*pk2 290 67 [[0x2694685430e0d,0x40b909caa176,0x175dbf8c3cc,-596872289161,99004024213,-4102669956,-670703012,109065230,-4053464,3716604,1193578,-18162,-13857,1885,91,-48,5],[4560523570,-277418818,-35887602,6478108,333153,-185052,14955,2062,-628,101,6,-3],[14511,-3778,199,70,-14]],0x1e849ac9a00bef94,0x1b7da80ea2ab054e,0x223e24924924a⟩,⟨⟨0,0,1024⟩,⟨1024,-202,605⟩,⟨119,1024,-111⟩⟩⟩,2^125*pk2 290 67 [[-0x27903a00bed20683afc71d,0x7f1d728090aeeabfa4384,-0x691f08764f991bc9abb3,-0x146665a610f961ae98bb,0x51155b976ae99ace559,-0x84f4106347cacc8e63,0x2371fc522e4661f3d,0x19fcec52b8d2adba1,-0x4ada901f188fedd4,0x448419ce53e9943,0x32dfaf2670f996,-0x1060b8e4f4c406,0x1774a4d69e1c9,0x48d32d3584e,-0x428a99264a6,266715907824,50672629179,-11363104462,624550951,267715608,-44197666,972549,623047,-91208,622,2418,-233,-15,11,-1],[0x4911a62861575aa19,-0xf877a0fa011de241,0xc725824522ecab1,0x323f82387b9517d,-0xb50a3fec2e75e7,0xd8f698076bd66,0xdc36e2ac69d9,-0x5016caa097d4,0x6a96fbce4ba,0xfc23851e1a,-212282634045,-3934627244,5515335234,-740728211,140673,14536823,-2192192,50652,34048,-5125,-4,99,-11,-1],[0x364a1161ef33,-0x1951fcd97223,0x4320b4f9a58,33599015472,-154974250739,27738171976,-1626994156,-330270550,93612324,-8032440,-639296,228787,-15693,-2604,656,-31,-12,3],[-84847,-9723,-1416,-36,-11]],2469304035976130057099025710059638058961790350506463594511597568,0x22c9381766b05b9dfa7ec868cd3de3405546807ba20⟩
set_option maxRecDepth 100000 in
def dtA_9 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[548351075240,-97831699208,5302128475,974103500,-292833487,26967076,1707042,-642535,26767]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-412⟩,⟨-101,1024,41⟩⟩,66561*2^44,939157*2^40,1037057*2^29,7,8,1⟩,.no),
(⟨pk2 290 67 [[548351062401,-98075635578,5883587348,862589294,-300917998,33505450,769238,-716834,67240]],⟨⟨0,0,1024⟩,⟨1024,-203,447⟩,⟨105,1024,-50⟩⟩,594131*2^41,534983*2^41,526765*2^30,8,8,1⟩,.no),
(⟨pk2 290 67 [[548351013325,-97694912591,6331770237,742512547,-300576473,38894646,-359022,-708547,101695]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-490⟩,⟨-109,1024,63⟩⟩,673437*2^41,609497*2^41,133783*2^32,8,8,1⟩,.no),
(⟨pk2 290 67 [[548351100036,-96613574734,6605908704,625707559,-292639760,42559528,-1480212,-629147,123583]],⟨⟨0,0,1024⟩,⟨1024,-203,541⟩,⟨114,1024,-82⟩⟩,95399*2^44,173781*2^43,33977*2^34,8,8,1⟩,.no),
(⟨pk2 290 67 [[548351049227,-94773092818,6674643864,523545196,-278819849,44224597,-2410655,-507584,131042]],⟨⟨0,0,1024⟩,⟨1024,-202,605⟩,⟨119,1024,-111⟩⟩,865677*2^41,792869*2^41,552267*2^30,9,8,1⟩,.no)]
set_option maxRecDepth 100000 in
def sA_11 : SU := ⟨⟨⟨pk2 290 67 [],2^60*pk2 290 67 [[0xcfea37af13fb7,0x4580b0eaeb57,-0xfbd7c654b7,-550532755093,146851061940,-16097670260,524463925,46542504,-36088362,54826249,301073,-614321,86073,-4053,-449,96,-8,-1,1],[16139267269,-2836368369,151634131,29886909,-8013248,841726,-5701,-13750,2333,290,-96,4,3],[40784,-17825,3130,-95,-81,21,-3]],2^59*pk2 290 67 [[0x2140b20c47232,0x161127617d1c,-95448344902,-181884517288,43104876130,-4105871533,60967763,12840294,-9532585,16941905,470392,-196743,20249,54,-222,18,1,-1],[5124194148,-795800545,28208121,9988393,-2030291,147602,9562,-4009,417,216,-43,0,1],[24009,-9292,1427,-6,-43,9,-1]],0x3fdb92bd7a40f506,0x5362104104105,0x398a577270e0b93d⟩,⟨⟨0,455,0⟩,⟨-1024,379,-202⟩,⟨-154,1024,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x2c43825c4351e5c8cd7b8e,0x915fe81452c79f0319d1e,-0x86b01889cf6779148c68,-0x14da87a5e0de0171540c,0x5f43a9cfa00ac92fd09,-0xb4d90afdd8abd36d40,0x713b6ae7646e089f2,0x1b59c4384dafb4e84,-0x6b295cacc693125c,0x9d86fc494f2a539,-0x2b245ac70a123d,-0x19bad2dad89036,0x4c87642d351e9,-0x655c8947461e,-558003575598,0x16391ebe81a,-237471405736,9779203843,6709854694,-680970577,-31682092,18388593,-2486361,102759,26006,-5162,695,-31,-1,1],[0x76ef5ef0475f3a794,-0x1d267da75a1e02fe6,0x264566121f22173c,0x3b49d21da49ccd7,-0x18544a977d1bc05,0x35d0228b88d368,-0x27e6d3aab7024,-0x8f99bbbc9c73,0x25908fd88933,-0x1651fb6c5e8,-535826036332,74511311236,6887808144,-3160253364,459915716,-15989476,-8062392,1981683,-175390,-9257,4480,-445,-4,9,-2],[0x97b63348be34,-0x4ecae07cdee0,0x10a6847e11d7,-0x10af75d88ce,-386652992084,126214350727,-18289150970,907999438,257853294,-72687226,7832856,89568,-149247,17168,895,-524,57,7,-3],[-84847,-9723,-1416,-36,-11]],2775940934335570484970246506271433128638285331295201650238554112,0x43aa65699bea7babc507943db2548f805a25ae779e0⟩
set_option maxRecDepth 100000 in
def dtA_10 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[548350905862,-92137748316,6520869066,444707356,-261179867,43916537,-3024685,-378449,126538]],⟨⟨0,0,1024⟩,⟨1024,-202,688⟩,⟨125,1024,-160⟩⟩,500231*2^42,910627*2^41,561039*2^30,9,8,1⟩,.no),
(⟨pk2 290 67 [[548351285107,-88698295479,6145036956,393407880,-241543566,41881793,-3273785,-269781,114704]],⟨⟨0,0,-1024⟩,⟨-1024,-202,-800⟩,⟨-131,1024,256⟩⟩,143955*2^44,1039861*2^41,569951*2^30,9,9,1⟩,.no),
(⟨pk2 290 67 [[548351101970,-84472986071,5566116962,368599953,-221073934,38473291,-3180371,-195805,99878]],⟨⟨0,0,1024⟩,⟨1024,-202,972⟩,⟨138,1024,-496⟩⟩,662723*2^42,603797*2^42,144751*2^32,9,9,1⟩,.no),
(⟨pk2 290 67 [[548351169346,-79507019275,4819979237,364430460,-200175640,34064143,-2816978,-156332,84710]],⟨⟨0,0,-597⟩,⟨-1024,-202,-812⟩,⟨-146,1024,1024⟩⟩,381311*2^43,702063*2^42,1008907*2^30,10,9,1⟩,.no),
(⟨pk2 290 67 [[548351094932,-73868462828,3955336736,371788775,-178712222,29012047,-2282275,-141186,70129]],⟨⟨0,455,0⟩,⟨-1024,379,-202⟩,⟨-154,1024,1024⟩⟩,891547*2^42,672401*2^31,204201*2^44,10,1,9⟩,.no)]
set_option maxRecDepth 100000 in
def sA_12 : SU := ⟨⟨⟨pk2 290 67 [],2^62*pk2 290 67 [[0x4b87bb0a02ef5,-0x4126d515ce1c,0xcb590c30fd0,-0x151fdaceb21,-116160059931,87577234325,-19873360081,2115231312,67113654,-7177159,13366679,-3058128,394968,-22490,-3290,1404,-364,71,-5],[8405867362,-2710373935,543367405,-74042529,2694536,2227811,-847516,176546,-20764,422,605,-204,41,-5],[36760,-24131,8322,-1913,278,-4,-13,5,-1]],2^62*pk2 290 67 [[0x8b81092c2bf4,-0xee2d23fb7d8,0x34b083ebef6,-498225420594,6841145640,18088378579,-5693057969,952053041,-75302995,5297594,3855693,-1223859,220510,-25528,851,526,-200,45,-6],[1920593574,-719716486,175978630,-31655991,3220219,357381,-275115,76145,-13033,1316,91,-82,23,-4],[14292,-9735,3635,-944,170,-14,-4,2,-1]],2,0xf2c1115cf49b102a,0x101c4f16293d3a9f2⟩,⟨⟨1,0,0⟩,⟨0,1024,-201⟩,⟨0,217,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x2caed05ab0150eccc2f916,0x8f0d7e5a365b7099f901b,-0x6e9deb58947c8a57e4bd,-0x1a3fa83302b8ae16c286,0x65df2e768dafb333e9e,-0x90afc89e75a72163bb,-0x84e5fddff42e3482f,0x461f327f629e458e7,-0x83a5a712faf9790c,-0x1992c0be864a91d,0x36b761e13388c9d,-0xa82d8970d1b8db,0xe9a4915885cba,0x549430d57344,-0x474c953b7ec6,0xcfe492653ad,-0x315a9aa7f84,753021273715,-17297385616,-7816365695,2207830854,-484241537,86218828,-8846900,-456139,334678,-60034,8311,-306,-171,48,-6],[0xcda039684194a2974,-0x42f08793e66047952,0xb17fb1edf30f8294,-0xec410647f9b2484,-0x190ff15cd28568e,0xf8fd034728a82b,-0x3c38404d348ec0,0x8ae59b4b3b023,-0x5ba22304642e,-0x22148f542e47,0xc0316044c17,-0x270161645b2,368718077275,-18664634406,-5721729650,2019674380,-386344293,51505027,-2884315,-721761,271334,-51956,7378,-626,-42,31,-7,1],[0x1d1dce81a6fe8,-0x1387c1bd1117e,0x67af6c819872,-0x1560210bbf81,0x255716230f5,236101900620,-203666268454,57234773015,-10112775014,918546177,102684976,-65869433,16307726,-2538368,177937,35605,-16611,3614,-497,26,9,-3,1],[-84847,-9723,-1416,-36,-11]],2786345424521925971706262737741517858579783609040104415716966400,0xac0c47cdc116a65c6c01ec2c372e6b7efb3f45f0e60⟩
set_option maxRecDepth 100000 in
def dtA_11 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[548351599257,-67643077559,3028183285,380472584,-156397576,23660036,-1679834,-136617,56151]],⟨⟨0,682,0⟩,⟨-1024,1024,-202⟩,⟨-164,669,1024⟩⟩,522627*2^43,911443*2^30,955351*2^42,11,1,9⟩,.no),
(⟨pk2 290 67 [[548351461565,-60927224872,2095730082,381331069,-133158401,18339720,-1100741,-130942,42724]],⟨⟨0,-436,0⟩,⟨1024,-1024,-201⟩,⟨175,-381,1024⟩⟩,620949*2^43,181043*2^33,557509*2^43,11,1,10⟩,.no),
(⟨pk2 290 67 [[548349494613,-53821211098,1211008623,367853387,-109323313,13355869,-610995,-117719,30180]],⟨⟨1024,0,0⟩,⟨0,1024,-201⟩,⟨0,187,1024⟩⟩,626473*2^30,737183*2^43,661789*2^43,31,12,10⟩,.z 352),
(⟨pk2 290 67 [[546616593061,-178712984452,30243777018,-1957768366,-577410992,219879214,-35093631,699085,877456]],⟨⟨1,0,0⟩,⟨0,1024,-201⟩,⟨0,201,1024⟩⟩,6,590799*2^44,550691*2^44,343,16,17⟩,.k 351),
(⟨pk2 290 67 [[546614390372,-149556059880,16469658519,1137057321,-823550644,136006312,1655778,-5449011,975758]],⟨⟨1,0,0⟩,⟨0,1024,-201⟩,⟨0,217,1024⟩⟩,7,379159*2^45,183175*2^46,704,17,23⟩,.k 351)]
set_option maxRecDepth 100000 in
def sA_13 : SU := ⟨⟨⟨pk2 290 67 [],2^63*pk2 290 67 [[0x3802dcc36eadd,-0x850f2305a134,0x18d03587dbc9,-0x237c0a94e46,-348709427865,185630930860,-36699527060,3169954830,387280876,-241443872,52328110,-5388926,-430206,311686,-69028,7258,604,-434,95,-10,-1,1],[9062102088,-4575731624,1397435919,-287932071,30942092,3869948,-2806731,731595,-105722,365,4573,-1418,234,-10,-7,2],[64356,-59217,29142,-9717,2249,-292,-25,27,-8,1]],2^64*pk2 290 67 [[0x4bf979c36efd,-0x163b90ac4427,0x5ba6fc0b03e,-0xf46cd80c46,56683053063,29433442762,-11704173142,2334598848,-221101978,-35160262,20167245,-4571604,522704,33980,-31376,7744,-964,-36,49,-13,2],[1514174826,-980072965,381302768,-104193184,19042858,-1248622,-604907,284126,-67886,8794,418,-565,164,-26,1,1],[17428,-18091,10228,-4003,1144,-224,17,8,-4,1]],2,0x34bae91e883c6600a,0x590590fab695e5745⟩,⟨⟨1,0,0⟩,⟨-1,1024,-199⟩,⟨0,328,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x27ad4c1800045d1f22ed8b,0x6906ec1ff582b24fab2d1,0xb771fa241154613adbe,-0x1fcba31e831ed3257eab,0x2c00f08193b9280e2a8,0x78fa1b64276d039ea7,-0x1f4adbf462770be55b,-0x3a561fb548b182cb,0x12237ba1dddcf2f4d,-0x3c64846cfe989cfc,0x48d087b8f07abb8,0xcf7e07b3346d21,-0x540f7005373375,0xde87849eb4dd4,-0xd604813cc04d,-0x3dbd819fd200,0x17b33e1f4915,-0x40d21332f29,273722810499,81927349004,-34154766806,7039088729,-792500158,-30475752,37114798,-8908356,-113352,492515,-114205,9021,1618,-579,67],[0x153f342d3b4f71ec5e,-0x8e4ee8b6d37f9c740,0x20195aa7c0a8ae257,-0x427613e22c3de00f,-0x10054c7d4ac43a5,0x30fff0aa4bdb4e1,-0xdce103cfe30264,0x20efd35fb8eda2,-0x100e79121fc36,-0xf828fb69bead,0x5029ea795884,-0xd2ec2d17e1f,765224578416,329830798340,-123124416268,19291117741,16996604,-823513114,228199154,-30175213,-444801,1188622,-292557,37148,824,-3100,568,30,-29,5],[0x4fbc2c1191ed6,-0x4370245af1def,0x1d343b07dfa05,-0x82f35774bf60,0x17001e38a2e6,-0xfa2817bbc4,-0xef9b877576,419648622086,-90845042216,6685734369,1963713515,-784954558,131695656,-4495479,-3940913,1285336,-221734,15301,5629,-2361,464,-35,-10,5,-1],[-84847,-9723,-1416,-36,-11]],2387200611266111537484513538023522799146099418362471433531031552,0x1d39b89f4e829cfaa65fc35c8ff1ce814094eabf7250⟩
set_option maxRecDepth 100000 in
def dtA_12 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[546615607497,-119925431627,4856191693,2863710560,-690945692,15159624,25981234,-5454992,18220]],⟨⟨1,0,0⟩,⟨0,1024,-200⟩,⟨0,236,1024⟩⟩,7,527187*2^45,620753*2^45,1091,19,25⟩,.k 348),
(⟨pk2 290 67 [[522694358293,-86752253068,-4009019048,3252831494,-341337003,-81094346,30364085,-1932616,-818259]],⟨⟨-1,0,0⟩,⟨2,-1024,-200⟩,⟨0,-259,1024⟩⟩,7,708779*2^45,234451*2^47,1446,19,26⟩,.k 344),
(⟨pk2 290 67 [[374273384304,-45323704198,-6826384574,2162979818,-19126417,-91920007,17376543,866966,-780784]],⟨⟨-1,0,0⟩,⟨1,-1024,-199⟩,⟨0,-285,1024⟩⟩,7,953577*2^45,359571*2^47,1267,15,17⟩,.k 340),
(⟨pk2 290 67 [[301764652035,-26359092625,-7272137285,1460966735,112966812,-81100394,9118588,1735795,-587389]],⟨⟨-1,0,0⟩,⟨1,-1024,-199⟩,⟨0,-307,1024⟩⟩,7,601879*2^46,953647*2^46,1187,12,14⟩,.k 335),
(⟨pk2 290 67 [[255699579696,-15244625500,-7052295396,968125287,172430300,-66864936,3890883,1917096,-407649]],⟨⟨1,0,0⟩,⟨-1,1024,-199⟩,⟨0,328,1024⟩⟩,7,362425*2^47,602325*2^47,1134,11,12⟩,.k 328)]
set_option maxRecDepth 100000 in
def sA_14 : SU := ⟨⟨⟨pk2 290 67 [],2^64*pk2 290 67 [[0x23b9b5083e228,-0x6ad82dd8ef75,0x130081127c2b,-0x16fa518c3f4,-345530698256,148158207131,-25536819713,1310476176,499835623,-159101485,16110898,2856344,-1435968,254462,-5944,-9327,2782,-365,-15,18,-4,1],[7254447339,-4185295588,1383391083,-296497867,31606828,4557447,-3056660,752582,-93396,-4492,4992,-1134,89,25,-11,1],[67447,-68460,36422,-12867,3097,-408,-38,39,-12,2]],2^65*pk2 290 67 [[0x3d5584be2d93,-0x1685cd8842ea,0x6016f317b45,-0x100c63c0152,49569157056,35134623012,-12914650405,2322939346,-141266406,-52005619,18415290,-2441397,-177382,156389,-33805,1974,1029,-381,61,0,-3,1],[1529227821,-1153845620,494346374,-143762384,27319608,-1806073,-910609,420396,-95780,10675,1105,-798,178,-14,-4,2],[22603,-26493,16478,-6946,2103,-431,35,15,-8,2]],2,0x6a4e808242f606650,0xc8ac3bdfdecbae179⟩,⟨⟨1,0,0⟩,⟨-1,1024,-197⟩,⟨0,421,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x2280e3abfedee2c3389ba3,0x4ccea8db9abffc72021d4,0x351878c89d286597c36c,-0x1788cc8394b5df65c0e1,0x919cc95598cbbcf45,0x9b08f79fe286f9c24b,-0xbbabbcd5aa5758af5,-0x4992a8e0fbc341e50,0x121e3d9841fe94851,-0x91430201b6dddde,-0xa38271cc993e5a4,0x3040b30f14aa19c,-0x6305e2856c114a,-0x33439f32288a0,0x472c917facb8a,-0x1080699af2b9a,0x1af2c3b1fd91,0x27cd0d2ac50,-0x18bed04f7fb,314408315898,-20168261601,-131979656,3892471970,-761410156,-61753153,42151206,-2951499,-966222,188213,7771,-4732,282,33],[0x1c59d3c1d57cd8cdb4,-0xcc0f905ef3932a937,0x30512a01eaf42a44d,-0x64d7b46115a51c23,-0x283d5f95d909707,0x4f3bbf5656ceaa9,-0x150774d8d84da59,0x2c6f583c9b286e,0x600fd8a79171,-0x1a544edba3757,0x6213a7f5fe7a,-0x7de83c27668,-0x1dedcf197cb,863405899286,-138852685876,-8506156141,15027053426,-2632198108,-141229123,123330083,-17653100,-746231,613363,-71583,-4549,5356,-400,-155,32,1,-1],[0x8cdfeb830adae,-0x7edb45eaf239d,0x39e0ea735c31c,-0x10d3f8cbef7db,0x3005bdf10705,-0x1c96c5e11b0,-0x217b0e6d23e,902818686494,-175588642071,3856911133,6544523879,-790076999,-187266815,68224343,-6846764,-778981,351340,-61833,8952,-542,-189,59,-3,-2],[-84847,-9723,-1416,-36,-11]],2036657235943630067813157894592190142019350000560274508741607424,0x304a8d6f9ce63ed51c2ba5c928697593d925f0620c70⟩
set_option maxRecDepth 100000 in
def dtA_13 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[222973693842,-8006536156,-6600651208,609991541,196795672,-53389993,596414,1825786,-267120]],⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,347,1024⟩⟩,7,431473*2^47,369019*2^48,1093,10,11⟩,.k 321),
(⟨pk2 290 67 [[198209913636,-3001243713,-6074626632,344438298,202721030,-41718022,-1457250,1632510,-163199]],⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,366,1024⟩⟩,7,1007411*2^46,443785*2^48,1060,9,10⟩,.k 314),
(⟨pk2 290 67 [[178633689916,597278387,-5537870733,144862549,198595826,-31943216,-2706994,1411307,-88032]],⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,384,1024⟩⟩,7,578953*2^47,32807*2^52,1038,9,9⟩,.k 307),
(⟨pk2 290 67 [[162687675792,3252638643,-5018810432,-6304030,189018891,-23885698,-3431202,1194645,-34218]],⟨⟨1,0,0⟩,⟨-1,1024,-197⟩,⟨0,403,1024⟩⟩,7,666439*2^47,76449*2^51,1046,9,9⟩,.k 300),
(⟨pk2 290 67 [[149406785626,5247748491,-4529671552,-121224007,176619425,-17295352,-3809993,995709,4109]],⟨⟨1,0,0⟩,⟨-1,1024,-197⟩,⟨0,421,1024⟩⟩,7,191505*2^49,711871*2^48,1055,8,9⟩,.k 293)]
set_option maxRecDepth 100000 in
def sA_15 : SU := ⟨⟨⟨pk2 290 67 [],2^65*pk2 290 67 [[0x15c7aa01e09ae,-0x48c7ab4d2586,0xc4dd0b866d0,-839582742457,-265588440172,96294773645,-14417784977,266536185,370799732,-70739572,-3264296,4547400,-1077871,80273,27223,-10955,1798,-32,-61,16,-1],[5307354768,-3271602490,1110532535,-236496010,23096182,4467354,-2548237,573689,-58081,-6671,3726,-579,-27,33,-7],[60663,-64474,35305,-12616,3004,-367,-50,41,-11,2]],2^66*pk2 290 67 [[0x2d3f24e696af,-0x1282224ef2c5,0x4f34b9944fb,-876569534499,24949665433,32091909478,-10523013180,1656666782,-41605993,-46487076,10711041,-139432,-519881,145946,-13229,-3754,1737,-318,11,11,-3],[1349688961,-1097632239,488276339,-143622641,26740979,-1398247,-1030972,430049,-89299,7754,1559,-717,111,5,-6,1],[24236,-30107,19470,-8392,2554,-512,34,21,-10,2]],2,0xc658e094013970d34,0x18ccd9de1bbd0beab4⟩,⟨⟨-1,0,0⟩,⟨1,-1024,-195⟩,⟨0,-513,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x1d58b2dd52739cbf8332b2,0x3736ff5a6af1a21ac0da0,0x3de4c9682e37fa4715b2,-0xecb50d14961b70b4a5e,-0x12c82b6c65c6c905020,0x743046fb236fb7fac4,0x43e91da2ab9851c1e,-0x56fbef036fb737150,0xa79d4462ab1c5bf5,0x26c96182c1c033dd,-0x1331d8ebc2be6c4c,0x39d6f521b1ce6d5,-0x33fa863cc31c79,-0x15888298a5c8dd,0x768c279c37ee0,-0x117410cc04f9c,0x30e3a204623,0x87a9003a1ee,-0x1fd4c23b3c5,152075115290,39888648262,4297256578,3585404645,-165093067,-254206612,29530714,3401022,-1236151,79366,22217,-1391,-34,-14],[0x238f74643d6dcac552,-0x108b52538100534d8c,0x3f562b99d8f0dfc74,-0x801d812b83ded108,-0x53b86b6a98a8d49,0x6c4ceccd69d4009,-0x1ab23137def80d6,0x317c984faa4d42,0x2428f735171d8,-0x213f24a904e4d,0x58d56e2d5e16,0x227476b0823,-0x44fd998ed14,0xf5f42317aa,-64811258243,-52702396609,21789433511,-874991012,-770591100,155883080,-988109,-4318108,642968,20902,-21168,3722,556,-244,19,5,-1],[0xdb475f2deac3f,-0xcacd4f3e728ba,0x5df7b90c4bb78,-0x1b5173444c948,0x4baa8ca4d462,-0x19cc12944b3,-0x3b220d882c7,0x155810ef94e,-265612404051,3415221764,12752570163,54537122,-745257865,120283877,5446586,-4597731,631541,-16874,-2846,1411,-172,-47,25,-4,-1],[-84847,-9723,-1416,-36,-11]],1702292572100210078895903190358088031433665774809786625302724608,0x4a159f1e4163a6d2f47d8bf08d47e5e5ed95ae8bf300⟩
set_option maxRecDepth 100000 in
def dtA_14 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[138123662499,6763870726,-4074049017,-208514167,162902679,-11924802,-3960273,818483,31289]],⟨⟨1,0,0⟩,⟨-1,1024,-197⟩,⟨0,439,1024⟩⟩,7,868729*2^47,830059*2^48,1062,8,8⟩,.k 286),
(⟨pk2 290 67 [[128408199477,7923852121,-3653046024,-274453288,148796821,-7562067,-3959902,663136,50431]],⟨⟨1,0,0⟩,⟨-1,1024,-196⟩,⟨0,457,1024⟩⟩,7,984665*2^47,475515*2^49,1070,8,8⟩,.k 278),
(⟨pk2 290 67 [[119928813709,8812211153,-3265197218,-323663733,134829314,-4027316,-3860071,527955,63716]],⟨⟨1,0,0⟩,⟨-1,1024,-196⟩,⟨0,476,1024⟩⟩,7,278493*2^49,544779*2^49,1077,8,8⟩,.k 270),
(⟨pk2 290 67 [[112451693955,9489896489,-2908681298,-359639987,121321658,-1174492,-3695375,410758,72669]],⟨⟨1,0,0⟩,⟨-1,1024,-196⟩,⟨0,494,1024⟩⟩,7,630243*2^48,623755*2^49,1082,8,8⟩,.k 263),
(⟨pk2 290 67 [[105809622207,10002654089,-2581589734,-385096145,108467221,1115293,-3489516,309365,78351]],⟨⟨-1,0,0⟩,⟨1,-1024,-195⟩,⟨0,-513,1024⟩⟩,7,714289*2^48,357359*2^50,1088,8,8⟩,.k 255)]
set_option maxRecDepth 100000 in
def sA_16 : SU := ⟨⟨⟨pk2 290 67 [],2^66*pk2 290 67 [[0xcf9574ad2263,-0x2e198ab93bd0,0x7638323a3aa,-402268979275,-177816688098,56421780760,-7480599198,-28676159,209809314,-24263157,-6722654,3181115,-540887,-2625,25226,-6679,733,68,-42,7],[3705410491,-2367110466,807220177,-167788660,14516640,3747616,-1848044,381141,-31418,-5782,2292,-233,-53,23,-3,-1],[50405,-54763,30217,-10716,2477,-269,-54,36,-9,1]],2^67*pk2 290 67 [[0x1fdce04ea264,-0xdd1630e4e14,0x3a637877977,-613162044698,6391586993,25039445254,-7381769045,1027598381,3011524,-31339106,4772534,700849,-451058,84012,715,-4579,1280,-150,-14,10,-2],[1110657471,-940136092,423384737,-123350734,22005241,-753213,-973802,365514,-68969,4462,1494,-512,51,12,-5,1],[23538,-30113,19755,-8519,2553,-489,22,24,-10,2]],2,0x165e4974a840a2e2d1,0x2df6a5eafb011ca9a0⟩,⟨⟨1,0,0⟩,⟨-1,1024,-194⟩,⟨0,608,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x182d8ade325f9f249296dc,0x264126d7e424122c9e80d,0x371cbeb73601b32a9d29,-0x7e4c455d8770faef681,-0x16ec15b1980c0e57d1a,0x3f9e42f71ad67f2110,0xbdac8d92fca3a6934,-0x455875eb4ceefc0e7,0x327824600d9f04b0,0x3fdf1f426381a057,-0x15bad5e3fe40c324,0x3438665cf49a526,-0x2f7b5f36fbd31,-0x1e89ffcb270125,0x7c7a682b794e0,-0xda4642d9026e,-0xd650279e7e1,0x99f24401678,-0x18cc800d035,-11774068461,72954042131,12100883598,-1224826353,208442185,-116711766,3019138,620747,-249916,76430,1559,-198,288,-62],[0x2b3b40bd9b781f66b9,-0x14711f8517a353af35,0x4de937080524a7cb2,-0x96e060929387e2e6,-0x8a22df16ac010c3,0x875efad99496363,-0x1f33792e0522ebd,0x33f4257f8a7838,0x3b84f787b6ea6,-0x244916f991ef4,0x47954a00a152,0xa0049fd65ab,-0x57c032c57ac,941707866111,37290293674,-81950961051,15038044485,1805398485,-848913777,73102228,11753129,-3296023,137069,55695,-14857,-549,491,-87,6,2],[0x140058994fb55c,-0x12b0b3cbfd660d,0x8a8df53e4f591,-0x27b5fd1796f02,0x691f3c5aeba9,-339718609170,-0x5b09f6a58aa,0x1e898850eca,-336218248955,5587685897,18423182391,1838890775,-1274153804,98579416,27161441,-6654582,207703,103475,-7174,112,291,-108,18,1,-2],[-84847,-9723,-1416,-36,-11]],1379282568882225391984023263219758691777845745621306888052277248,0x6f3df9216073909116166a28bce32239d2f2df11afd0⟩
set_option maxRecDepth 100000 in
def dtA_15 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[99853411317,10383047970,-2281388378,-402071007,96350013,2938326,-3258011,221735,81487]],⟨⟨1,0,0⟩,⟨-1,1024,-195⟩,⟨0,531,1024⟩⟩,7,202621*2^50,410051*2^50,1092,8,8⟩,.k 247),
(⟨pk2 290 67 [[94477757718,10656801885,-2006011480,-412199628,85017345,4372214,-3011914,146185,82595]],⟨⟨1,0,0⟩,⟨-1,1024,-195⟩,⟨0,550,1024⟩⟩,7,916949*2^48,939015*2^49,1097,8,7⟩,.k 239),
(⟨pk2 290 67 [[89605362033,10844760312,-1753630039,-416816145,74488148,5480616,-2759195,81319,82057]],⟨⟨1,0,0⟩,⟨-1,1024,-195⟩,⟨0,569,1024⟩⟩,7,518701*2^49,16537*2^55,1100,8,7⟩,.k 231),
(⟨pk2 290 67 [[85159241084,10961696687,-1522228357,-416928600,64746716,6314901,-2505130,25977,80153]],⟨⟨-1,0,0⟩,⟨1,-1024,-194⟩,⟨0,-589,1024⟩⟩,7,293895*2^50,298501*2^51,1104,7,7⟩,.k 223),
(⟨pk2 290 67 [[81082570477,11019941797,-1310133372,-413377739,55773074,6917533,-2253810,-20777,77116]],⟨⟨1,0,0⟩,⟨-1,1024,-194⟩,⟨0,608,1024⟩⟩,7,163657*2^51,672793*2^50,1108,7,7⟩,.k 214)]
set_option maxRecDepth 100000 in
def sA_17 : SU := ⟨⟨⟨pk2 290 67 [],2^67*pk2 290 67 [[0x79d8c8b648c1,-0x1bfecae1c999,0x4402f6ba01f,-181000089068,-108869691363,31260785217,-3840832501,-39374084,104851013,-7880100,-4637343,1709435,-236429,-16378,15053,-3340,279,52,-21,3],[2510038922,-1632443743,552684648,-111247066,8385372,2807349,-1233417,236785,-16513,-4005,1320,-94,-39,13,-1,-1],[39795,-43580,23946,-8347,1857,-176,-49,28,-6,1]],2^68*pk2 290 67 [[0x15c7cdc19dd0,-0x9be45cfc200,0x284946478d6,-399109055919,-2604982337,17630459720,-4775871984,609435534,11007453,-18499784,2004212,642165,-279429,39739,3990,-3207,727,-60,-13,6,-1],[873573716,-754365343,339139046,-96847063,16402629,-252887,-813039,278866,-48500,2330,1177,-337,23,10,-3],[21443,-27784,18236,-7779,2273,-410,9,23,-9,2]],2,0x268c1e28ba501da310,0x53f0b90d0f06e44644⟩,⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,710,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x12fc6e839a3144c9e7bffc,0x18cd74fcec5b40b8e732e,0x293b6527160aea03ac8d,-0x347c2520d3b02260dcb,-0x12baea10f04304daffb,0x15f0146e3a090660a2,0xc2d628e11f516f67c,-0x2a767301287254783,-0x7a353c7d6c82aa6,0x434c98879f7206b7,-0x14a94d3ed3405937,0x2c3e76c170d188e,0x154e0776038e5d,-0x1fe43a387b4874,0x736801b203f78,-0xaf9c1f7df4b2,-0x107de3d12cb3,0x8a273df4712,-0x13638660735,-34798919315,59982672535,25137723930,-3198715491,-154462404,7758098,8991735,-2707630,-143995,125423,729,-1654,428,-53],[0x3389ec9fdcbc44f07c,-0x1884e965378a706b29,0x5c5c97a8b163505b1,-0xaacf7df6e91c209d,-0xc4999827c152e30,0xa03bdcd5fadfb27,-0x2317748d56c3325,0x36dc2eafa35e9f,0x4808a4e0cc5ba,-0x25dc162afe660,0x3ee0a47afc82,0xd1c8442cce5,-0x5a6ea99f251,761526813300,97507285226,-106013002196,-79182476,3429178937,-419086253,-10406486,6698293,-249536,-26429,-9698,-7133,107,-25,-51,17],[0x1c06520e1f44f2,-0x1a3544fa75b362,0xc0ada1a99cc1a,-0x3616e97de744a,0x8828daa42b90,0x21a378e137f,-0x809fb92f5ec,0x28b6acdb532,-406848138920,-7224164723,20434802568,4451201041,-1507495574,3554755,44215291,-5118989,-597856,177386,894,-1922,418,-54,-1,3,-2],[-84847,-9723,-1416,-36,-11]],1065284120099652042509629442909797887152022773115318410489626624,0xa3e5b62e7b3c8bb112ce2392dbf3cc38c93e40c8ea90⟩
set_option maxRecDepth 100000 in
def dtA_16 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[77335290050,11030410464,-1115923317,-406888862,47544513,7324573,-2008541,-59730,73155]],⟨⟨1,0,0⟩,⟨-1,1024,-194⟩,⟨0,628,1024⟩⟩,7,182747*2^51,760303*2^50,1110,7,7⟩,.k 206),
(⟨pk2 290 67 [[73874326978,11000722264,-938134309,-398012989,40026735,7565645,-1771656,-91564,68456]],⟨⟨1,0,0⟩,⟨-1,1024,-193⟩,⟨0,648,1024⟩⟩,7,407739*2^50,857417*2^50,1113,7,7⟩,.k 198),
(⟨pk2 290 67 [[70664126971,10937113184,-775480747,-387210204,33185697,7665976,-1545072,-116882,63192]],⟨⟨1,0,0⟩,⟨-1,1024,-193⟩,⟨0,668,1024⟩⟩,7,454043*2^50,241569*2^52,1115,7,7⟩,.k 189),
(⟨pk2 290 67 [[67682253573,10845919635,-626884671,-374908900,26990585,7648224,-1330525,-136262,57542]],⟨⟨1,0,0⟩,⟨-1,1024,-193⟩,⟨0,689,1024⟩⟩,7,1011051*2^49,544619*2^51,1116,7,7⟩,.k 180),
(⟨pk2 290 67 [[64904363288,10731702650,-491284905,-361443750,21406853,7531699,-1129280,-150262,51667]],⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,710,1024⟩⟩,7,140977*2^52,307099*2^52,1118,7,7⟩,.k 172)]
set_option maxRecDepth 100000 in
def sA_18 : SU := ⟨⟨⟨pk2 290 67 [],2^68*pk2 290 67 [[0x46c5d97e9e20,-0x10890cecd1ff,0x261d416807e,-79147596107,-62878767045,16916029360,-2034857518,-8226639,51980129,-3410751,-2502646,867623,-109542,-11489,8035,-1678,128,28,-10,2],[1663417638,-1088742722,363491464,-70662773,4610122,1945887,-783542,142799,-8880,-2537,766,-47,-23,7,0,-1],[30275,-33115,17992,-6134,1310,-106,-40,20,-4,1]],2^69*pk2 290 67 [[0xe92d83a4ab8,-0x69c1e6423e6,0x1a9cb3ef479,-248929471453,-5231422122,11624907837,-2969923324,362574897,8081914,-10681426,983230,408944,-158196,19317,3215,-1931,402,-28,-9,3],[664934218,-578267747,257358010,-71673398,11499057,29567,-624685,199522,-32595,1183,850,-220,12,7,-2],[18646,-24208,15764,-6608,1874,-318,0,20,-7,1]],2,0x4244f84ecab27ccae7,0x8dc3169823c57bb23f⟩,⟨⟨1,0,0⟩,⟨-1,1024,-191⟩,⟨0,819,1024⟩⟩⟩,2^125*pk2 290 67 [[-0xdc41fb331fc8120b25297,0xe131c2283ccd7207bef0,0x1932ca850ed1e0048536,-0xc464811434561c6135,-0xb57bdf5f196d27147b,-0x59c05e78845cb3d7,0x84a9f34b01437331a,-0x1549dd5255dcc76da,-0x78dcac6e9960e05,0x3d1eb1f036a236ee,-0x1358188ab1fb008b,0x28a0d5b201c2f65,0x1ab642c061c8ea,-0x1f33a0d9869957,0x6dc48ba475119,-0xa5e488ae8c94,-0xe8262a84541,0x7f1425e4fbe,-0x1261a5572ac,22617552970,39390715285,32440744955,-3539994392,-504525728,66051578,18752211,-4152137,-207311,134493,4752,-2326,398,-42],[0x3c9a3d1d87c6ee3f1a,-0x1cd204657fb5dba640,0x6aedc1264ce634fa4,-0xbd652b504a627e29,-0xfeb6906b8a5c4ec,0xb79cf0493068c9e,-0x26ea523212c7f7c,0x3b85a61bf03c34,0x4de8e1b71f2d6,-0x28325f91ad3c3,0x41d178adaa27,0xd7e00eb7629,-0x5a39e0dbde2,693348506762,128636364594,-146099827689,-20723246051,3671473761,263601009,-43744366,-9330308,1886984,255527,-86269,-8546,2600,-118,-107,23,1],[0x2624fad22b7e85,-0x237b75933d5ffd,0x1017e3d3639039,-0x469e05704178f,0xa90df6357e11,0x57e16fc8968,-0xab62269aeba,0x33e00f2bde5,-455260645450,13383195079,26277786376,6886828029,-1701970595,-98836956,55530719,-2261072,-1418813,222155,11990,-3182,251,27,-11,1,-1],[-84847,-9723,-1416,-36,-11]],758557471876607202280557336093253295164848822124095990484959232,0xeec3cd8fe988df04f48583c02ac9372800a89a50db80⟩
set_option maxRecDepth 100000 in
def dtA_17 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[62304740834,10597452924,-367692497,-347072127,16399340,7332882,-942258,-159416,45717]],⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,731,1024⟩⟩,7,157447*2^52,694035*2^51,1119,7,6⟩,.k 163),
(⟨pk2 290 67 [[59870013444,10447137872,-255274936,-332063180,11936566,7067507,-770286,-164283,39836]],⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,753,1024⟩⟩,7,43819*2^54,770205*2^51,1120,7,6⟩,.k 154),
(⟨pk2 290 67 [[57587861474,10284106810,-153232526,-316643928,7985942,6749583,-613861,-165423,34148]],⟨⟨1,0,0⟩,⟨-1,1024,-191⟩,⟨0,774,1024⟩⟩,7,195521*2^52,854943*2^51,1120,7,6⟩,.k 145),
(⟨pk2 290 67 [[55436751943,10109306874,-60800722,-300950437,4513879,6390402,-473110,-163357,28753]],⟨⟨1,0,0⟩,⟨-1,1024,-191⟩,⟨0,797,1024⟩⟩,7,870525*2^50,949141*2^51,1121,7,6⟩,.k 136),
(⟨pk2 290 67 [[53407994376,9925306857,22681041,-285156060,1489460,6001328,-348049,-158631,23736]],⟨⟨1,0,0⟩,⟨-1,1024,-191⟩,⟨0,819,1024⟩⟩,7,969125*2^50,526643*2^52,1122,7,6⟩,.k 127)]
set_option maxRecDepth 100000 in
def sA_19 : SU := ⟨⟨⟨pk2 290 67 [],2^69*pk2 290 67 [[0x29e8fb558205,-0x9d80d78a9ae,0x15699b11d02,-34147347752,-35731314140,9271848961,-1142086273,8244943,27712284,-1961293,-1381984,478664,-58356,-7031,4517,-926,71,15,-6,1],[1140259954,-744515664,243295165,-45397083,2490992,1347313,-503306,87977,-4981,-1629,463,-25,-15,4,0,-1],[24115,-26131,13931,-4612,938,-62,-33,15,-3,1]],2^70*pk2 290 67 [[0xa1d3ba002f5,-0x49864ac31ac,0x11e05e12bd3,-157227233101,-5427987633,7700908746,-1890088833,227085824,5031165,-6523870,543235,268057,-97535,10831,2303,-1232,247,-16,-5,2],[532288137,-461657051,201706039,-54393109,8198065,182467,-487011,145910,-22556,586,627,-150,6,5,-1],[17268,-22262,14265,-5832,1593,-251,-7,18,-6,1]],761,0x7559e3735ecc89e1e4,0x10a9ef46c2b62df3211⟩,⟨⟨1,0,0⟩,⟨0,1024,-189⟩,⟨0,961,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x77727376f37f4960c7c63,0x3f0f2acba55e6c935edc,0x732950e4321b020aa59,0x213eb5b4a7939cc275,-0x2f1daf50c34a68a259,-0x3e31736d23d250cc9,0x25013ee123ea2e105,-0x9cd75d333ec5e375,0x1c160336110cd97e,0x386d6d0bd7c29ec8,-0x13b27a7181fca0dc,0x2a00770a42de5f7,0x1b8d58467b8612,-0x1ff11efcab6845,0x7075aa527f092,-0xb192ab877776,-0xc502c8d6d56,0x8018509f231,-0x13a4ca43cb6,142108953707,56649780535,42441641515,-3735752330,-924432433,95232982,31829862,-4639051,-379337,128877,9281,-2453,329,-37],[0x489be738c48dc247a0,-0x22535e5187ab6770fc,0x7ce2625508689ff9a,-0xd3a9c117a50dcd53,-0x141c727b648a0ffd,0xd358b6f909a4012,-0x2be8b3391593029,0x43433cf463e5dc,0x53f43a44e328f,-0x2cacdf97da08e,0x4ab0f7abce05,0xe915f435ad3,-0x61fa0830f83,743758205135,200191413094,-233441474192,-53381540108,2278527695,1195046745,-15144480,-31329402,2131029,818904,-121245,-15046,3945,65,-145,21,2],[0x35a30eb91c41ee,-0x3152254be7a94a,0x15f44dd72ad4e5,-0x5da38f4aa70b7,0xd3e94756f9b1,0xad0ffe69bbd,-0xe62e44fb35b,0x428ce31f59d,-509296548026,73410452778,38527439200,10174929925,-1923522387,-215711147,60986292,1619122,-2133420,229202,20614,-3609,15,88,-12,-1,-1],[-84847,-9723,-1416,-36,-11]],398159912335812047073108824601989141603745391781145343875350528,0x171bdf0a582f0c7fccf383d96f7ec753d7365c1b6be80⟩
set_option maxRecDepth 100000 in
def dtA_18 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[51498411128,9735242337,97860088,-269432598,-1118882,5592956,-238444,-151782,19162]],⟨⟨1,0,0⟩,⟨-1,1024,-190⟩,⟨0,842,1024⟩⟩,7,33887*2^55,146725*2^54,1125,7,6⟩,.k 118),
(⟨pk2 290 67 [[49686765766,9538397036,165314268,-253831104,-3342150,5172643,-143739,-143265,15066]],⟨⟨1,0,0⟩,⟨-1,1024,-190⟩,⟨0,865,1024⟩⟩,7,603519*2^51,651539*2^52,1127,6,6⟩,.k 109),
(⟨pk2 290 67 [[47974046434,9337841319,225612538,-238497375,-5210901,4749007,-63298,-133562,11472]],⟨⟨1,0,0⟩,⟨0,1024,-190⟩,⟨0,889,1024⟩⟩,7,330595*2^52,723457*2^52,1129,6,6⟩,.k 99),
(⟨pk2 290 67 [[46343239094,9132853872,279225587,-223466202,-6753838,4327700,3733,-123059,8379]],⟨⟨1,0,0⟩,⟨-1,1024,-189⟩,⟨0,912,1024⟩⟩,7,362919*2^52,803471*2^52,1131,6,6⟩,.k 90),
(⟨pk2 290 67 [[44783867102,8923615833,326576222,-208792932,-7998403,3914164,58284,-112119,5776]],⟨⟨1,0,0⟩,⟨0,1024,-189⟩,⟨0,937,1024⟩⟩,7,24847*2^56,55763*2^56,1133,6,6⟩,.k 81),
(⟨pk2 290 67 [[43282183972,8709365126,368002955,-194507321,-8970059,3512739,101368,-101046,3638]],⟨⟨1,0,0⟩,⟨0,1024,-189⟩,⟨0,961,1024⟩⟩,7,871123*2^51,495103*2^53,1133,6,6⟩,.k 71)]
set_option maxRecDepth 100000 in
def sA_20 : SU := ⟨⟨⟨2^20*pk2 290 67 [[5703977594,-82030,26351,-5152,360,50,-28,114,-34,-44,14,-3,0,-1,1],[-100966,12668,-827,-172,41,-4,0,0,0,1],[1]],2^70*pk2 290 67 [[0x16d0d4e9571a,-0x555636d40ca,777521555042,-16096986489,-18920166562,4872858354,-608128285,11395208,12243146,-2827687,302462,1192,-6636,1241,-93,-3,0,1],[-99403120,40638081,-8076373,605417,137846,-55198,9008,-483,-139,49,-6],[345,-187,46,-4,1,-1]],2^71*pk2 290 67 [[0x5f5f3ac0790,-0x2b0b827f46d,706306189235,-87854561123,-3552947814,4397703700,-1063697363,129448050,1198020,-4216508,970087,-107821,-1665,3192,-653,63,1,-1],[-50140205,31147194,-9658187,1665889,-57087,-57577,18887,-3001,122,72,-22,3],[264,-202,74,-15,2]],0x28b51c01f553b63a5f2,0x1538fd3550a8189bac3,5041005⟩,⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩⟩,2^125*pk2 290 67 [[-0x42386d28c73231b421564,-0x182d0c67bbe90fec,0x7c41f63ddd81e85,-0x184ad989245f215,0x1b1f8a6ba000d0,0x3cf2d8d1f1561,-0x21a4e41505c4c,0x8a3763ec2e721,-0x291529a71748b,-0x34dcc4a658a7c,0x112ed156af317,-0x3211b9ebb4b8,0x56eab153322,-0xcd16e3a1252,0xde6c6c6704e,0x62118699243,-0x4a48e85029a,0x14dce2bc209,-198873507581,176073729781,25286084327,54378040781,-3372743211,-1434837413,179523192,31329842,-5972890,230703,10700,3065,-3441,831,27,-47,3],[-0x1dc1b1d90179b0e6,0x3bba64056c26a53,-0x3e5dcf3d44459e,-0xd06a6d1af1729,0x30fdb49b52651,-0x54e7701aafbb,-0x4f8a7878936,-0x3b69c872cff,0x113d46132f2,0xa703e87d544,238309992711,-160464645808,-144163063147,39995406888,56274409258,-231974104209,-93127829894,794915848,2060756824,-117352366,-25146059,1362627,656332,-120748,74371,12250,-2318,-71,84,-10],[0x825624ddf34,875152921800,-0x4026270d967,0x21c47c9d04d,0x255273c75c1,-0x157c2338d76,369221301615,220196802964,106781906133,151948449371,28443440018,18355967651,-2295652405,-415588862,88511461,33953753,-5848918,3950,33248,1077,-6385,1315,35,-59,3,2],[-243095713092,329529313547,-216533530339,89004164634,-23976892693,3563633872,212007218,-313778826,93882534,-40170549,5711830,-1042124,201164,-8214,-8391,1776,-24,-19,-9,5],[425641,-617619,436941,-195008,58815,-11260,648,444,-185,77,-17,3,-1]],212824417125347329055094777273770543121210013401797008839147520,0x1dba7776756465e7083d9004d6c50db2c45d1b9817470⟩
set_option maxRecDepth 100000 in
def dtA_19 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[41799277396,8483940473,403516575,-180526816,-9686561,3125296,133950,-90054,1929]],⟨⟨1024,0,0⟩,⟨-503,1024,-188⟩,⟨-29,986,1024⟩⟩,6,959975*2^51,275963*2^54,1132,6,6⟩,.k 62),
(⟨pk2 290 67 [[37477652036,7662508787,401264990,-155361694,-9427625,2569723,145201,-74030,604]],⟨⟨1024,0,0⟩,⟨-500,1024,-188⟩,⟨-29,1012,1024⟩⟩,6014,525713*2^52,612753*2^53,1047,6,5⟩,.k 53),
(⟨pk2 290 67 [[34888549083,7176151483,406386923,-138752567,-9316571,1955242,163385,250697,-13266,-141374,5730,1236,-311,35,-1],[-44257130,8222730,-678487,-50602,25490,-4161,300,25,-11,2],[69,-22,3]],⟨⟨1024,0,0⟩,⟨-498,1013,-188⟩,⟨-29,1024,1024⟩⟩,48691904,151701*2^54,695841*2^53,1004,6,5⟩,.t 45 0 111),
(⟨pk2 290 67 [[6812553243,1938911109,294648447,16046159,1228800,143684,20202,-145,206]],⟨⟨0,0,1024⟩,⟨-187,-1024,0⟩,⟨1024,-130,0⟩⟩,279949*2^55,325695*2^54,4920,6,2,224⟩,.no),
(⟨pk2 290 67 [[6758721290,1918405412,290137630,15432199,1148930,134133,19048,-264,191]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,307695*2^55,42015*2^57,167647,5,2,216⟩,.no)]
set_option maxRecDepth 100000 in
def sA_21 : SU := ⟨⟨⟨2^32*pk2 290 67 [[15493658721,-140473,44901,-8703,595,153,-73,118,-37,-39,18,-2,-1,-2,2,1,-1],[-146773,19003,-1152,-247,57,-3,-2,-1,0,2],[0,0,-1]],2^71*pk2 290 67 [[0xbad910ae979,-0x2b4f0eeb053,393903033568,-7825979817,-9620479151,2464518861,-305810665,5429605,6204850,-1422380,150985,805,-3347,621,-46,-1,0,1],[-50183326,20529513,-4066438,302450,69923,-27778,4509,-238,-70,25,-3],[171,-93,23,-2,1]],2^72*pk2 290 67 [[0x31e3b2ef208,-0x16508df1728,364211893842,-44889994635,-1927251736,2271766401,-545174008,65714419,750924,-2169048,494247,-54323,-972,1634,-331,32,1],[-25856722,16015832,-4947191,848509,-27808,-29616,9630,-1519,59,37,-11,2],[134,-102,38,-8,1]],0x453938be934a80657c8,0x2d28a5185f10e091d1b,18230959664⟩,⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩⟩,2^125*pk2 290 67 [[-0x334888947e4febd772f92,-0xf3dd3093bca8f4d,0x4df2b79f3a99bc9,-0xf1b863bed76162,0x10861a9c4289df,0x44390a4ef4953,-0x20a79f537492f,0x34685a73a8446,-0x1063cabed8927,-0x1160126c9ed30,0x835b91a5c39e,-0xd9f71119883,-0x4b8c2a80aa0,-0xb33813ca0db,0xe0eaf6a4bc6,0x656bb736c7e,-0x4b89abed2c0,0x156420764a1,-184922427167,178247019232,25300199821,54381411950,-3371783287,-1434724886,179514981,31330909,-5972673,230701,10701,3065,-3441,831,27,-47,3],[-0xfecd05651467ebc,0x20fcbd7f067b61d,-0x1ff8b5bb123f52,-0x6e043e46967a3,0x19469d69155d4,-0x1259c6339959,-0xedc71ff0fae,-0x4feb8f3d76f,0x189788005b3,0xab3cd194219,303790443092,-157578060562,-151767967008,39779561175,56396463540,-231955880048,-93129828885,795362531,2060802606,-117350719,-25146135,1362727,656339,-120749,74371,12250,-2318,-71,84,-10],[-0x29efff425c4,0x3671f374ec0,-0x4856b4a4f88,0x229a169a084,0x2706a8c1a6e,-0x1630e08f4ea,357066967697,218223936996,106666055787,151944378204,28443010309,18355729491,-2295674887,-415583426,88511609,33953748,-5848923,3951,33248,1077,-6385,1315,35,-59,3,2],[-242990152591,329488533886,-216526888877,89004391796,-23976567077,3563363152,211970314,-313782816,93882371,-40170633,5711826,-1042124,201164,-8214,-8391,1776,-24,-19,-9,5],[425641,-617619,436941,-195008,58815,-11260,648,444,-185,77,-17,3,-1]],164818401534684994838362978087336816323978503832054487886856192,0x2296e946e1ac12ca680d56470548378f447084f6e17d0⟩
set_option maxRecDepth 100000 in
def dtA_20 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[6701249307,1897004669,285538140,14828216,1071867,125050,17963,-372,177]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,333479*2^55,347715*2^54,5041208,5,2,213⟩,.no),
(⟨pk2 290 67 [[6643293657,1875608128,280986338,14241402,998083,116477,16950,-469,165]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,360803*2^55,358845*2^54,144323584,5,2,212⟩,.no),
(⟨pk2 290 67 [[6582242205,1853480894,276372280,13666066,927116,108350,16001,-556,153]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,195183*2^56,740663*2^53,4067241984,5,2,211⟩,.no),
(⟨pk2 290 67 [[6458336811,1813868595,269216424,12984310,851345,99893,14961,-804,153,78,-3,1],[189337,29389,2741,141,56,3]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,422351*2^55,764371*2^53,430411*2^18,4,2,208⟩,.t 34 0 111),
(⟨pk2 290 67 [[7164668844,2006702805,296414047,13917826,878409,103463,15807,-785,150]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,498755*2^55,715551*2^54,333211136,8,2,254⟩,.no)]
set_option maxRecDepth 100000 in
def sA_22 : SU := ⟨⟨⟨2^46*pk2 290 67 [[20752220039,-148455,47223,-9070,587,168,-61,114,-51,-33,20,-3,-1,-2,3,1,-1],[-193472,25702,-1466,-327,82,-9,-1,-2,0,2],[-1,1,-1]],2^72*pk2 290 67 [[0x5fc74a59756,-0x16008b55a4e,199704835133,-3791141636,-4897234304,1247291123,-153826723,2568595,3146820,-715743,75378,504,-1687,311,-23,0,0,1],[-25492123,10415617,-2054461,151165,35665,-14035,2266,-118,-35,13,-1],[86,-47,12,-1,1]],2^72*pk2 290 67 [[0x3457edba916,-0x1730c5ddf9c,376357489259,-45931908344,-2096083329,2351847898,-559677137,66771285,919934,-2235314,504201,-54769,-1119,1674,-335,32,1],[-26869020,16571247,-5094305,867718,-26861,-30657,9869,-1544,58,38,-11,2],[138,-105,39,-8,1]],0x1b76da8eb7ec6,0x49ced1ba287a3935575,0x7dc162f5defde704e44⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x2341dcfe119b87287abba,-0xc06a23691a46ac9,0x3d34a71386a64ef,-0xbc16848d3b7afd,0xc2db865420a41,0x37b9c17db3340,-0x1448cce935f9f,0x25bc5daa42ab6,-0x10f84626d12b6,-0xacafd5eb631f,0x6ca579b8124e,-0x102ec0bd625f,-0x7d7ffc5452d,-0xa162192f2d7,0xe256645089f,0x6a726edf926,-0x4c9d4e5c141,0x16e5a570777,-151975377055,183366344048,25488868700,54393921107,-3370215293,-1434483633,179498019,31332901,-5972459,230687,10700,3065,-3441,831,27,-47,3],[-0xfac32fb597dcf33,0x214f72a9d879d0a,-0x1e6598c5f966b0,-0x6c6eb80a38aee,0x1b112bdd0f3e6,-0x2d972d6308ee,-0x67bc863b33c,-0x810cabfbd7a,0x1fb3cbb2978,0xb177b18e6d3,370480330555,-145413273838,-157143835781,40203779659,56616761827,-231933497455,-93131782534,796103878,2060896444,-117343319,-25146153,1362892,656343,-120749,74371,12250,-2318,-71,84,-10],[-0x96350790108,0x51877a986ec,-0x4e4ed88935e,0x2398a369774,0x297fa72cfd5,-0x15e5cd70ac8,361839450561,218597154615,106669866320,151948148018,28443788360,18355641512,-2295679292,-415574277,88511795,33953753,-5848926,3952,33248,1077,-6385,1315,35,-59,3,2],[-242898721079,329452425498,-216520874286,89004571667,-23976041450,3563417049,211981674,-313782608,93882507,-40170633,5711827,-1042124,201164,-8214,-8391,1776,-24,-19,-9,5],[425641,-617619,436941,-195008,58815,-11260,648,444,-185,77,-17,3,-1]],113312629745403299319160905988330743766648565166389886873239552,0x2b9ca4e7eab87947fb2baa23c943bb6771e0aa80f74f0⟩
set_option maxRecDepth 100000 in
def dtA_21 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[7108427972,1985285629,291764673,13310857,804811,95427,14912,-863,141]],⟨⟨1024,0,0⟩,⟨0,-187,-1024⟩,⟨0,1024,-130⟩⟩,556371*2^15,567085*2^55,739889*2^54,233,7,2⟩,.no),
(⟨pk2 290 67 [[7049034104,1963137127,287057764,12716932,734249,87850,14079,-933,132]],⟨⟨1024,0,0⟩,⟨0,-187,-1024⟩,⟨0,1024,-130⟩⟩,682033*2^20,316591*2^56,190893*2^56,230,7,2⟩,.no),
(⟨pk2 290 67 [[6989042850,1940974102,282398860,12140745,666934,80746,13308,-994,124]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,706983*2^55,788013*2^54,398747*2^26,6,2,228⟩,.no),
(⟨pk2 290 67 [[6875666483,1904197374,275679001,11495365,598380,73623,12495,-1139,127,45,-6],[164249,24196,1959,49,41]],⟨⟨0,0,-1024⟩,⟨187,-1024,0⟩,⟨-1024,-130,0⟩⟩,194263*2^57,813237*2^54,903589*2^30,6,2,226⟩,.t 24 1 111),
(⟨pk2 290 67 [[6940036829,1916641792,276125989,11157236,547348,68649,12055,-1104,112]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,552173*2^24,575601*2^55,907339*2^55,251,3,8⟩,.no)]
set_option maxRecDepth 100000 in
def sA_23 : SU := ⟨⟨⟨2^64*pk2 290 67 [[1967701611,-9399,2985,-568,35,4,0,17,-9,-6,3,-1],[-37367,5058,-274,-63,15,-1],[1]],2^72*pk2 290 67 [[0x6233638baef,-0x165bc5bda47,202487391033,-3664875467,-4986251524,1262474856,-154742076,2418094,3191524,-720291,75272,601,-1699,311,-23,0,0,1],[-26065223,10614687,-2083081,151201,36563,-14223,2280,-116,-36,13,-1],[92,-50,13,-1,1]],2^73*pk2 290 67 [[0x1b7681c7f8a,-828248083224,194476965754,-23497894823,-1137318636,1217449019,-287288291,33917244,548763,-1151737,257173,-27608,-635,857,-170,16],[-14050790,8616919,-2634137,445106,-12858,-15938,5073,-786,28,20,-6,1],[74,-56,21,-4,1]],0x44deaa398f18afa06,0x5f1a109491918e6a07d,0xd06433d23764b292803⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^125*pk2 290 67 [[-0x1308102f60421d6580267,-0x807bf95ff428fa5,0x28ce7e0ff00f7c4,-0x7c4056e021d4ed,0x7ba6883b18b31,0xc8053c4ec423,0x87fabd6f328,0x3a9a45d9490e9,-0x1e94fb6ef201d,-0x1421b76af74ea,0xbeaa6f5d6f27,-0x23069aca81f7,-0xa51c2611b32,-0x89e870a8eac,0xe20df914084,0x711bc3fbfa5,-0x4d4542cbd40,0x1a00ab8fdf9,-90213242536,192458684327,25801561825,54408997270,-3368266230,-1434118019,179458061,31336059,-5972230,230654,10699,3065,-3441,831,27,-47,3],[-0x1feca55c444fd4ec,0x4524683837023a3,-0x3bfcfd6419f9f6,-0xdaf9e2349c8dd,0x35e1970882960,-0x4d5feb47c3d4,-0x5f5baccd311,-0x96c9d5dc3e0,0x2680bf71f25,0xb8ee3a04305,583628567515,-100492589809,-158019863093,40821042231,56829173708,-231911641753,-93133452715,797082327,2061027545,-117334198,-25146357,1363090,656347,-120749,74371,12250,-2318,-71,84,-10],[0x15f164bd916e,-0x383f8c02b46,-0x3d773fcd578,0x24bad733aa0,0x2d02d00a49a,-0x150d585fb08,369636530858,219084227085,106700834611,151947461506,28445415758,18355594027,-2295690930,-415565411,88511888,33953724,-5848935,3959,33248,1077,-6385,1315,35,-59,3,2],[-242991801535,329490867609,-216528994137,89005727155,-23975011643,3563422447,212007526,-313783352,93882452,-40170550,5711821,-1042124,201164,-8214,-8391,1776,-24,-19,-9,5],[426213,-617929,437020,-195015,58821,-11260,648,444,-185,77,-17,3,-1]],61165019159096247149236890589293711730766749059502049228488704,0x36e07e4088eb33de1385f2be289a92972e962f3916770⟩
set_option maxRecDepth 100000 in
def dtA_22 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[6889963407,1897546127,272023832,10640759,488771,62814,11456,-1147,107]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,899959*2^29,604641*2^55,1030199*2^55,231,3,7⟩,.no),
(⟨pk2 290 67 [[6840847933,1878837607,268018428,10141041,432907,57359,10904,-1185,102]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,133627*2^37,158475*2^57,287569*2^57,228,3,7⟩,.no),
(⟨pk2 290 67 [[6731529715,1843782777,261738581,9572308,376435,51859,10292,-1269,111,27,-6],[126314,17792,1255,-2,26],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,605617*2^40,664575*2^55,321087*2^57,225,3,6⟩,.t 16 12 111),
(⟨pk2 290 67 [[6958299259,1900601343,268490047,9475853,338761,49015,10235,-1285,98]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,964525*2^35,348367*2^56,176455*2^58,257,3,6⟩,.no),
(⟨pk2 290 67 [[6933390849,1888515116,265451214,9024985,288172,44442,9816,-1315,95]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,862721*2^41,730449*2^55,387887*2^57,237,4,6⟩,.no)]
set_option maxRecDepth 100000 in
def sA_24 : SU := ⟨⟨⟨2^28*pk2 290 67 [[0x1b993fe00a9990dd92ba,-436762153971,0xcc4ccef0b61,0x1fb1e9aa2bf,-0xc2718369289,0x3ab03c71c2a,-0x297f3940066,0x6b49831f373,-0x8689720228c,0xdf26315bea4,0xd446850945e,-0x142c7c1764b,-0x1197b4552acf,-0x889cd9512a1,0xf5c5cce3ad0,0x7d8cc18c3bc,-0x53a23a4188a,0x1e22589fbce,-54949476648,213042325482,27872007098,58498666648,-3633105361,-1543230755,193174581],[0x4928155175e,0x795021cde5c,-0x58fed22ddc1,-0x61302248b81,-530814157615,-0x1174eab5b55d,0x95eea01950d,-0x102ad84204e1,0x365de2e372a,0xcc488a7007d,747139398063,-77183864657,-171862909005,44015593652,61229277397,-249370729568,-100102988821,884671203,2220082086,-126278315,-27067676,1470253,706336,-129948,79973],[0x958054f4cd8,122443429581,-0x49e87bbc700,0x28a8ac214ea,0x33a9adabc62,-0x16248398521,404293685962,235963045288,114672419935,163362122638,30553912423,19726211833,-2473613946,-447143967,95276719,36509661,-6297205,4156,35849,1160,-6866,1415,38,-63,3]],2^73*pk2 290 67 [[0x31e8867607c,-776702962414,102176503771,-1788982185,-2523600910,636380715,-77676877,1157243,1610934,-361639,37575,340,-854,156,-12],[-13017194,5314805,-1041964,75413,18338,-7114,1139,-58,-18,6,-1],[45,-25,6,-1]],2^74*pk2 290 67 [[974680275907,-425075983255,99419248710,-11930752791,-600080789,623104805,-146203577,17137946,305510,-587580,130300,-13871,-345,436,-86,8],[-7124083,4366775,-1332579,224517,-6305,-8081,2561,-395,14,10,-3],[37,-28,10,-2]],0x23bdf1755ed77a0000000,0x2d6e8a19b8eafb29c63800,0x4664ca317ec8cfcd714c00⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 67 [[-0x20106442a91239a6586061dc,-0x17a1076ab799aa,0x2f7897e03e70e5e,0x75d586362bd76f,-0x2d2e4811a5f7d26,0xda30667be6d814,-0x9a4685c68240f6,0x18eddfe36723eb2,-0x1f42cca436a497f,0x33d9d14897dc137,0x315301220049cf8,-0x4b004773767428,-0x4167a93bfa041f5,-0x1fbe46ad3006b8c,0x391b8d8daf9d385,0x1d2c36533ec6c0e,-0x136edf09845499c,0x700808d0459ddd,-0x2f908c74e0c1a,0xb8693072fe4b1,0x18204ea77d1a3,0x32a3085cf015f,-0x325144aa2a9f,-0x155f90707515,0x2ace7ca40e2,513605602439,-97872676736,3776826535,175436829,50218413,-56381630,13615617,442369,-770053,49152],[0x10ffa63bc292058,0x1c30307f5e783bb,-0x14adce74364ce02,-0x1695231e76e695c,-0x1cb79f352379af,-0x40e65453c4c2f8b,0x22d691fd838dac5,-0x3c1b33f229e7746,0xca1f43cbe2474f,0x2f779a05c2fa0c2,0x286ba9e5145923,-0x42cf95f12bec2,-0x94c4059da2834,0x2619a6a7e6714,0x35001f91e84e3,-0xd7db650fb672b,-0x56a65b6bcf92a,0xc409fdb26c1,0x1ebf5ba3bc25,-0x1bfb916ba24,-412184318708,22388891161,10756024755,-1978829971,1217816643,200544946,-38003534,-1164095,1376241,-163841,-1],[0x22bcf148e4082a1,0x69fce51c5344c,-0x112c5af7fe6210b,0x9728dfbd9070ae,0xc011ce8ce5bd0d,-0x525222b923ebb4,0x15df59a1857f81,0xcc4050724d243,0x6342e0164ade3,0x8d684984d97f3,0x1a729ae1413d1,0x11133ca369bf6,-0x224242fd4ceb,-0x6315c434135,0x151ce5950c9,555966083083,-95893307139,63293677,545901006,17657294,-104560507,21550019,572474,-966630,49243,32784],[-0xe236a7a896d02,0x132d341a3a8a88,-0xc9a6c1bdffb93,0x52e4b3e93126c,-0x1653d46cd0e31,0x3519e0cace47,0x328cbd54121,-0x4acfe70e382,0x16621ab9d2b,-658166082583,93578641157,-17075922060,3295764283,-134550212,-137477539,29095079,-393256,-311272,-147455,81920],[6983073792,-10124148736,7160135680,-3195125760,963723264,-184483840,10616832,7274496,-3031040,1261568,-278528,49152,-16384]],25762454721365632736360541087890841084016135075130992444309504,0x426ef7191ea4807aecb59ba45e42c981f125de007c4e0⟩
set_option maxRecDepth 100000 in
def dtA_23 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[6239243541,1694946454,237114605,7770723,218388,36466,8525,-1251,94,18,-4],[91910,12501,779,-22,17]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,564187*2^47,389541*2^56,213395*2^58,212,10,5⟩,.t 10 21 111),
(⟨pk2 290 67 [[5082720099,1377605864,191942844,6088472,150053,27345,6751,-1002,68]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,874787*2^44,911973*2^55,923519*2^56,184,3,4⟩,.no),
(⟨pk2 290 67 [[4850987759,1312216628,182192412,5614931,120979,24270,6296,-990,66,9,-2],[45080,5995,343,-17,8]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,495691*2^49,956103*2^55,122947*2^59,168,10,4⟩,.t 7 25 111),
(⟨pk2 290 67 [[3487779325,941984214,130430714,3927821,74827,16468,4450,-704,44]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,594853*2^49,559595*2^56,1047539*2^56,125,5,3⟩,.no),
(⟨pk2 290 67 [[3088115295,833165128,115162224,3418005,59941,14100,3899,-638,44,6,-1],[29751,3913,213,-13,5,-1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,266209*2^53,302723*2^57,549115*2^57,107,13,3⟩,.t 5 28 111)]
set_option maxRecDepth 100000 in
def sA_25 : SU := ⟨⟨⟨2^34*pk2 290 67 [[0x178b5636356e3f79b71e,-0x6b9d6d56850,-0x60477db45a4,646292620263,0xb357a75a0ec,0x6fc8ab62e75,842957603733,-0x31444d6d8e9,0x633ae91ec10,-0x15ae31b65d5,0x1abc7b1f0c7,860367801046,0xddd02f3e010,-0xebd4c89ca27,0xdd80d6e2f77,0x67a56fa8629,-0x4748aab51e8,0x1976470d2b4,-55930398002,174510591022,21241428251,47865078974,-3540925034,-1336161083,169982725],[-0xf1342e7f809,-0x8751c8c03a1,-0x26fdae98b94,0x112ec0c2e25,0x9133017cb35,-0xe05e6652db0,0x957335a8bf2,-0xe6af8a2804c,0x31b677d884d,0xaa4b9eb645c,473637915972,-102033832800,-149775782340,37313711525,50524988068,-206875884898,-80917889595,1881460669,2000842580,-109285094,-23507147,1417626,610622,-112137,66294],[0x5c06a0f31ce,547805428824,-0x3fb95eaeb2b,0x21793c1e952,0x2a8601a84c7,-0x12e3a74d357,341266573851,193733514582,92557593806,133881651543,23775560810,15829406888,-2269309305,-383396696,83151873,30179748,-5557274,-1122,33859,1013,-5709,1222,29,-54,3]],2^76*pk2 290 67 [[421175333375,-98215328213,12767406225,-223233289,-317820183,79901602,-9735034,141136,202429,-45316,4694,45,-108,21,-3,-1],[-1646043,666939,-130863,9422,2307,-891,142,-6,-3],[5,-3,1]],2^74*pk2 290 67 [[990624745291,-431768472655,100675233775,-12038737966,-618957641,631578030,-147706572,17241908,323966,-594457,131305,-13912,-360,440,-87,8],[-7236247,4425159,-1348039,226475,-6195,-8189,2585,-397,14,10,-3],[37,-28,10,-2]],0xb9653ae0212d6c00000000,0x1898260fb1e6f421131bc00,0x803321b4e6138e55ece000⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 67 [[-0x669ada6ec2c651f242556b7,-0x1d4fb1f30c80e57,-0x1a3949e93703e59,0x28fc544741fe99,0x30d90d9ef55d1aa,0x1e7261d4e034b6f,0x35751d6249022f,-0xd6b3d3d21e6061,0x1b070b3f011e18f,-0x5e7b7cf48916f8,0x7483edf895fb66,0x368fc35a6f0aef,0x3c6a6d5bb6cfa5d,-0x403bdc868881f2b,0x3c54d0d6e6302fa,0x1c3af7b07d05e39,-0x136a6d757f99423,0x6ef659afe3c6ef,-0x38c028e029b88,0xb111defeb3017,0x158d8d3aaa5dd,0x3091289b3c61e,-0x397c538a0a99,-0x15b12d3e7d42,0x2c275b6a160,521452806590,-99323336789,3697371509,182388098,50178667,-56608050,13636940,441935,-770869,49169,14,-1],[-0x41b27b40cdea012,-0x24db748ba95fd7e,-0xa9ebb4b805a874,0x4ae18f93de2946,0x278c583a8d8b9a9,-0x3d1c9dfc75c9174,0x28b4bdb175485f0,-0x3ed514b7f2b6665,0xd8a55b30ae5bac,0x2e623af1806f882,0x1e0957887f9af1,-0x6787b943f6e1c,-0x97f8e61f5d317,0x25dc655820d4b,0x334414d429487,-0xd1e8e4f361ce3,-0x521ac46d558d6,0x1e8b7aa3d60a,0x207ba370fb9c,-0x1c63241bde1,-419606745011,25304884173,10899704737,-2001666933,1183366936,192276648,-39370697,-1218021,1374693,-164040,-98,6],[0x1910b6877e99080,0x22bd6cc87466ba,-0x115b4e8311323fd,0x91e053abbebcc9,0xb950b5b8aa7bbb,-0x52518d99090a0f,0x15a45731682bf9,0xc4931b87af946,0x5dea3aeb8fb60,0x87d854a116cdf,0x181fcdad70fb6,0x100fc18a9c006,-0x24d7678caeb6,-0x6396c407d01,0x15995b98b1e,538713849915,-99198335096,-20030224,604396289,18078165,-101905572,21815433,522494,-965842,54154,33651,28],[-0xe22ebd6ffcfb7,0x132cfb76c06753,-0xc9a605b7093ee,0x52e48f4fa86b6,-0x1653fe3a8d263,0x351a55a9831d,0x328ac8f2ed6,-0x4ad2a729f51,0x166081bf28b,-658658694862,93415357700,-17151060019,3290695586,-133533872,-137479488,28970458,-396244,-310242,-147383,81891,19],[6983073792,-10124148736,7160135680,-3195125760,963723264,-184483840,10616832,7274496,-3031040,1261568,-278528,49152,-16384]],5152490952259552865095886053262931095300859987572472695226368,0x64fc93eaea93d05079e185aed4463349786b1eb33dde0⟩
set_option maxRecDepth 100000 in
def dtA_24 : List (SF6 × Ev) := [
(⟨pk2 290 67 [[3466603939,934837428,129142326,3818344,66317,15820,4385,-701,43]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,585603*2^52,372181*2^57,18021*2^62,126,16,5⟩,.no),
(⟨pk2 290 67 [[3082085259,831693371,115151008,3483143,71614,15255,3988,-629,45,5,-2,0,1],[29606,3890,213,-12,5]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,266229*2^56,478839*2^57,623923*2^57,108,40,7⟩,.t 3 31 111),
(⟨pk2 290 67 [[3278919161,888649014,124278081,4113518,130487,21287,4685,-620,47,3,-1],[14893,2003,122,-4,3]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,152019*2^57,56189*2^61,696645*2^57,127,37,11⟩,.t 2 33 111),
(⟨pk2 290 67 [[1750018368,479099519,68488622,2688152,136507,18043,3146,-258,30]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,935437*2^56,100627*2^61,828419*2^57,67,18,7⟩,.no),
(⟨pk2 290 67 [[1563249608,431664631,62971829,2835106,185165,23130,3557,-164,35,5],[15264,2190,171,4,4]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,671739*2^58,133607*2^61,57811*2^61,59,26,8⟩,.t 1 34 111)]
set_option maxRecDepth 100000 in
def fA_26 : Sf := ⟨⟨pk2 290 67 [[0x1000000002e88680fe0b741072524,0x67e4e82496db0ad77c59,0x62e6c48ebd84c3fd6341,-0xa0525078d8ca650f3f5b,0x4d82268c63eca6be1c4c,-0x65bc50738a84cc8a8207,-0x1be691c0496dd6c154f2,0x923b412145e5c7f5b286,-0xb4e85b2eca8dbd02306b,0xb55de34e91d01dc9a889,-0x4bf7112411f353294b2f,0x8a7721ee673513c19a71,0x4e6706b46a2a8c7386d4,-0x8fac2c4c1d3a4848235a,0x8fc55aa9ac562ee37cac,0x3fa16975018a6c5b69c5,-0x31123c5bf22617e779c7,0x10fb1c190ea283c67672,-0xa09841cc88a2bff8cc,0x1aa6d5fbd20b6d4e355,0x305a50ffd14ad1cb4d,0x74ed40d3e0ae7f7b82,-0x9ebf5243389780a9b,-0x37159b0baf844ed03,0x6fca4369caee5237],[0x6121c3b2e67f66bf55d3,0x455d86462862fd0bc903,-0xcebe0c71d3efa6ed164,-0x6d868d3d91361b1b85a8,-0x1ec38dd4b57a07cf47f2,-0x5f2c2a6b193bf4eefe41,0x3151cb67921b58eb3feb,-0x9120d841362490454cd0,0x20a370002dab917be23a,0x6e1cf4cde5ab0de72a4e,0x334cc2dd29174fc3f2d,-0x13d8a253561970f7f98,-0x177546c1b223009c7db,0x5e9324d96e0089eaad,0x7c73f370923d3ff208,-0x1ffc9fae8bcc9ccbba2,-0xc39a9490618c0ebaa8,0x72b961a5e3f96cff3,0x55416b30c4986f50b,-0x44d506bdd18c7c91,-0xefc6dcc13af842b,0x110d47a672a8ce4,0x68b33bb9758162,-0x127f567a301f9f,0xac4cf8edd5278],[0x33d4f30981f6acafcc3d,0x5b315e48302fef7dd04,-0x2a0301edd1647a016270,0x16fcb56e34edb9f86781,0x1c30fcb55e0c53f79a64,-0xcc8ef3189d9e929533c,0x358dfc7b8cff7ece29c,0x1dae4c65e724e75d5b0,0xdf69acde4575996112,0x14799ba236a42db0529,0x3762687538a3dfdb60,0x25f665470998623dbd,-0x61a59ac0f64ef42ba,-0xfbfc5e160a1ee3d7,0x36674219e7ee0ca4,0x12fe721599705738,-0x3b595b0726132e2,-0x174496ac09649,0x5ec36e5d30e1b,0x280f78a14f2a,-0xed17f1875732,0x343364de10b2,0x133040065aa,-0x278808300e9,168016677940]],pk2 290 67 [[0x5d7e3137c5c2eef99568eb85ab9fc,-0x1721f73d6f638176aaf391572cb9d,0x2f0a4d1a47eb970f64bf6c786fd3,-0xdeb4422bebd4b29cca7d8e3106,-0x130ca1406bfe18ff8fc3c4e1c03,0x4c21a11c873a1a51287cda5b73,-0x94fda46c3b3d39bc3569ccbbe,0x21c2ada3e2f25ebe540c089a,0x316592982f7dc136d80557a8,-0xb152a5a924cfd888fee8aea,0x1251f5786593106d51fd845,0x28fb57306a453ab89a6ec,-0x6d2c6b50863b360cec473,0x177cd02ae979baee2c687,-0x58afa46fa4a702a427e0,-0x2429277801b09947f724,0xda4b4775d4fc1859702,-0x49023c3315c704a3f33,0xcd1451749cd64e9c2,-0x85b00c205612ad611c,-0x148fdd00624205e5f6,-0x24b5f053315d942f41,0x12dd630f976ccc897,0xe3d06545f830473f,-0x155cb5def8c7f940],[-0x19686cbae21b4a466680d2077,0xa25b1763778e0b36e228af40,-0x201252d0c9dd2ec3f55c323e,0x24a55673462d9320c459ebd,0x8ff0b98e5b2a345f4a1e68,-0x37b9f465e16c2acdc2a6ce,0x8d8c219b34dbd0b8df845,-0x36022d62361176f4dc02,-0x37b053138193e153b42f,-0x20b93ed33028b549b890,-0x2803da601732420166f,0xfcfdff6ae34183a23,0x6d11ae8f69d54249be,-0x173fd1ffcfd3ed2d9e,-0x25d60dbe69d3b9ffbd,0x9793f48b0bbf016406,0x4169c561ca3e73e6d0,0x1aa21d229ef69c110,-0x12ce7833a399ebcc6,0x8c773703b7ea669,0x3737d2c93589eae,-0x9f5132fba25de,-0x198579202a2086,0x41a61217971ca,-0x329ddfa1a6580],[0x41ae475d5e61a958cc72,-0x329b5d474ba166d50c97,0x1c514bca28c2a2a04de9,-0x6660562083de4bf3dad,-0x8b2ff65849110b91738,0x36604f19d27277662bf,-0xe4be1f81f9ca5c51ea,-0x9431439f9470874bcf,-0x4b0b9190807f82da35,-0x6679034ed6cd484e74,-0x15b5ed8d0b88ac6a29,-0xced1957f587920966,0x11f20ce2a87f4741a,0x470a28c622985943,-0xb914d3b4ed21ae6,-0x5dd1797850308d3,0xc8518ab153a25d,0x1f878c687361f,-0x8aeacf1836a6,-0x14ff298aee24,0x4416dfede86c,-0xc8190f65b09,-626204569414,731804112698,-24511355236]],pk2 290 67 [[0x39aada8b4d7784e6b629a502375ce,-0x1940991272bcdbf7d16fc2ec11893,0x5dff658d447ed8e612bd079dea49,-0xb3e15c37c3d7c55977c23ca653b,-0x94e3d834f876456ee4ec4467b2,0x971195b505cede5399df6f20da,-0x234f1454b64f80344a5a979bc6,0x41ddc346618c6055c671856ed,0x140bce8c93bf1da7ea6cb79b,-0x2463c4dfb2e14ef7543752b3,0x807824e7ae90b496d732131,-0xd98a99c5a1d0b050644002,-0x5b261bdac767fd565cd4d,0x6e6f190d3e1982b758006,-0x15edaa32b6c500bb4be5d,0x1e8b3f7fac321e347e6c,0x4ef9cd3aa7467513c0,-0x23632cdb1844da0d1c,-0x12ddf6d907da97150,-0x398b455d7424e56c4,-0xae1ee9bc480c0417,-0xf9563446f159e253,-0x54342cfa9e600ac,0x4244b3d21f5cc22,-0x594466ec3322c3],[-0x1bbc6aebe07ed560390322f4a,0x10eea902ab00ac2b888607914,-0x5287168eb2d57079e44aa49e,0xdd9ea9061cf86d849108dfa,-0x606eb9a247bbb6c250dcd2,-0x8061321191a30459a9945c,0x287abff9b6ccdc572c8d7b,-0x633e5a9c359aea58974b2,0x36cf9a874adecc09f457,0x268ef3851d5e9666a1a4,-0xc0daaa79bd92446116c,0x12537a9fc8ee1ab595,0x78f766ec1da8c914e,-0x28c1b5b689734562,-0xf277f71527859166,0x3c167574388655f7a,0x1d0e4db868cbddb63,0x261c8c5905c4358a,-0x34c8647e0873339,0x39fee23b94644c,0x13fcd4ce1c4b62,0x178a9cb28cfb6,-0x6759a4b50fa6,0x16b1de84a49f,-0x13b5c047afaa],[0x938ccc1ae1b0c07f8cc0,-0x705f7abc378e415ecac2,0x28ac50a6c4784c6b4d9e,-0x815bd8594587dfd9323,-0x2f5e25d473f34ad332,0x16b32be21706f54137,-0x50a46323441ad811c,-0x3d7d0e48297e3a8ea,-0x217b86fe9d03f6639,-0x2b101d7e7fea7f32e,-0xaf2fc8ccaddbc62c,-0x5f0404986f3e8a51,0x1c314943b5bf9ce,0x15e8cc5687fc1ea,-0x35abf2a6b408fc,-0x264f826fd1878f,0x2e57281ead5cb,-0x1bd21c33be0,0x196ef3acdda,-601968772828,0x1a7a79cbad8,-259687609102,-18814229390,16396540731,26254601]],0x1a44ef3913e70d9dc8f70,0x1162ae473a1ed1447b60c,0x33681a19265896f6b483⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def dtA_25 : List SF6 := [
⟨pk2 290 67 [[1775041691,504984532,78343514,4887535,474062,61131,8721,474,113]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,189847*2^60,201479*2^61,65639*2^61,74,27,13⟩,
⟨pk2 290 67 [[1654306776,478525647,77162621,5687677,646544,87930,12590,1055,210,39,4,1],[16484,2820,351,38,9,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,76109*2^63,308247*2^61,161105*2^60,66,39,17⟩]
set_option maxRecDepth 100000 in
def eA : St := fA_26.out
set_option maxRecDepth 100000 in
def cfgB : Cfg := ⟨290,41,7,266,112,34,34,16,2,8,2⟩
set_option maxRecDepth 100000 in
def bxB : Bx := ⟨37846651801859111879607310157348864,560768060722668078246004575436800,155768905756044832802194063360⟩
set_option maxRecDepth 100000 in
def ggB : Crv := ⟨30894166308282224389756453158859571,1,[0x3b8b9df0e8ecb2000000000000000,0x11bce0235d2c93000000000000000,0x145845e5a4d2ee00000000000000,-0x2d762e3bcf8266000000000000,0x21652ae5f6d88600000000000,-0x31938b343cb4880000000000,0x715681a3033030000000000,-0x12fc9d6c62dc83000000000,0x35fafa165b907800000000,-0x9c01ab1a29cf780000000,0x1615bb7e3d63250000000]⟩
set_option maxRecDepth 100000 in
def stB_0 : St := ⟨2^112*pk2 290 41 [[1]],2^72*pk2 290 41 [[0x749fbe76c8b,118747255800]],pk2 290 41 [[0x558d07a06ffd30ca79f40901a5428,0x247078a87e9b53ce3114922ea31d,0x3ad6b81568c19eec1e2f18728e,-0xbde37779b0681eaeefba294,0xb5f4ca24458a32a80d6af,-0x11e3593342590fd0ddb8,0x42b4d7b6a0e13a407a,0x7aef6ea941ab458c,0xedb63e2c56e87ca,0x4af810d77adc39,0x147a6e27b8a23],[0x1f75104d551d6900000000000]],0,0,16777216⟩
set_option maxRecDepth 100000 in
def sB_0 : SU := ⟨⟨stB_0,idF⟩,0,0,0⟩
set_option maxRecDepth 100000 in
def sB_1 : SU := ⟨⟨⟨2^42*pk2 290 41 [[0x2598d96827cc015dc26,0xb1e7e492c4d055731,0xf6414fb4b523d98,0x19f3d4a8e72d3b,-0x6543d3129d3b,-0x1462c336e32,0x9f7a88ee4cf,-0xea15ce4c33,-0x3db733d461d,-148675020352,-800373795,10876267,89077,1163,6109,-505,-1211],[0x42eea537e5c0c,-0x32a191ebf8e,166900388270,-2699204758,28847009,-750603,2308745,-276375,-879283,-5838,103],[42419466,-1165228,27938,-672,14]],2^40*pk2 290 41 [[0x32a0d0a1bb1b2100d83,0x95c9169e35391a1aa,-0x1f4a790422de5688,-0x1f07e5fee24aad,0x7e173bbbf7ae,0x3b17e693241,-0x16e4e1bb96c9,0x23828c22a21,0x8d553ec70f1,289991326976,1551921906,-15432234,-177214,-1374,-6791,529,1349],[0x3bd9ddf7c4815,-0x12702742edce,157809290479,-2060063263,42675618,-336390,-1663153,193018,639586,7090,-96,-2],[-75834020,2149159,-53754,1328,-29,1]],2^38*pk2 290 41 [[0x1478ec9eeb7e23be4384,0x8f0155fb3a50c41a3c,0xe3a4f5204bf88989,-0x3796b53fdfa359,0x28307d7e14e7,0x150fd1d20fc,-0x814fb66002b,877342025814,0x31d5c58c394,96355490277,856114729,3156682,-24395,-51,2374,-201,-470],[0x6fb75cf02fcd230,0x2162b9f3fd093,-0x9b22e3eecdc,173179976382,-2677658426,50964592,-58100349,7209747,21857997,26370,-437,7],[5327763,-248710,5857,-126,3]],839038059731,0x2ac024867f2,0xb9f3da670c9⟩,⟨⟨-237,-730,1024⟩,⟨-277,-1024,-266⟩,⟨1024,-234,9⟩⟩⟩,2^125*pk2 290 41 [[0x39799601143b5ad704cd,0x796113de8530b22ad0,-0x772a7a10844e0719,0x18a385feac97b7b,-0x99160b16ec1a3,0x1666f52966ae,0x6c9bcd2af75e,-0xbfd87cde3c9,-0x29e5505de8a0,-770273486662,10114382498,38964463,-774566,14849,111479,-10996,-21959,-689,-4],[0x2daa6581461aa0,-0xfaa11dff3ec8,0x51f0d8b96ca,-114467810893,2178335061,-41867067,13161532,-1821207,-4684038,90546,-703,9],[-218900124,7961876,-258928,7395,-190,5,-1]],11640443840726427491197543919502097055773130482283710664146944,0x6d4042a7bb7eff148519759e1556c8280f0⟩
set_option maxRecDepth 100000 in
def dtB_0 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[1944087231,-5328849,192927,-3073,34]],⟨⟨-1024,-1024,-88⟩,⟨467,-805,-115⟩,⟨14,-85,1024⟩⟩,240037888,171996160,16190752,107,21,62⟩,.no),
(⟨pk2 290 41 [[1699945188,-13669278,178232,-3429,52,-1]],⟨⟨-1024,-1024,-127⟩,⟨479,-780,-164⟩,⟨22,-119,1024⟩⟩,62949*2^15,830161920,138545152,69,17,31⟩,.no),
(⟨pk2 290 41 [[1576189190,-19180226,277161,-4335,73,-1]],⟨⟨-1024,-1024,-168⟩,⟨497,-748,-208⟩,⟨28,-148,1024⟩⟩,285951*2^15,3747717120,714428416,59,20,26⟩,.no),
(⟨pk2 290 41 [[1504514025,-20931395,378049,-6193,104,-2]],⟨⟨-1024,-1024,-188⟩,⟨509,-727,-228⟩,⟨32,-159,1024⟩⟩,475595*2^16,11440930816,2298560512,46,21,22⟩,.no),
(⟨pk2 290 41 [[1519488000,-21581923,483708,-8500,150,-4,8,-1,-3]],⟨⟨-237,-730,1024⟩,⟨-277,-1024,-266⟩,⟨1024,-234,9⟩⟩,1038273*2^19,896083*2^21,932089*2^22,27,28,75⟩,.no)]
set_option maxRecDepth 100000 in
def sB_2 : SU := ⟨⟨⟨2^52*pk2 290 41 [[0xa2faeaa4f2accd74,0x306c0e1484ab33c,-0xd4dd078e412d9,-0x2c2a0c2e8f1b,13123848599,45239858761,-3903211275,-1681703231,3023998592,77043612,588382,-26091,-2344,7,3],[0x20ff6454f4e,-8692583967,236918201,4953563,-121595,2737,54,74,-125,-6],[42825,-1294,68,-1]],2^51*pk2 290 41 [[0x81752600aac716f,-0x28b9f9e93a5aa8,-0x25593c5ac79ff,0xf3bfc087481,746374629820,-9421286668,-1789721387,-320570085,657857257,-5131755,-1524683,7619,1873,7,-3,-1,1],[404459000160,-3347833799,281361463,-4792987,-11536,-3434,408,94,-186],[-59315,2108,-100,2]],2^50*pk2 290 41 [[0x11af824257c9edbcd,0x7e95c00070f5e3d,0x5c3cd5b87bcaf,-0x217a215ba25d,35422077616,16873987499,-2671723849,-977501093,1752462628,49809691,148239,-3477,-5,2],[0x5ff4379591cf,208058794223,-13666585471,146826772,-1507460,101107,-16212,-4656,9201,19,-1],[-491,19,1]],0x7db954ca623ea,0xf61cf1005f010,0x6aec6c1e46be28⟩,⟨⟨-459,-945,1024⟩,⟨-469,-1024,-343⟩,⟨1024,-432,5⟩⟩⟩,2^125*pk2 290 41 [[0x3b899a1a16fddd30f318,0x79eff90bbcc00d5188,-0x339dc86a58ff14fca,0x6972ef8a5759274,-0x307674719ec10d,0x2595c3e38103d,-0x30f5a88037fc,-0xebb99984832,0x1ca10f82d663,204766442163,12236153699,-300696028,-13820837,156369,31450,5926,-6090,-30900,1511,30,1],[0x5318608acb6f83,-0x1dc8d931fed64,0x11dacc58ef34,-383809284857,9939837640,-287062479,17240815,3490532,-7439940,63838,-5204,87,1],[-1816325188,79619709,-3685348,120369,-3882,113,-4,-1]],12057365531575973118495893025952210495492174490734870440968192,0xa90241b1898a4b6a85c69c63429bfa25e72900⟩
set_option maxRecDepth 100000 in
def dtB_1 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[1598327233,-21574534,640996,-11497,294,-17,-32,7,11]],⟨⟨-283,-823,1024⟩,⟨-322,-1024,-298⟩,⟨1024,-280,5⟩⟩,185235*2^26,147003*2^28,167321*2^29,24,22,66⟩,.no),
(⟨pk2 290 41 [[1767913603,-20352620,947225,-15195,397,48,49,-18,-14]],⟨⟨-319,-862,1024⟩,⟨-359,-1024,-312⟩,⟨1024,-317,4⟩⟩,340085*2^27,494401*2^28,767863*2^29,17,13,40⟩,.no),
(⟨pk2 290 41 [[2006853440,-14705083,1549447,-14405,1087,-114,-97,36,26]],⟨⟨-359,-885,1024⟩,⟨-399,-1024,-320⟩,⟨1024,-354,3⟩⟩,1015081*2^27,338543*2^30,279697*2^32,15,10,36⟩,.no),
(⟨pk2 290 41 [[2320679676,-2350972,2384310,-6685,908,-134,249,70,-95]],⟨⟨-404,-905,1024⟩,⟨-438,-1024,-328⟩,⟨1024,-393,4⟩⟩,831281*2^30,1024407*2^31,702589*2^33,19,13,52⟩,.no),
(⟨pk2 290 41 [[2772104923,3297324,2017895,-40349,-1312,142,-166,-91,69]],⟨⟨-459,-945,1024⟩,⟨-469,-1024,-343⟩,⟨1024,-432,5⟩⟩,833993*2^31,449315*2^33,466039*2^35,13,7,40⟩,.no)]
set_option maxRecDepth 100000 in
def sB_3 : SU := ⟨⟨⟨2^57*pk2 290 41 [[0x14970a6130efdd2,0x6c726bdcb7a91,-0x1ad226213fdb,-451949275101,15286288297,-8949279,-1655730,-4676084,-94797,1762,26,-1],[65247085151,299096617,-8470427,110255,-373,-42,2,-1],[8696,-162,4]],2^55*pk2 290 41 [[0x37886318718ac8,0x6bceabe36456,0x49cc297ff28,-26940930876,228671801,-16216383,334373,306539,10019,-33,-1],[69110596085,-868221944,19030251,-259263,161,78,-3,2],[-26756,574,-18]],2^52*pk2 290 41 [[0x300245e4ab88ae48,0x163770ab4611729,0x129013e742ea5,-0x7adc453db5c,67493917445,645475015,12783320,-49066245,-1446811,-4872,123,-1],[0x10479da153ef,52618236172,-2502928443,15514293,337629,-8172,228,-258,-1],[3720,-91,3]],0x890fe83979a9ef7,0x13c003454d37fc7,0x257da539192806⟩,⟨⟨-1024,-207,-1⟩,⟨75,-1024,5⟩,⟨0,4,1024⟩⟩⟩,2^125*pk2 290 41 [[0x183fef5634fd26d7b8d7,0x871ab170d195c1ceab,-0x37a6a341655799ad5,0x7afa33d6997c872,0xf1fe0500ba048,-0xa6bdce090d31,0x62edc14dffb,-0x5b922b0ad73,5602682793,249663735,-1375387,18284,146,-6655,6157,-5527,6243,-30538,1841,27,1],[0x12ecfd89161ecca,-0x4d78bc65ec4fb,0x281784c49474,-780919013927,8905045557,-39053668,-3492232,3438476,-50038,-2687,-1060,-53,3],[-18626289538,514004493,-20423662,501692,-9117,108,3,-2,-2]],4979744326063902695533081937072901649295195421208947088949248,0x1765e209f19a7976aeb4b7dff7758b721e492820⟩
set_option maxRecDepth 100000 in
def dtB_2 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[3364182976,-8810905,666084,-33500,-628,83,86,-4,-46]],⟨⟨-459,-945,1024⟩,⟨-469,-1024,-343⟩,⟨1024,-432,5⟩⟩,1044515*2^31,1024551*2^32,220165*2^37,15,12,27⟩,.no),
(⟨pk2 290 41 [[4058612071,-16920182,259612,1854,-170,16,-94,1,49]],⟨⟨-531,-1024,1024⟩,⟨-469,-1000,-384⟩,⟨1024,-451,11⟩⟩,846131*2^32,745999*2^33,663485*2^36,22,22,27⟩,.no),
(⟨pk2 290 41 [[5095640064,-18128883,167983,13124,-426,4,-3,1,2]],⟨⟨-1024,-710,0⟩,⟨256,-1024,3⟩,⟨-1,2,1024⟩⟩,569583*2^37,567023*2^35,570631*2^34,46,9,1⟩,.no),
(⟨pk2 290 41 [[6175520987,-14877664,19920,18288,-472,3,1]],⟨⟨-1024,-563,0⟩,⟨203,-1024,3⟩,⟨-1,2,1024⟩⟩,19167*2^43,889585*2^35,580889*2^34,33,13,1⟩,.no),
(⟨pk2 290 41 [[7955498534,-7952961,-234892,25099,-448,-1,-2,0,1]],⟨⟨-1024,-207,-1⟩,⟨75,-1024,5⟩,⟨0,4,1024⟩⟩,551931*2^39,534009*2^37,602769*2^34,45,12,1⟩,.no)]
set_option maxRecDepth 100000 in
def sB_4 : SU := ⟨⟨⟨2^60*pk2 290 41 [[0x1004852d43659,0x25300316896,-10147929702,-110027985,-959167,184004,5058830,186998,-1446277,2816,289],[1521999704,10744228,-36889,-344,0,0,16,1,-5],[3008,6]],2^59*pk2 290 41 [[0xaa503d927f144,0x3c60d3380728,382418371879,-4844875540,86450983,-1985166,-8943807,-488500,2553946,39996,-582,-9],[12910180406,-107420699,-713005,2552,-209,-1,-37,-1,11],[-12973,-25]],2^56*pk2 290 41 [[0xe93d307bd3f9c1,0x458389f163ec8,-0x7937cb7798d,-201507730336,-819489688,6249997,436540111,24972652,-124323248,-2284848,17085,391,3,0,-1],[340845055581,-2482937786,-32121223,220993,-5700,141,2245,70,-642,5],[3748,-134,-1]],0x16dc740b806898d2,0x381619ea51e975a,0x3e2233c180afc5bd⟩,⟨⟨-283,-132,-1024⟩,⟨-1024,-357,-177⟩,⟨-91,1024,5⟩⟩⟩,2^125*pk2 290 41 [[-0x47178d6d088c4e467d00,0x3b8dac42232983fd20,-0x81ac05e6a2fdfcf8,0x4f83b30140e98e,-0x238f43ff78624,0x4bdc8c2b5c46,0x7b92cdfbce622,0x372ede201300,-0x235e32c58ddf5,0x63c53d83d2b,39552396963,-501087738,10578591,-60322,-913922,-55998,138018,-27181,1827,27,1],[0x914780e76316759,-0x4abe6464f9c68,0x11da54b97ebf,-117888599284,3394763792,-302766613,-4667321588,-142624106,1335817407,-11096314,-74674,215,-12,0,-4,0,1],[-474080828523,-1928005784,-56644411,-532485,-4135,170,4687,193,-1342,-3]],14327209565026106467436689203052384777520215742003246822064128,0x484564bcf725eedaead123f427eb9f1c5dc39eb60⟩
set_option maxRecDepth 100000 in
def dtB_3 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[9892862738,7907373,-606579,30602,-283,-7,-4,-1,2]],⟨⟨1024,0,0⟩,⟨0,-1024,-10⟩,⟨0,7,-1024⟩⟩,144445*2^42,976477*2^37,323699*2^35,34,13,4⟩,.no),
(⟨pk2 290 41 [[12144860318,38089017,-1022164,30921,31,-15,36,1,-20]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,986985*2^40,299799*2^39,755059*2^34,20,20,6⟩,.no),
(⟨pk2 290 41 [[15290728373,94868084,-1282489,21803,477,22,-3,-24,5]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,676201*2^41,821597*2^38,207483*2^36,20,38,14⟩,.no),
(⟨pk2 290 41 [[19569888183,198720504,-696108,4102,424,-78,456,49,-244]],⟨⟨-354,-186,-1024⟩,⟨-1024,-419,-171⟩,⟨-100,1024,5⟩⟩,1367*2^49,23401*2^42,526957*2^42,22,33,25⟩,.no),
(⟨pk2 290 41 [[25350659081,377832113,2195330,13449,1281,36,-946,-44,389]],⟨⟨-283,-132,-1024⟩,⟨-1024,-357,-177⟩,⟨-91,1024,5⟩⟩,1007635*2^40,678871*2^38,200551*2^44,25,19,15⟩,.no)]
set_option maxRecDepth 100000 in
def sB_5 : SU := ⟨⟨⟨2^60*pk2 290 41 [[59613052879,31230549,-185555,-17888,-201,-9,-7,4,2],[1745956,20792,229,-2],[23,1]],2^61*pk2 290 41 [[0x3feb6de50d18e,0x15b2e113a383,40181810558,-2707155611,20075950,-247604,7323,-470,-186,3],[4988443840,-50804451,-701450,-2181,-137,-1],[-4997,-91,-2]],2^59*pk2 290 41 [[0x1574247bf78cd,-119321436343,91768036931,8264793130,-15747156,-3679777,-48393,5446,1967,-141],[2174437049,-23033085,1454090,-18841,-1001,-3],[-1836,158,-6]],0x5fcca908b2ba8dac,0x1508c7a72e17237c,0x26ebf0956c426177⟩,⟨⟨0,0,-1024⟩,⟨-1024,-203,-399⟩,⟨-99,1024,37⟩⟩⟩,2^125*pk2 290 41 [[-0x12020b14fd3158cf2f893,0x370b24df46c55d052,-0x5769bc9ea1415f9,-0x806a6981ae4e53,-0x162bd29c3c016,-0x10b304a2a04d,-0xc3b6075766f,0x6bc994dda3c,0x31265c763ba,-75064246583,-218912491,-59026651,12841206,336417,-4740174,-165004,133249,-26647,1903,28,1],[0x313c55e7f24edad3,0x8f7e93595994e4,0x19e07e1e906fe,-0x29662b51866,-61010763162,-7742712914,-53676597,-122337539,71702772,47079545,1136348,21316,406,6,-13,0,2],[-0x4154ffde452,-32014245058,-3601217141,-100872572,-2744232,-47982,-11818,-991,3430,118,2],[12197500,-75625,-2624,-63,-2],[-1]],57878291731830768152028207704903946927591315862174213288755200,0x5054bbd320134c713c239e525f23e286d99aa4ef60⟩
set_option maxRecDepth 100000 in
def dtB_4 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[33202374396,685715057,9650117,156085,2459,51,463,18,-132],[238225,4435,97,2],[1]],⟨⟨-101,-37,-1024⟩,⟨-1024,-247,-218⟩,⟨-80,1024,9⟩⟩,814985*2^41,289741*2^40,548747*2^43,26,15,11⟩,.t 4 30 111),
(⟨pk2 290 41 [[42363986266,674803193,14819369,258488,5210,74,4,1,-2]],⟨⟨-31,-11,-1024⟩,⟨-1024,-216,-272⟩,⟨-84,1024,15⟩⟩,952227*2^42,901857*2^40,22339*2^45,10,5,63⟩,.no),
(⟨pk2 290 41 [[52215939529,1003790884,23330955,412359,7287,59,-47,13,26]],⟨⟨-8,-3,-1024⟩,⟨-1024,-206,-327⟩,⟨-90,1024,23⟩⟩,283031*2^44,255173*2^42,254601*2^43,8,5,9⟩,.no),
(⟨pk2 290 41 [[63153239421,1305100911,29933893,501108,7991,100,6,-16,-2]],⟨⟨-2,-1,-1024⟩,⟨-1024,-204,-371⟩,⟨-96,1024,31⟩⟩,652129*2^43,579675*2^41,594867*2^42,6,5,3⟩,.no),
(⟨pk2 290 41 [[76372494296,1618502097,36706489,622502,10968,159,45,0,-23]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-399⟩,⟨-99,1024,37⟩⟩,723933*2^43,645441*2^41,313381*2^43,5,4,1⟩,.no)]
set_option maxRecDepth 100000 in
def sB_6 : SU := ⟨⟨⟨2^49*pk2 290 41 [[302637],[26]],2^62*pk2 290 41 [[0x21e14f28126f5,0xc740accd7ab,88168631758,714827966,63277626,1450440,57110,1848,47,1],[2833104317,-11588972,112651,9663,249,9],[-1430,-9,-1]],2^60*pk2 290 41 [[0x719da7c51a1f,0x53187be0656,101500082653,1111011996,35686524,1245697,41059,1424,43,1],[1181605964,21927076,99813,5763,320,9],[2171,-42]],0x910795728ba04c7c,0x32842156ec211844,0x86ba1ded86012⟩,⟨⟨0,0,1024⟩,⟨1024,-203,453⟩,⟨106,1024,-52⟩⟩⟩,2^125*pk2 290 41 [[-0x31c6b36b33abcf0fd4ffc,-0xd5157a54a6acc7,-0x989d32126df59,-0x103e3b2ec2254,-0x11bd65aca2d4,0x127b8aa3620,-0x1ce4a296c93,43184808265,0x1453467a785,12811068996,258790809,-54656742,13176349,342699,-4739917,-164995,133248,-26647,1903,28,1],[0x8f16e591d44aa8aa,0x27efd49add01017,0x12a2cc2245998d,0x93a6f960e77f,0x3945d494720,249127446365,6373653504,132266290,89424519,47023046,1137613,21383,408,6,-13,0,2],[-0x5ceade7684c,658090114433,244229985,-137953584,3538117,-362965,-17492,-1160,3418,118,2],[72476218,-1798556,-42331,-677,-24],[-70,-1]],159974908422143062882017543000601255654366391070450771199787008,0x17f80fbc30c882cf80433df1c186c09a43b1011e300⟩
set_option maxRecDepth 100000 in
def dtB_5 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[95598109228,2061070401,47758312,888056,18523,350,4,2,1],[1448716,47817,1295,27,1],[5]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-415⟩,⟨-101,1024,41⟩⟩,394847*2^44,707885*2^41,159441*2^44,4,4,1⟩,.t 14 15 111),
(⟨pk2 290 41 [[97437295597,2129861506,51791070,1082584,25718,579,13,0,1]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-425⟩,⟨-102,1024,44⟩⟩,1045445*2^43,755061*2^42,93039*2^33,1,1,63⟩,.no),
(⟨pk2 290 41 [[126563780085,2852897991,73539586,1710992,45231,1166,33,1,-1]],⟨⟨0,0,1024⟩,⟨1024,-203,433⟩,⟨103,1024,-46⟩⟩,265463*2^45,96137*2^45,250935*2^33,2,1,4⟩,.no),
(⟨pk2 290 41 [[166895876859,3929382457,109250567,2873074,85692,2557,81,3]],⟨⟨0,0,1024⟩,⟨1024,-203,441⟩,⟨104,1024,-48⟩⟩,273909*2^45,195855*2^44,133631*2^34,2,1,1⟩,.no),
(⟨pk2 290 41 [[216134259766,5398973416,165346995,5018069,171907,5991,218,8]],⟨⟨0,0,1024⟩,⟨1024,-203,453⟩,⟨106,1024,-52⟩⟩,565141*2^44,800205*2^42,135763*2^34,3,2,1⟩,.no)]
set_option maxRecDepth 100000 in
def sB_7 : SU := ⟨⟨⟨pk2 290 41 [],2^62*pk2 290 41 [[0x28156ad4e304c,0xb7775480151,52404534463,2624092539,87748743,2304303,138160,4182,160,4],[3951058901,-56253446,769522,26026,-192,29],[1291,-239,8]],2^61*pk2 290 41 [[0x4f5ecd9c47cb,0x2d2554816d4,40154660273,866963422,33347533,990069,46583,1743,63,2],[972243725,3242969,12079,12311,145,9],[2995,-131,3]],0xf7e03bf0a783e21a,0x7e74d0b3528d63eb,0x1a31f1c71c71d⟩,⟨⟨0,0,1024⟩,⟨1024,-202,630⟩,⟨121,1024,-124⟩⟩⟩,2^125*pk2 290 41 [[-0x833a5973858fba29d2e0c,0x65c5d8ed09c52e4b8142,-0x30e47e0e12435a5720f,0xa52e9f3e68e3fd81a,0xf134aedb0c75d9a,-0x19cfde71456af3f,0x977c5adcda6b1,-0x1276d1e8639f,299147612580,119696281848,875837135,-1319915,14278974,379837,-4738379,-164960,133249,-26647,1903,28,1],[0x2e48af3dbee489371,-0x210f93edb3d9b09e,0x1107fb252f43d8c,-0x1ac89e40405c3,-0x55b7785214e,0x124b15902e2,-4236885625,579604749,115313505,46697779,1147346,21629,408,6,-13,0,2],[-0x9438335509b,-432064912883,88298526981,-3503273716,66445459,-240844,-84661,907,3375,117,2],[72476218,-1798556,-42331,-677,-24],[-70,-1]],442817462534183658599223221969037142548851769947819810479931392,0x72ce17cdf17fc268a6719d0462796111cb78520c4e0⟩
set_option maxRecDepth 100000 in
def dtB_6 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[256610863636,6914199097,238123615,8476464,337653,13807,584,25,1]],⟨⟨0,0,1024⟩,⟨1024,-203,469⟩,⟨107,1024,-56⟩⟩,296969*2^45,414977*2^43,275925*2^33,3,3,1⟩,.z 37),
(⟨pk2 290 41 [[327855533460,-20492820580,343652535,-146956,-200016,1662,50,-5]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-490⟩,⟨-109,1024,63⟩⟩,353491*2^45,692363*2^43,201483*2^31,4,3,1⟩,.no),
(⟨pk2 290 41 [[413533421454,-25698886119,455466806,-2389172,-209031,3555,-42,-5]],⟨⟨0,0,1024⟩,⟨1024,-203,520⟩,⟨112,1024,-73⟩⟩,188133*2^46,730195*2^43,818733*2^29,5,5,1⟩,.no),
(⟨pk2 290 41 [[528246363545,-32420328107,603227196,-6319633,-173660,4956,-182,-2]],⟨⟨0,0,1024⟩,⟨1024,-203,563⟩,⟨116,1024,-91⟩⟩,406789*2^45,199065*2^45,415869*2^30,7,8,1⟩,.no),
(⟨pk2 290 41 [[528246226531,-31737618114,606690891,-9292492,-59860,3405,-248,1]],⟨⟨0,0,1024⟩,⟨1024,-202,630⟩,⟨121,1024,-124⟩⟩,453993*2^45,227993*2^45,844949*2^29,7,8,1⟩,.no)]
set_option maxRecDepth 100000 in
def sB_8 : SU := ⟨⟨⟨pk2 290 41 [],2^63*pk2 290 41 [[0x1a2b8f299ac86,0x2f44d3dca2c,2158356122,913832824,14226892,665280,32374,871,87,1],[3344362168,-119315869,2882529,-38951,263,21,-1],[6501,-845,46,-2]],2^62*pk2 290 41 [[0x436d4d7c2727,0xf1c23ac95c,4273229713,296526842,6564916,245095,12116,359,30],[1069055717,-30761859,662006,-4153,-41,9],[5877,-528,24,-1]],0x1cf12460d10d5a712,0x32eacf3cf3cf4,0x10d7256f53672556d⟩,⟨⟨0,-570,0⟩,⟨1024,-553,-202⟩,⟨156,-1024,1024⟩⟩⟩,2^125*pk2 290 41 [[-0xc9cc8bde93c6721ad2d8a,0xc547f4daf7f77bb132aa,-0x5e220d42d8445d31e35,0x19c51c96d7e3ec2602,-0x3b6c3f864f9bf80c,-0xb763bf10f40068,0xd14d0eddf8b6d,-0x64eb62a10262,0x14ddac6584a,21284843936,-1333683342,22773408,11898685,399085,-4739775,-164953,133250,-26647,1903,28,1],[0x780f60ab00a105dfc,-0x7d08beeeef9c3d65,0x43962a73a16108c,-0x1667cb01a72b2d,0x4f96867ea62e,422315877045,-64132382488,2744932540,63723788,47166393,1153861,21245,413,6,-13,0,2],[0x4ec8307de92d,-0x1086f9d837de,0x14d6bda3c27,-62907749871,1997104076,-51436688,889488,-4204,2873,141,1],[72476218,-1798556,-42331,-677,-24],[-70,-1]],689392773353371604996708886638444375598636054332810782383800320,0x13e3979d7fd061c2d03d94bb7120d080b4a18220dd60⟩
set_option maxRecDepth 100000 in
def dtB_7 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[528246470224,-30804076819,586941291,-11268639,39749,727,-238,3]],⟨⟨0,0,-1024⟩,⟨-1024,-202,-717⟩,⟨-127,1024,181⟩⟩,1014173*2^44,1047601*2^43,429185*2^30,7,8,1⟩,.no),
(⟨pk2 290 41 [[528246407539,-29619288855,544602798,-12140408,106795,-1927,-188,2]],⟨⟨0,0,-1024⟩,⟨-1024,-202,-836⟩,⟨-133,1024,296⟩⟩,565559*2^45,600643*2^44,218001*2^31,8,8,1⟩,.no),
(⟨pk2 290 41 [[528246391690,-28190968979,482127235,-11977137,133835,-3766,-138,1]],⟨⟨0,0,-1022⟩,⟨-1024,-202,-1024⟩,⟨-140,1024,602⟩⟩,320335*2^46,43119*2^48,221897*2^31,8,9,1⟩,.no),
(⟨pk2 290 41 [[528246040166,-26534356864,403566975,-11000708,124339,-4557,-110,-1]],⟨⟨0,0,-369⟩,⟨-1024,-202,-594⟩,⟨-147,1024,1024⟩⟩,362881*2^46,804781*2^44,312169*2^32,8,9,1⟩,.no),
(⟨pk2 290 41 [[528246924939,-24671213166,314145233,-9529158,89246,-4523,-109,-2]],⟨⟨0,-570,0⟩,⟨1024,-553,-202⟩,⟨156,-1024,1024⟩⟩,25683*2^50,821193*2^30,941659*2^44,9,1,10⟩,.no)]
set_option maxRecDepth 100000 in
def sB_9 : SU := ⟨⟨⟨pk2 290 41 [],2^65*pk2 290 41 [[0x94d238d887c7,-0x1fe492852b2,58331451861,-2735711017,23240134,-4050454,-153622,-15029,-1109,32,-1],[1668718503,-126491659,6104096,-262018,9338,-355,9],[7967,-1434,128,-9]],2^64*pk2 290 41 [[0x21dc314e863a,-987104896717,32687202292,-1572038143,30901614,-2377428,-32245,-6648,-406,19,-1],[751576284,-66739775,3746120,-185185,7680,-323,10],[7307,-1254,115,-8]],2,0x51166e3a57816038e,0x423846a234952708c⟩,⟨⟨1,0,0⟩,⟨0,1024,-201⟩,⟨0,216,1024⟩⟩⟩,2^125*pk2 290 41 [[-0xd0edcb64fc971a4fd7483,0xc1d4839f71001fa9247d,-0x504b2bd3079c77074c7,0xf24f24a5c53d4e324,0x2286d2e4ccfe9a9e,-0x3170dc2979c3c37,0x1b8f6eb9646dc1,-0x837f437c254b,0x3ee17b72d0b,0x4e2e96ce126,-67496337280,8631971319,111675058,16841497,-4102752,-129229,134254,-26689,1902,28,1],[0xfce83fcef2e1fe5f5,-0x169f535a9645b9d68,0x1074373ab2c45f13,-0x9c62805d72d4a1,0x49708d7103b94,-0x266187371c79,601354015366,-45368903390,-1486028363,269023423,-9896649,558986,-17268,798,-30,1,2],[0x223e72d8aa95a,-0x746f5d953c4d,0xb371018b8ff,-812091556750,40104154543,-1655650921,64466488,-2274613,78290,-291,-121,13,-1],[72476218,-1798556,-42331,-677,-24],[-70,-1]],711439259430531723411673331179098740509419975661433793454014464,0x320c9c4c32b0af24563433b578728d3455aceb536750⟩
set_option maxRecDepth 100000 in
def dtB_8 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[528245819750,-22627871110,219694576,-7904677,41913,-4097,-123,-2,1]],⟨⟨0,-652,0⟩,⟨1024,-1024,-202⟩,⟨165,-617,1024⟩⟩,946827*2^45,729317*2^30,560043*2^45,9,1,10⟩,.no),
(⟨pk2 290 41 [[528247872613,-20433927987,126082815,-6425992,-6408,-3677,-136,-3,-2]],⟨⟨0,-420,0⟩,⟨1024,-1024,-201⟩,⟨175,-369,1024⟩⟩,272419*2^47,575081*2^31,666173*2^45,10,1,11⟩,.no),
(⟨pk2 290 41 [[528244574726,-18119371669,38695030,-5299761,-49032,-3487,-158,-6]],⟨⟨1024,0,0⟩,⟨0,1024,-201⟩,⟨0,187,1024⟩⟩,479239*2^30,318209*2^47,806911*2^45,10,10,11⟩,.z 126),
(⟨pk2 290 41 [[500822975316,-44676492714,901321014,-42603916,-297925,-68005,-4421,-331,-32]],⟨⟨1024,0,0⟩,⟨0,1024,-201⟩,⟨0,201,1024⟩⟩,6,462239*2^47,751811*2^46,173,11,10⟩,.k 125),
(⟨pk2 290 41 [[500819955679,-38054145056,215652345,-17335068,-1342689,-56537,-5557,-391,-26]],⟨⟨1,0,0⟩,⟨0,1024,-201⟩,⟨0,216,1024⟩⟩,1029,137053*2^49,447949*2^47,367,12,12⟩,.k 122)]
set_option maxRecDepth 100000 in
def sB_10 : SU := ⟨⟨⟨pk2 290 41 [],2^66*pk2 290 41 [[0x75c1e2f72aba,-0x5069703cdf0,131620384792,-5971431540,8023089,-8681855,-463017,-38812,-2919,550,-21,1],[2040629534,-269884740,18707910,-1012597,42746,-1679,48,-1],[20521,-5216,644,-56,3]],2^66*pk2 290 41 [[0x14f5050390ce,-0x1c3029083ac,85697598271,-3933793489,107788110,-4993286,4611,-9665,-491,229,-15,1],[715336224,-123824123,11069312,-737927,39246,-1827,72,-3],[12588,-3531,495,-48,3]],5612,0xf4162256ad0e4bd26,0x11091e708967204fed⟩,⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,336,1024⟩⟩⟩,2^125*pk2 290 41 [[-0x70395ee94df0fff9e2d2d,0x12e0aa98658d,0x294bce809b2,-0x3e12f2f2e90e,0x1371d1813e9f,0xdb0a8588290b,0x166315aec59,-0x132ee2ebd3432,0x5b524a2df9f,0x82bc0208c49c,-0x19f9ec92478,190301458687,3161504812,282215691,6279272,96568,103826,-31289,1962,18,1],[0x201d2d15512e030fcd,-0x3bcf299b7bb50281f,0x32e7a0fd5dac2371,-0x22de703c272ea5e,0x110258431836b4,-0x96a703452376,0x187939af7a5,-114675681158,-14482696175,3850903791,-289169072,17665966,-777733,30669,-1075,18,1],[0xa189c59c0a5af,-0x284522c98dddc,0x49607d8595a5,-0x5aaec475b1e,278184052316,-7388447248,314964439,-8251115,421843,47310,-6899,817,-53,2],[72476218,-1798556,-42331,-677,-24],[-70,-1]],360702659921920982517686950086085555638880557762109073254252544,0x8453ef93550c806d1cd873c1279bed8993049a9f5d30⟩
set_option maxRecDepth 100000 in
def dtB_9 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[500821641529,-31326171930,-347268138,-6687169,-1695530,-74705,-6143,-475,-37]],⟨⟨1,0,0⟩,⟨0,1024,-200⟩,⟨0,233,1024⟩⟩,7,20713*2^52,553477*2^47,592,13,14⟩,.k 117),
(⟨pk2 290 41 [[500821456286,-24541148327,-775218227,-7842763,-1748308,-101251,-7143,-570,-43]],⟨⟨-1,0,0⟩,⟨2,-1024,-200⟩,⟨0,-253,1024⟩⟩,7,50663*2^51,352855*2^48,853,14,17⟩,.k 109),
(⟨pk2 290 41 [[500821293814,-17739390984,-1061864235,-17071507,-1812333,-127776,-8723,-687,-54]],⟨⟨-1,0,0⟩,⟨1,-1024,-200⟩,⟨0,-277,1024⟩⟩,7,1006453*2^47,472907*2^48,1162,16,20⟩,.k 97),
(⟨pk2 290 41 [[445454766995,-10075001236,-1069385231,-26254717,-1811469,-136715,-9517,-740,-58]],⟨⟨1,0,0⟩,⟨-1,1024,-199⟩,⟨0,305,1024⟩⟩,7,644993*2^48,20801*2^53,1323,15,18⟩,.k 83),
(⟨pk2 290 41 [[349009548731,-4161308632,-852004122,-28061784,-1649373,-124431,-8858,-686,-54]],⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,336,1024⟩⟩,7,813435*2^48,454101*2^49,1245,13,13⟩,.k 69)]
set_option maxRecDepth 100000 in
def sB_11 : SU := ⟨⟨⟨2^19*pk2 290 41 [[70253602567,-40119,-1697,-229,-13,-2,1,-1,2],[-6067390,-2297,-9918,-320,-22],[309,-2,2]],2^67*pk2 290 41 [[0x43f9ec28ace3,-0x27a8266f1d8,81608831993,-2448962967,51278187,-1177766,6847,-133,-13,2,-1],[-619903580,42924830,-2271526,76421,-2832,55],[4784,-551,38,-2]],2^68*pk2 290 41 [[0x6f3862f47b9,-547867087830,25914940027,-1051857778,35068428,-1057084,25865,-564,8],[-124623931,12955321,-878945,43229,-1862,65,-2],[1454,-211,18,-1]],0x2d6d7344940063ee9d,0x214b2d3962a11ace29,1789208⟩,⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩⟩,2^125*pk2 290 41 [[-0x3f4e5d8c18da8354a9fdb,-0xf5c27f7191deeb,-0xa64838bef803b,-0x1672c9f16b6ac,-0x144cdfdff944,-0x2de6bd5210d,0x2471f534b0c,-996615317160,0x2c5feeb67ad,545720358004,-139617832229,-21942029249,1357332744,-28238838,-6252802,-238926,144096,-24011,1844,36,1],[-0x912f52d6c6a2dec2,-0xe182f16e34ace,-0x3cc1165aa5550d,-0x1f5b6f3e460cd,-0x23471e6be957,-536085137090,780791931570,120644586977,-2234524005,-1453528277,83609523,-4322894,-291970,15439,-1341,-15,-5],[0x49ee7e38d1e3,-0x2f9088e825f,0x1dd37455f46,55028831796,-148578716772,20794462362,-123779671,37324302,1563946,351575,-22159,3472,-113,14],[-10436928965,6706368776,-1300226696,160967176,-5244883,-1806939,138711,-8191,297,-15,1],[106220,-46654,8788,-1067,63,5,-1]],203458457991657341593235914506636940371103080911287193943670784,0xb055d05e524cd2afaac0e8fd1b6a02a68572aaa9f930⟩
set_option maxRecDepth 100000 in
def dtB_10 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[245472017784,20727693141,1206950626,76887556,5408289,397484,30242,2397,192]],⟨⟨1024,0,0⟩,⟨-892,1024,-198⟩,⟨-75,364,1024⟩⟩,11,995065*2^48,571411*2^49,1063,10,8⟩,.k 57),
(⟨pk2 290 41 [[205662316834,16327990407,867196460,51265870,3430964,242034,17821,1378,107],[-91979456,3090920,-108164,1055,-80,-2],[320,-27,1]],⟨⟨1024,0,0⟩,⟨-831,1024,-198⟩,⟨-67,387,1024⟩⟩,891827,9207*2^55,667641*2^49,982,9,7⟩,.t 45 0 111),
(⟨pk2 290 41 [[29238205901,2092867004,88427288,3834290,187056,9358,480,25,1]],⟨⟨0,0,1024⟩,⟨-197,-1024,0⟩,⟨1024,-137,0⟩⟩,542145*2^50,990413*2^49,1850,7,2,148⟩,.no),
(⟨pk2 290 41 [[28733550515,2024991106,82804400,3442873,161752,7785,384,19,1]],⟨⟨0,0,1024⟩,⟨-197,-1024,0⟩,⟨1024,-137,0⟩⟩,605339*2^50,1022117*2^49,19138,7,2,145⟩,.no),
(⟨pk2 290 41 [[28246008901,1960634988,77614168,3093019,139910,6475,308,15,1]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩,675899*2^50,263709*2^51,187891,6,2,143⟩,.no)]
set_option maxRecDepth 100000 in
def sB_12 : SU := ⟨⟨⟨2^33*pk2 290 41 [[56716150172,-22134,-496,-93,-3,-2,1,1,-1],[-3255249,26757,-3732,-48,-3,1],[118,-2,1]],2^68*pk2 290 41 [[0x23666d7f0d08,-0x13e2d99b5c1,42380411751,-1215935155,27174552,-546824,5452,30,-10,1],[-306107094,22253518,-1120469,40489,-1323,35,-1],[2432,-272,18,-1]],2^69*pk2 290 41 [[0x3c3dd9cfc80,-285576654984,13621401852,-544709375,18300502,-541550,13503,-279,3],[-63968463,6785102,-452222,22557,-948,34,-1],[747,-108,9,-1]],0x54eb8a406745923015,0x3e6f359183fb47bb74,20506369995⟩,⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩⟩,2^125*pk2 290 41 [[-0x30177af686af0564a93c1,-0xa7f3211153bd84,-0x3c2a5d5c2116a,-0xb3c74146c86b,-0x690457cdfef,-0x3712be13004,0x1d4adc684bb,0x1e1c81a345a,-0x2012b3f427b,342334303385,-161198754784,-23997916486,1293278637,-30862751,-6352931,-243216,143912,-24019,1844,36,1],[-0x607c7beb755bd711,0xcb0591b277b28d,-0x1c52451767b16d,-0x5e312dc4a88f,-0x6c2ecafdfd6,0x199a0bc24aa,-19809894287,139639700770,-3030934437,-1440710453,82546405,-4350885,-294273,15321,-1348,-15,-5],[0x30533efa4db8,-0x1424e1198c1,682556963383,46182184761,-154106454912,20583672437,-120018824,36581961,1575560,350533,-22154,3471,-113,14],[-10225030920,6500470651,-1281020049,160064172,-5255236,-1809743,138504,-8192,296,-15,1],[123602,-46696,8701,-1059,62,5,-1]],154561129587777259418246575337138481719541850792349994212917248,0xc9d7752cb6e9cc74165087c1ae4187026810faa6f390⟩
set_option maxRecDepth 100000 in
def dtB_11 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[27774576409,1899541697,72815880,2779780,121023,5383,246,12,1]],⟨⟨-1024,0,0⟩,⟨0,-1024,-197⟩,⟨0,-137,1024⟩⟩,1789550,272745*2^51,744297*2^50,141,2,6⟩,.no),
(⟨pk2 290 41 [[27318396332,1841482736,68373555,2498879,104668,4471,196,9]],⟨⟨1024,0,0⟩,⟨0,-197,-1024⟩,⟨0,1024,-137⟩⟩,16487856,204517*2^52,70369*2^53,140,5,2⟩,.no),
(⟨pk2 290 41 [[26913336976,1788669505,64340786,2249528,90602,3715,157,6],[2520316,165537,9821,585,34,2],[18,2]],⟨⟨0,0,1024⟩,⟨-197,-1024,0⟩,⟨1024,-137,0⟩⟩,885099*2^50,580975*2^50,149545984,5,2,139⟩,.t 34 0 111),
(⟨pk2 290 41 [[29033040473,1901739205,66186942,2207008,85250,3343,135,6]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩,69627*2^54,479393*2^51,118693504,7,2,168⟩,.no),
(⟨pk2 290 41 [[28570466975,1843868012,62006383,1965305,72594,2713,105,4]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩,310971*2^52,989477*2^50,1672986624,7,2,159⟩,.no)]
set_option maxRecDepth 100000 in
def sB_13 : SU := ⟨⟨⟨2^47*pk2 290 41 [[75921532546,-17895,-128,-61,-3,-1,0,3,-3],[-4053109,59426,-3575,8,0,-1],[143,-4]],2^69*pk2 290 41 [[0x12725ff1c285,-686981418662,21917429372,-609883409,14070150,-267274,3024,29,-7,1],[-153551818,11485240,-563591,20892,-656,16],[1255,-137,9,-1]],2^70*pk2 290 41 [[0x20aae324838,-149307253633,7162941205,-283190872,9534065,-279347,6983,-141,1],[-33372664,3568814,-235289,11769,-490,17,-1],[393,-56,5]],0xa0ee111cbdd8a1dfc0,0x75d41f996bd9a4e708,0x221fcae9a2bf7⟩,⟨⟨0,0,-1024⟩,⟨196,-1024,0⟩,⟨-1024,-136,0⟩⟩⟩,2^125*pk2 290 41 [[-0x20110c6d4e848844e6210,-0x65707d751a8f04,-0xba27171e7dc6,-0x58a5d6074010,-0x4efa3d2c9db,-0x1383fb5f944,-684998784254,0x439c1169c09,-0x4dd6c48f8c5,446483968877,-161534313321,-23854605316,1294044608,-30770602,-6350572,-243142,143916,-24019,1844,36,1],[-0x59bec7a0ef2718e8,0x150d8fd8bf13081,-0x1443696b044ee1,0xbc2da2621a8,-582653950694,-0x1bf3a58c3f3,55875403256,134129709225,-3025495685,-1446403778,82598676,-4354833,-294230,15321,-1348,-15,-5],[0x329c4ffab7c7,-628030108407,122357031334,37967581912,-158106110761,20520577940,-125951620,36555129,1567394,350480,-22164,3471,-113,14],[-9774059128,6374711776,-1270036882,159385268,-5280084,-1812155,138465,-8198,296,-15,1],[135493,-47018,8677,-1057,62,5,-1]],103058346283956982415356027294782383234405826146840039651278848,0xf8062f05943ef0761a6f8e2c523108e0ca397598d870⟩
set_option maxRecDepth 100000 in
def dtB_12 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[28122050663,1788783692,58133167,1748967,61702,2194,81,3]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩,695675*2^51,1022937*2^50,625877*2^15,6,2,155⟩,.no),
(⟨pk2 290 41 [[27687084505,1736300829,54540111,1555089,52321,1766,62,2]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩,764625*2^51,527841*2^51,28081*2^23,6,2,153⟩,.no),
(⟨pk2 290 41 [[27264911711,1686249740,51202871,1381135,44237,1413,46,2],[1944689,102315,4673,220,10],[12,1]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-137,0⟩⟩,105051*2^54,272369*2^52,78135*2^25,5,2,152⟩,.t 24 1 111),
(⟨pk2 290 41 [[26885954263,1640348131,48153314,1226179,37304,1122,35,1]],⟨⟨0,0,-1024⟩,⟨197,-1024,0⟩,⟨-1024,-136,0⟩⟩,263853*2^53,903417*2^51,742605*2^22,7,2,174⟩,.no),
(⟨pk2 290 41 [[26485707218,1594545790,45256294,1085347,31279,882,26,1]],⟨⟨0,0,-1024⟩,⟨196,-1024,0⟩,⟨-1024,-136,0⟩⟩,589289*2^52,933457*2^51,718997*2^26,7,2,160⟩,.no)]
set_option maxRecDepth 100000 in
def sB_14 : SU := ⟨⟨⟨2^21*pk2 290 41 [[0x17cd79b567b4c9d03f94,-8978216582,-0x2550d8eb459,0x25c7e3f58fd,-14403939237,-0x28398ba0f83,-0x11384832bee,0x1b509635323,0x35b5179d855,-36741038086,-128679711622,-22458209815,1214089236,-28681981,-5888892,-225541,133540],[-0x39d2689c915,0x3ca84b6b23d,-0x1e0c1811195,0x2a71bebed71,-271652902539,-0x25e8b1dbb6e,89758760196,123987291188,-2941203763,-1333165303,76293336,-4023548,-273435,14231,-1251,-14,-5],[-0x1e7c06425bb,-0x26c1b5f8ab2,63640363854,-12875328704,-151239304979,18926403660,-119700315,33862006,1452700,325097,-20562,3220,-105,13]],2^70*pk2 290 41 [[0x9996800e4f3,-346016989250,11286462364,-307874530,7195699,-133761,1539,15],[-75125594,5847824,-281696,10599,-329,8],[621,-69,5]],2^71*pk2 290 41 [[0x11aa97f4e5f,-78105779562,3760642122,-147388672,4956914,-144381,3598,-72,1],[-16957962,1846727,-120961,6062,-252,9],[197,-29,2]],0x136cbd959b944600000,0x4557a07764e52860fa17f,0x550baeb32526f012131e8⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 41 [[-0x4020c885500213a4eb55c489,-0x902d12eb81cf,-0xa0db009eb37f83,0xa2dc27eb4713e8,-0xe74dfe5243d0,-0xad6523095ac6e9,-0x4a3a9213d77ca4,0x75be9c061d5f27,0xe7838e058592d2,-0x24e00e00bace0,-0x81264ed711ee3,-0x168a4c38c9a7e,0x137f11f96a9c,-506421422774,-103976817032,-3982246543,2357846897,-393519580,30212166,589818,16384],[-0xf940090fa706f6,0x1057913cbac5f39,-0x8185f12603866b,0xb6f672b2bb46df,-0x110a51c0933cb1,-0xa36990574c9702,0x5a16284fe8c85,0x7c70a95337b15,-0x2f3b2a7ed060,-0x15689642e997,0x139a3833437,-71041502659,-4827879716,251270747,-22086692,-245816,-81916],[-0x83686f67f88932,-0xa7110b6c1b80eb,0x3fdf6e1a99912,-0xcec1f075cb2b,-0x97caa7991fac5,0x12feda7f3d12e,-0x1ec153f9adb,597882189200,25649491811,5740044685,-363047583,56855541,-1851493,229370],[-0x8156d186301e,0x5dfa8d1dd695,-0x12d9ff41d56e,0x25bd99a974c,-87570881798,-29720625968,2267537258,-134359032,4849469,-245772,16384],[2384863847,-788531505,143363298,-17440133,1015605,81917,-16384]],51524909422977163533237117942807910643226653378767082712203264,0x14eee8a5081009b22b6c9f23363941640fba5a6ee8e00⟩
set_option maxRecDepth 100000 in
def dtB_13 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[26104576038,1551226485,42569498,958905,26092,685,19,1]],⟨⟨0,0,-1024⟩,⟨196,-1024,0⟩,⟨-1024,-136,0⟩⟩,659177*2^52,965263*2^51,279567*2^31,6,2,156⟩,.no),
(⟨pk2 290 41 [[25799034099,1513566052,40161202,846988,21666,525,13,-1,1],[1367758,59246,2071,77,2],[6]],⟨⟨0,0,-1024⟩,⟨196,-1024,0⟩,⟨-1024,-136,0⟩⟩,724509*2^52,996161*2^51,815463*2^33,6,2,153⟩,.t 16 12 111),
(⟨pk2 290 41 [[27191697390,1574667207,40352045,791853,18893,415,10]],⟨⟨1024,0,0⟩,⟨0,195,1024⟩,⟨0,-1024,135⟩⟩,329913*2^35,29035*2^57,202683*2^54,200,8,2⟩,.no),
(⟨pk2 290 41 [[25315079157,1447340983,35812651,650636,14363,280,6]],⟨⟨1024,0,0⟩,⟨0,195,1024⟩,⟨0,-1024,135⟩⟩,481043*2^39,526941*2^53,836683*2^52,162,7,2⟩,.no),
(⟨pk2 290 41 [[22657463321,1280424046,30671413,516346,10511,178,2,1],[934124,34618,932,27,1],[4]],⟨⟨1024,0,0⟩,⟨0,195,1024⟩,⟨0,-1024,135⟩⟩,771067*2^42,73545*2^56,863465*2^52,142,5,2⟩,.t 10 21 111)]
set_option maxRecDepth 100000 in
def sB_15 : SU := ⟨⟨⟨2^70*pk2 290 41 [[85736698362,414049,9820,365,24,15,-5,-13,4],[-1084951,25492,-725,12,-1,-2],[16,-4]],2^72*pk2 290 41 [[0x271b2dec7f5,-87273123992,2861253245,-77657081,1816849,-33624,385,4],[-18898943,1485123,-71225,2682,-83,2],[157,-17,1]],2^71*pk2 290 41 [[0x12799b40062,-80362514133,3869202679,-151087828,5072224,-147355,3661,-74,1],[-17544458,1907873,-124493,6226,-258,9],[205,-30,2]],0xd41cb0fcef67bf6fe6,0x262d331394a67d413cc,0x219bf705ad396dc5576⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^125*pk2 290 41 [[-0x6501519e77cbe8f81a6a,0x81e532ceac3c629,0x314916c67408de,0x1d59937d7946c,0x1e9dbddbb779,0x1382381decc6,-0x5d16eb6f5c8,-0x105f04d83bb9,0x4c699c1df35,-75757209404,-136462526074,-23913802210,1317441913,-30812975,-6283712,-236183,142968,-24080,1843,36,1],[-0x1545ebecd0361eda,0x7ffbd62e5d8944,-0x3a3b24e5f8d6d,0xed2c0b8a126,-0x15f6e1dfe5b,-0x2881336ebd0,118158282688,133824385324,-3237136387,-1424008270,82439469,-4313870,-290169,15482,-1336,-14,-5],[0xc26f1e9efc0,-0x433f1db3a6c,181682244227,14869109263,-160908361911,20336976230,-137185059,35831927,1518132,345028,-22270,3443,-114,14],[-8310092125,6277952449,-1262834050,158510580,-5333953,-1814509,138362,-8204,296,-15,1],[148588,-48464,8774,-1064,62,5,-1]],20288719886192943718934086192029519199762062239288816035692544,0x1a7e1f1f17d70db3be1a9e3432963fd705bb512632db0⟩
set_option maxRecDepth 100000 in
def dtB_14 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[18843929635,1054354232,24551624,385038,7232,103,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,636523*2^43,284029*2^54,348351*2^54,129,5,7⟩,.no),
(⟨pk2 290 41 [[17611682457,977051134,22200638,326224,5662,67,1],[441050,14742,321,7],[2]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,303379*2^47,614603*2^53,777907*2^53,115,7,6⟩,.t 7 25 111),
(⟨pk2 290 41 [[12511390291,689617993,15378259,214475,3481,31,-1,1,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,884035*2^47,686239*2^53,427503*2^54,84,6,5⟩,.no),
(⟨pk2 290 41 [[11421469660,627071883,13828520,186917,2910,24,1,-1,-1],[285873,9079,176,3],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,414855*2^50,188563*2^55,462531*2^54,75,11,5⟩,.t 5 28 111),
(⟨pk2 290 41 [[12638486580,693425962,15280000,206779,3248,29,-1,-2]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,881747*2^50,448461*2^54,500429*2^54,87,21,6⟩,.no)]
set_option maxRecDepth 100000 in
def sB_16 : SU := ⟨⟨⟨2^34*pk2 290 41 [[0x178b56362e84c5b99cd3,-721975165157,-0x37a7336ea3e,-0x324b86f597e,-0x3380ec94baf,667135303295,0x103893d653f,0x26425c727c3,0x1fe1739b007,-52306128106,-115287119806,-18441892067,1328832415,-25041322,-4966231,-131738,121812],[-949992792556,-0x268d79cb5d0,0x30f21ed60f8,-0x384bd2e7430,0x34957c9f7c1,-0x2cc0584176c,153986107027,109184294935,-3736497419,-1193096667,78949766,-3639121,-211240,16412,-1046,2,-4],[0x2643a56981f,0x34b1c5a566d,-393465420957,37292806718,-132321334050,18018105296,-220981867,24771827,771110,251956,-22439,2826,-120,11]],2^75*pk2 290 41 [[306769111005,-11794135140,333934932,-10542906,197495,-5469,-7,-3,-1],[-2560687,177281,-9357,316,-13,1],[18,-3]],2^72*pk2 290 41 [[630026682352,-41542011819,1931781539,-77447148,2526705,-75954,1778,-40],[-9019407,952521,-63346,3114,-132,5],[101,-16,1]],0x4e3cbb565d468c00000000,0x4edfbbdcdc0ffeeb089400,0x115bc2d308b35527b5ec00⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 41 [[-0x669ada6ee0e59cc69b15959,-0x2dc9021ad6b793,-0xf288a38b00cebd,-0xdb2ef2d5063a7f,-0xe073493f3583b2,0x2a4eb3e48ecccb,0x46b0bd5271cde0,0xa6bb5ec4387300,0x8aef39f365b78f,-0x3512bd76a429b,-0x74fa5252dc37b,-0x12b65c3614955,0x1592b7e1f34b,-446992040516,-88648096283,-2351553969,2174363031,-411366049,29853119,590955,15252,-14,3],[-0x3c3ecaf0b73131,-0xa802b75df63b17,0xd54dae9dcca0bc,-0xf5560ed47ee525,0xe5288889653c8c,-0xc30637af6a1c74,0x9c3e8c79833be,0x6ec91635f8556,-0x3ca92375d772,-0x135e975c13e6,0x1481ee116c2,-64958962097,-3770667756,292961281,-18673296,33401,-64823,1629,-20,3],[0xa6c0f8615f0053,0xe5a3cc941fe05d,-0x18f3c52ad40a44,0x25d6f73c3d4e2,-0x8643080d47978,0x1248479f7a375,-0x3966a6da24b,442181502794,13764449198,4497461795,-400533758,50448553,-2137090,199870,-2076,-87,-3],[-0x786066bb84e8,0x5b7e1741e279,-0x12aa1b93f083,0x25b4ebef9f2,-81915348718,-30026068232,2245212428,-136844622,4652310,-271360,16010,-138,-6],[2482350229,-784091436,142209279,-17308363,1041449,102958,-18993,-40,-7]],5152490944058739170640324440023714253898794607111292382609408,0x2a9e8195f2440f6b628dce4da39d7151e943f4de22ed0⟩
set_option maxRecDepth 100000 in
def dtB_15 : List (SF6 × Ev) := [
(⟨pk2 290 41 [[11186400366,618301338,13969908,204772,3615,42,1,2],[284796,9112,181,4],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,868821*2^52,156373*2^56,137665*2^56,76,33,9⟩,.t 3 31 111),
(⟨pk2 290 41 [[6308386207,355208719,8506584,146379,3158,54,-20,2,8]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,934753*2^53,525893*2^55,634517*2^54,44,18,6⟩,.no),
(⟨pk2 290 41 [[5847613361,337215495,8677258,176881,4499,114,24,-2,-8],[150336,5567,156,5],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,467279*2^55,698251*2^55,174351*2^56,40,22,7⟩,.t 2 33 111),
(⟨pk2 290 41 [[6855730374,418232371,12606593,351373,12141,434,41,0,-13]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,180027*2^57,493689*2^56,778691*2^54,52,29,11⟩,.no),
(⟨pk2 290 41 [[6152128297,402003856,14405353,521989,22308,977,20,3,13],[178086,9484,467,24,2],[1,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,816625*2^56,389737*2^57,28937*2^59,47,32,13⟩,.t 1 34 111)]
set_option maxRecDepth 100000 in
def fB_17 : Sf := ⟨⟨pk2 290 41 [[0x1000000000d15e1b6340ffa549d72,-0x8ffe1550d48a4c68bb4,-0xb6d1466332254cc95e0,0x57b40e1d743cf88456b,0x810dbb6e509d0585cbd,0xe5857679cb3d91548c,0x33e0f65257772b6515b,0x16c8ffd166d21fc74d7,0x13e0aa2fd343b8737247,-0x2754b31486801845dced2c,-0x105ea153d6e0f0df3fffb,-0x346c632286463c764978,-0x554099e744cc3b87731,-0x9ee9a3ed7471f61bc5,-0x1015913eec0c816ed4,-0x118a052f915b2cd18,0x150c3ce0bf5b25ab],[-0xa2472eef4a1a5baa918,0xf9b0b3ac92d36f1bea,0x158e0bb8af364e8688a1,-0x62299da8275000bd0f2,-0x916645775526c9f4b62,0x10af830eb43e72dffe71,-0x1388a39f22218816a7ac,0x341a1031c2d53d405fe,-0x128d5bf09e3f93293447,-0x851e6617aafb0727e8,-0x1dff4d503a4c46eaea,-0x35149e530733d6afd,-0x6b5531634abc33b6,-0xb9a12befda1cb47,-0xd57843b9c1fc96,0x12a4761660bf34,0xd502bd0bcdad6],[0xbaacbe73177b484918e,-0x145c259428341386e413,0x18d16e6f3eb6e16faa00,-0x9033c1d06ad73142c62,-0x1819ff51d85c95ce631,0x109a3c8b80445324cc,-0x5d81bd5a3ec176391,-0x104ccfb26a7615714,-0xecb3921af85cd2c,-0x3d2a1141a5224cb,-0x71765949fe485f,-0xb5a5707fda5a9,0x429a87608684,0x26ef399beec1,0x9352187229d,0x4be71a1b545,0x131f66e30a1]],pk2 290 41 [[0x1bcc068650f5d3b5b0a665c8d6731,-0x1c9e9cd40acac1893fbe76e0cd0c,0x30c831f8a05309da2bec4d57e,-0x177b6def848b277abdd6e1f0cb,-0x26eefadb8c016bd3e6ff4a854,-0x6171c68a1e54e8614d35f258,-0xf5ee50a78142e696b019040,-0x28c3392574c96d4c7083a20,-0x6fa14d0fe516bf5ff0ac62,0x107cffbf29f77386c71093,0x94e9f453722681220aa8,0x1b9cd442c42ee226b6ff,0x34299a52fa709290308,0x705ea101897f83c28f,0xedf3e35a86ee879b0,0x1eaa865d60d333670,0x3aabce33c89f240e],[-0x197395fc668604377edfab726,0x578be3713a4bb2f45514180,-0x40676853581eec1f494199c,-0x7d098fd21bf5ef37edace8,-0x19995a80c539e204e26f1b,-0x4e013ed7db20df4a5414d,-0xddf0bbca8712b2cd6a4e,-0x2ff3c5f43be1f49ef117,0x7c0a59f7685f2374a54,0x4c3c1262ab3b0a5851,0xfcacbbefb41f6bfb0,0x207398850323bae59,0x4bf10d85457ca9fe,0xac94ede6d759274,0x17e2ae7bb9b0cd2,0x2f1829034b65a8,0x55ba0398b3f39],[0x17d178a8097717ae442a,-0x23d9ca8f08138c69d071,-0x2101c3fe4001d7c5aa3d,0x3d93d9ebd30ab224f2e,0xc5cab8a5776a89adda,-0x100ba6f8942406462,0x272ebc802405c6bd7,0x7d4d616847875c7f,0xad075e73b7f49a6,0x2845b43bf5c5f82,0x604cd1e4a9202f,0x10f7a78ace6d24,0x19cc2ae13b05a,0x2d26bbea711c,0xa70b9d90677,857930017041,-373230111378]],pk2 290 41 [[0x8943f6d1079ac90f9f80cacf801f,-0xa974821956ff59cd016957f95f6,0x5d30278dfff75d609828610ec0,-0x759d9d063eab19c62dc484ef2,-0x3960eba74c241d03f71539a5,-0xf9c7ca1ac15469ce77439a8,-0x2468e6addf05f07d1116866,-0x621ae8ab45caa6eed7e2a8,-0x10ca58307dd87997ecd5aa,0x2ddef8a67742f3a5f55b,-0x169195bde2b178c0720,0x2ad7485c54768aba32,0xe5209e4f845bcac85,0x312f416ecf35c96ee,0xa7d332048484b219,0x2203908ebee9a985,0x6cccc517c3bd237],[-0x96b27889260caa705143976e,0xc422c020217748418039a31,-0x1652da7172cf4277a71a68b,-0x7d44671063f94bcf05062,-0x449347279d64f6ab5d72c,-0xb5b0692e08d231cf3d5f,-0x228348f428545077932b,-0x70b5e3d759a32cd7cfc,0x155688fed7ee54626c,-0xc0f4f2ea1ecf1eb0,0x17fbd737d11863f2,0x8f26e613bc7fa94,0x21483429ef10812,0x7a6beeacd471ab,0x1ad628f6799efa,0x579afad3282f4,0x133eb8b1f0634],[0x543f86a38af0db1f711b,-0x134af4a9600c1babcf30,-0x28318843aefe1d5aa55,0xf531a7ea7348759d3,0x69918bf74fc3b31c2,-0x1dc0189e9373fa96,0x8acad6def8d3a3b,0x1c723a18bdc47f6,0x28c0e230dec9c9,0xffe79ef3d1fcf,0x3c071f5b1d4d4,0x12ecf8c79cc50,0x2307e41be305,0x5bc77150c7b,0x16c713fe679,319477393198,4868776138]],0xb4303961f8f0f64c9d84,0x60c110a64198ad590fc3,0xad1705eda0764581cc5⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def dtB_16 : List SF6 := [
⟨pk2 290 41 [[5905184437,503010155,34456994,3245156,396030,55954,8656,1522,264]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,320463*2^58,323071*2^58,71101*2^58,50,31,16⟩,
⟨pk2 290 41 [[5560461051,531249894,43191426,4515366,568440,80363,12302,2160,388]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,352147*2^59,526411*2^58,731815*2^55,46,34,19⟩,
⟨pk2 290 41 [[5449013716,603027054,60458400,7354376,1007855,149238,23426,3566,575],[355480,55490,9181,1602,290,55,10,2],[6,1,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,726679*2^59,899229*2^58,493543*2^56,45,36,23⟩]
set_option maxRecDepth 100000 in
def eB : St := fB_17.out
set_option maxRecDepth 100000 in
def cfgD : Cfg := ⟨290,53,7,266,112,34,34,20,2,12,2⟩
set_option maxRecDepth 100000 in
def bxD : Bx := ⟨9019019643275411159007964652634112,539998873289019893846101033222144,51922968585348280532762361856⟩
set_option maxRecDepth 100000 in
def ggD : Crv := ⟨9034596533850600073643063612842967,8,[0x89853bd7499b1000000000000000,0xbdc79c1d06d3a80000000000000,0x72f6dbd8d49c88000000000000,-0x1f77de4e1a940300000000000,0x22f08b33e3ab1c0000000000,-0x2719dcbddfac72000000000,0x29ffc12118085c00000000,-0x2b1373b3b346b00000000]⟩
set_option maxRecDepth 100000 in
def stD_0 : St := ⟨2^112*pk2 290 53 [[1]],2^72*pk2 290 53 [[0x1bcac083127,114349209289]],pk2 290 53 [[0x893c6cb1a64db3a32e7a31da84e9,0x9d9c0f00959d1cc9053d47accb3,0x4fadecb948f31733c3e79ef0e6,-0x123ea8713b59c7ca4ffd75842,0x10e224331af94f2601b65cc7,-0xfbd7217537c67bf7bb8142,0xe14b7d79d24e0ee54d911,-0xbe3417c306fe86db9de7],[0xa7c5ac471b47880000000000]],0,0,16777216⟩
set_option maxRecDepth 100000 in
def sD_0 : SU := ⟨⟨stD_0,idF⟩,0,0,0⟩
set_option maxRecDepth 100000 in
def sD_1 : SU := ⟨⟨⟨2^56*pk2 290 53 [[0x149ae732232eeab,0x2d3046708f92f5,0x10e3d3304a1ce,-0x629ebc127617,-0x307a795bf58,0x2339a0027b2,214160817507,-67714768847,-11699246670,1014924352,360422580,7438838,-6748145,-491464,144820,24177,-1825,-823,-47,11,2],[41408954699,-260155380,-351263672,17692435,6540370,-102969,-215550,-10868,6996,1270,-5,-23,-1],[6586,-984,25,11,-1]],2^54*pk2 290 53 [[0x2abae788fb0f87a,0x314c7b6f7edf4f,0x52b63e91d081e,-0x2ca01e0ff751,-0x17eec8d32232,446081384837,798441650159,42100645356,-24801733921,-5443230219,-392516276,34007147,7560789,-390449,-219930,-9223,4766,808,0,-14,-1],[92359046724,-6328709286,558625544,-16899971,-5312137,344522,91947,5718,-3870,-425,52,8,-1],[-16467,3106,-161,-36,5]],2^51*pk2 290 53 [[0xc5f6e989e9b0eb1,0x1531a180e60cbcc,0xfad99fd270c23,-0x1239db8f93f63,-0x1810bc62c977,0x53778e1904b,0x11281e822e5,-115027871882,-47396144707,-3581082732,52939845,21253409,-1918400,-544173,10247,14048,919,-227,-42,0,1],[0xd4b1b4fd779,545027266271,7683712672,-6858508589,-25051964,111742390,13538206,-2939480,-666182,-24171,1724,322,-20,-7],[3664,-673,84,-8]],0x327fc1f112d2a68,0x2e1c4cf9534079,0x11f0b616a2096f2⟩,⟨⟨1024,0,0⟩,⟨0,-186,1024⟩,⟨0,-1024,-130⟩⟩⟩,2^125*pk2 290 53 [[0x67d0bdd60581c3fd2f7,0x384150e49b5bc062e2a,-0x28a8e3401b088e366c,-0x4eb22a809adc9993b,0x9910c7f76f498174,0x1a469395ce0c05dc,-0x14f72ca982a9259,-0x10c642099fc2876,-0x59325421c925e,0x61d7bfd96f3de,0x60e3bb80071d,-0xedc582611bf,-0x268b982f2b9,201809998271,79311107493,2804747428,-1660318766,-299966576,-10226243,3308207,345896,-59435,1013,-715,-155,60,10,-1],[0xc009d11953a801,-0x1b875864d24c00,0x18784ac374e71,0x2f5a02aa0c48,-0x672f3cca675,-514381410093,-34493263737,31868487587,2828362521,-79216882,28260496,-4049003,-302531,61865,10013,-652,-309,-6,6],[-3462619767,994600822,-96950539,-10072715,3037603,-32310,-31444,-4232,564,96,-26]],2045880184736885884148773466793945145644611266530288380936192,0x767513654a5d18e75db38be5c076cb536a57680⟩
set_option maxRecDepth 100000 in
def dtD_0 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[7227492122,-463142615,45003238,-4250277,318475,-9009,-2707,791,-139]],⟨⟨-804,-703,-1024⟩,⟨1024,-44,-317⟩,⟨107,-1024,185⟩⟩,648711*2^16,444469*2^15,148405*2^19,93,76,52⟩,.no),
(⟨pk2 290 53 [[6481709685,-602176502,65702718,-5359244,-53941,141789,-36695,6285,-669]],⟨⟨1024,398,0⟩,⟨0,-1024,0⟩,⟨0,-132,-1024⟩⟩,357705*2^26,874481*2^23,290063*2^22,48,77,73⟩,.no),
(⟨pk2 290 53 [[5889653950,-668685295,54594687,4709661,-3063304,646956,-54784,-13226,5186]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1047047*2^31,668347*2^30,487647*2^26,46,53,51⟩,.no),
(⟨pk2 290 53 [[5729273147,-577488880,-29956989,26002265,-3412987,-609639,279527,-14825,-9874]],⟨⟨1024,0,0⟩,⟨0,-1024,-149⟩,⟨0,132,-1024⟩⟩,35669*2^40,95031*2^37,31691*2^36,36,38,39⟩,.no),
(⟨pk2 290 53 [[6202844273,-268330317,-123183784,11481440,5102556,-672751,-222397,36271,7850]],⟨⟨1024,0,0⟩,⟨0,-186,1024⟩,⟨0,-1024,-130⟩⟩,538933*2^38,938687*2^33,359921*2^37,27,30,31⟩,.no)]
set_option maxRecDepth 100000 in
def sD_2 : SU := ⟨⟨⟨2^59*pk2 290 53 [[0x435a4d9ed1b22,0x505227e79c60,0x2e332afe645,-62382314638,4306325541,-91809101,-4554581,2929170,-1585753,-226334,-14148,222,-6],[2249540772,8758216,1744283,136220,-22515,1680,-63,1,-1],[1269,-121,11]],2^58*pk2 290 53 [[0x144ddd0688a617,-0xf95309609daf,992115407840,929207865689,-79496332598,3998678605,-95359871,-5286891,569136,-77377,5118,151,-29,2],[8703875387,-390460567,37871742,-2476872,39613,10811,-1490,105,-1],[-5332,532,-23,-2]],2^56*pk2 290 53 [[0x284f540b4b669d,0x33a5db2d2a6f9,0x2d8eafd9ddcc,-335986092900,11470685125,-387196621,63607177,-1666737,-4336522,-780748,-43854,539,-50,3],[176055611375,2687905280,279976242,-30986967,2080953,-94321,1570,341,-122,-3],[96,-7,6,-1]],0xe4559a0341c53e3,0x44dbb7f5c1101d6,0x208607b8c6c6d6f2⟩,⟨⟨-548,134,1024⟩,⟨1024,-195,199⟩,⟨154,1024,-7⟩⟩⟩,2^125*pk2 290 53 [[-0x3407cbcdc674aa15791c,0x1e9713655872f2f2ab3,-0xa513498fa9c2a43d,-0xc0368a382a8d0a60,0x12b98d4b9ca9e2d6,-0x10844bd5ae5bd28,0x55e03e8a8d61e,0x176dd70fc61fc,-0xb605f408dd4a,-0x85418675954,-212503896151,51608518746,-3656967521,142762957,481969,-1129880,-662586,-561461,-254753,-93347,-573011,-30628,12111,-454,-345,34,10,-1],[0x3310be289cc8fa5,-0x39b7703ef12d71,0x2bf02b0bfb993,0xadeb4793a8e,-0x6534e9ba682,775638231032,-48183822259,584063967,357223557,-32796532,2563845,78745,53925,703599,21283,-17903,-1685,261,53,-2,-1],[-88560626912,8835449723,-116103495,-73578240,10353398,-893725,727,21497,-377,-160,26,-2]],10836415485374444266431881743576329723848824130257226603429888,0x1fa52fddddb09238c9f77760caf2171e593938410⟩
set_option maxRecDepth 100000 in
def dtD_1 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[7568135063,125143576,-87288245,-13835440,899067,580112,31291,-17560,-2403]],⟨⟨1024,0,0⟩,⟨0,-1024,-189⟩,⟨0,131,-1024⟩⟩,434043*2^39,614455*2^37,396157*2^35,21,30,27⟩,.no),
(⟨pk2 290 53 [[10373297932,356111879,-15236799,-5217515,-710470,-35064,7324,1911,106]],⟨⟨1024,0,0⟩,⟨0,195,-1024⟩,⟨0,1024,135⟩⟩,604281*2^39,38797*2^39,985851*2^37,28,32,31⟩,.no),
(⟨pk2 290 53 [[12800404516,349997649,-815748,-236132,-44687,-5380,-286,-13,-47]],⟨⟨1024,0,0⟩,⟨0,195,-1024⟩,⟨0,1024,135⟩⟩,117399*2^42,1027519*2^35,803181*2^38,29,33,28⟩,.no),
(⟨pk2 290 53 [[15776002516,318500882,-3351655,162117,-3345,-757,-60,21,34]],⟨⟨1024,0,0⟩,⟨0,195,1024⟩,⟨0,-1024,0⟩⟩,11585*2^46,761097*2^37,649617*2^39,28,7,29⟩,.no),
(⟨pk2 290 53 [[19508827722,315954364,-3793366,383056,-13181,-613,-12,-22,22]],⟨⟨-548,134,1024⟩,⟨1024,-195,199⟩,⟨154,1024,-7⟩⟩,81205*2^43,834189*2^38,652875*2^41,23,19,31⟩,.no)]
set_option maxRecDepth 100000 in
def sD_3 : SU := ⟨⟨⟨2^58*pk2 290 53 [[0x29141cb0230,160816753,12647195,288154,8026,-883,311,623,-77,-316,10,1],[15046916,-554506,62947,-4195,113,51,-5],[38,-3]],2^59*pk2 290 53 [[0xa5357adb6574c,-0x6c1d1b2062ef,0x19b8e1e60b2,441086276198,-39271509440,2009508671,-47493690,-3136740,500109,-36242,1617,8,-9,1],[7460513858,-116703425,22746227,-1919463,81946,1191,-581,56,-3],[-3638,369,-24]],2^58*pk2 290 53 [[0x1743f2b98dd6b,0x953c90cf988,0x1b1495f6881,15742945289,-7244490775,452437299,-9637227,-1201027,176768,-22948,12,15,-1],[4264073354,77150587,7478202,-1239820,69447,-927,-7,9,-1],[-3927,134,-13,1]],0x2c0b51068f74fba1,0xd75ac138877d8a6,0xe7695a765220dac⟩,⟨⟨-2,-1,-1024⟩,⟨-1024,-204,-193⟩,⟨-65,1024,7⟩⟩⟩,2^125*pk2 290 53 [[-0xe0bc0b747b7e18eb08b8,0x5fc4d2b06756d73c,0x787641141c9b2ea,0x2bd1dab55c2bf2,0x1377a90b399b1,-0x2286c6d956da,0xc1e4872b47b,0x184fbaa3e564,-0x305d60ad7c9,-0xc531171a596,420624760769,42005847851,-5457107112,358167814,-8721750,-619681,-668619,-552762,-250739,-91983,-562559,-30832,12118,-454,-345,34,10,-1],[0x8f5ee6a04abd171,-0x54aa894b0ba44c,0x9974bb3b0f088,-0xa3d32bc52247,0x467324cfc65,0x1fcec34511e,-212526622020,12367087579,-223637589,-32524219,3540504,-40989,61648,690225,21992,-17591,-1685,255,53,-2,-1],[-73491916664,19126414213,798726586,-413956961,26540552,-3127786,107161,19669,-583,-120,22,-2],[-153754,27935,-2773,86,5,-1]],45142157990207482812562902349244959309668108287691207622000640,0x17e9b87cb18f1b5ead555c02941407ca0c30252170⟩
set_option maxRecDepth 100000 in
def dtD_2 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[23831347739,336539300,-4756100,655394,-17337,-433,-3511,-433,1962]],⟨⟨-548,134,1024⟩,⟨1024,-195,199⟩,⟨154,1024,-7⟩⟩,233817*2^42,282047*2^40,66609*2^45,19,16,26⟩,.no),
(⟨pk2 290 53 [[25437894959,472459215,-6817036,528404,10775,-4581,3977,465,-2001,-1],[88212,-5724,425,-9,-2]],⟨⟨-1024,132,-531⟩,⟨-193,-199,1024⟩,⟨7,1024,155⟩⟩,809857*2^42,734223*2^39,160321*2^43,18,11,10⟩,.t 4 30 111),
(⟨pk2 290 53 [[30494055658,-616473374,19535351,1674865,-268298,21022,-927,-13,9]],⟨⟨-15,-5,-1024⟩,⟨-1024,-209,-190⟩,⟨-65,1024,7⟩⟩,635493*2^42,419119*2^41,1039135*2^38,3,1,63⟩,.no),
(⟨pk2 290 53 [[39722295711,-785657967,25711249,2160266,-345411,27054,-1178,-16,6]],⟨⟨-8,-3,-1024⟩,⟨-1024,-207,-191⟩,⟨-65,1024,7⟩⟩,665915*2^42,426003*2^41,720553*2^40,3,1,12⟩,.no),
(⟨pk2 290 53 [[49754216706,-972246000,32927358,2679766,-432004,34045,-1503,-18,11]],⟨⟨-2,-1,-1024⟩,⟨-1024,-204,-193⟩,⟨-65,1024,7⟩⟩,698351*2^42,433039*2^41,222127*2^42,2,1,4⟩,.no)]
set_option maxRecDepth 100000 in
def sD_4 : SU := ⟨⟨⟨2^50*pk2 290 53 [[686608],[14,-1]],2^60*pk2 290 53 [[0x55565bc207d73,-0x384f98494026,0x10b6aa31c3b,225524420422,-21683304604,1202707074,-34217539,-1552656,312914,-25674,1198,-3,-6,1],[4112144735,-69630935,13038271,-1088007,44743,1093,-365,34,-2],[-1777,179,-11]],2^58*pk2 290 53 [[0xb4f47e082592,-0xed96f1f1ba8,640021556176,47334283517,-8056596564,595321109,-21771243,-656304,180326,-16296,842,-8,-4],[1086870224,-62582443,5009885,-280321,7868,1218,-229,21,-1],[997,17,5,-1]],0x3b074eb2d5e3a540,0x154cd301ef93e334,0xdfc3c36a8748c⟩,⟨⟨0,0,-1024⟩,⟨-1024,-203,-204⟩,⟨-67,1024,8⟩⟩⟩,2^125*pk2 290 53 [[-0x2f59fdbd0e967488d657d,0x1e6eb1aace5dd6,0x1f7d9a56f1f6b,0x4cb02c33c01d,-0x54080a13a00,-0x4dfa5bb156a3,0xa5e460a9e2f,0x6b11fcdb2158,-0x420be43f60f,-0x2d1b9b392a46,0x39bde957389,20424947462,-18381858174,1755421737,-70325540,912058,-562963,-568546,-249686,-92018,-562558,-30832,12118,-454,-345,34,10,-1],[0x22ea42d3f1c2c70e,-0x14139f58488c7bc,0x256e492ebec545,-0x28e7c57e35403,0x12a572df24be,0x165ae150553,-985234822755,71244306938,-2670845321,-44934618,12782065,-1147909,129280,688456,21894,-17575,-1686,255,53,-2,-1],[261858918005,70398233051,4711160789,-1841467577,152394614,-6029001,422567,44918,-5235,229,7,-2],[-1036751,165304,-18088,1146,-56,-2]],152182055312718459370876019404120856196689872801890480160768000,0x75c66d145518815cd27b85f105ae05c6d80a5472d0⟩
set_option maxRecDepth 100000 in
def dtD_3 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[62035659494,-1206893757,42130121,3310730,-541271,43072,-1931,-23,14]],⟨⟨0,0,-1024⟩,⟨-1024,-204,-196⟩,⟨-66,1024,7⟩⟩,721951*2^42,221235*2^42,954371*2^40,2,1,1⟩,.no),
(⟨pk2 290 53 [[71307697854,-1390253305,49747085,3774045,-628095,50555,-2303,-8,13,-6],[305107,-16804,1671,-100,2,1]],⟨⟨0,0,-1024⟩,⟨-1024,-204,-198⟩,⟨-66,1024,8⟩⟩,745489*2^42,900139*2^40,484767*2^41,2,1,1⟩,.t 14 15 111),
(⟨pk2 290 53 [[105646368505,-2078775714,76028098,5540671,-944703,77231,-3611,-26,23]],⟨⟨0,0,1024⟩,⟨1024,-203,200⟩,⟨66,1024,-8⟩⟩,453229*2^43,331477*2^42,329107*2^32,1,1,63⟩,.no),
(⟨pk2 290 53 [[129196877874,-2580555174,96772292,6700695,-1179606,98423,-4752,-19,30]],⟨⟨0,0,1024⟩,⟨1024,-203,202⟩,⟨67,1024,-8⟩⟩,460341*2^43,337631*2^42,443889*2^33,1,1,1⟩,.no),
(⟨pk2 290 53 [[163605033121,-3335029931,128654209,8354457,-1533002,131248,-6591,-1,39]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-204⟩,⟨-67,1024,8⟩⟩,233827*2^44,342995*2^42,450987*2^33,2,1,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_5 : SU := ⟨⟨⟨pk2 290 53 [],2^60*pk2 290 53 [[0x60501bb688eb7,-0x3da322f32847,997032468104,258529166437,-21574917700,1045169785,-31078557,-568583,232645,-23202,1341,-22,-5,1],[5229279474,-75290514,15060481,-1362180,65324,635,-429,40,-2],[-469,261,-4,-1]],2^59*pk2 290 53 [[0x731a187251a6,-0x92caf4700d1,347995606334,32664219419,-4693338910,304450996,-9676517,-297519,78718,-7494,447,-10,-1],[778365062,-42007971,3125489,-179945,7608,540,-141,14,-1],[1118,8,5,-1]],0x5f4ba406211f6af7,0x2b12db369c717d02,0x1a9c75d75d75e⟩,⟨⟨0,0,-1024⟩,⟨-1024,-203,-238⟩,⟨-74,1024,11⟩⟩⟩,2^125*pk2 290 53 [[-0xbef7dc1a4211952ae6de0,-0xa6d5bcc4da79c2f41111,-0x27935e9c44f760f57a4,0xacce5db8cd9ae3a6fb,-0x4e195dfc75cce890f,0x2fdbd3723eb9227,0x21138533a67fde9,0x13cd5c870b08b5,-0x96658ebbe6214,-0x240d2f623d85,0x5299050b44c,-89311643097,-12532766158,2733118716,178417859,7864791,-1683777,-530417,-249466,-92118,-562559,-30831,12118,-454,-345,34,10,-1],[0x112edb300a9509ab0,0x711a801cc8b978f,0xc2ecc44266be7e,-0x15e2f8ca4b298c,0xd1f18bc2fad9,-0x3b8af8c8ba4,-0xe96adaa8fa,63266340044,-743939226,-13986119,-40208279,2089742,68579,687141,22027,-17552,-1687,255,53,-2,-1],[-0x3dd647be35e,647637457410,14416373361,-3820994365,-87572642,9114455,367103,-1673,-2852,305,-13,-2],[-1036751,165304,-18088,1146,-56,-2]],647896953566996394773441808366347760856876633380914247669645312,0x3051664093cb91ac880d8d18afd8feebf68c2218cc0⟩
set_option maxRecDepth 100000 in
def dtD_4 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[218707669817,-4581821895,183230985,10892139,-2118447,187723,-9919,48,55]],⟨⟨0,0,1024⟩,⟨1024,-203,206⟩,⟨68,1024,-8⟩⟩,120869*2^45,174959*2^43,918005*2^32,2,2,1⟩,.z 37),
(⟨pk2 290 53 [[289370096590,15941298863,49305207,-59499058,3427722,-157910,-1628,666,-2]],⟨⟨0,0,1024⟩,⟨1024,-203,209⟩,⟨69,1024,-9⟩⟩,569603*2^43,246445*2^43,201483*2^31,3,2,1⟩,.no),
(⟨pk2 290 53 [[356457228141,19925675299,70499811,-75525200,4221731,-176575,-3046,732,11]],⟨⟨0,0,1024⟩,⟨1024,-203,214⟩,⟨70,1024,-9⟩⟩,597053*2^43,1019639*2^41,818733*2^29,3,3,1⟩,.no),
(⟨pk2 290 53 [[457761137279,26073005446,109821902,-100745965,5379684,-194537,-5330,753,37]],⟨⟨0,0,1024⟩,⟨1024,-203,220⟩,⟨71,1024,-9⟩⟩,312913*2^44,267849*2^43,415869*2^30,4,5,1⟩,.no),
(⟨pk2 290 53 [[529890031564,30889454166,160875606,-122066998,6086638,-175306,-7521,536,71]],⟨⟨0,0,1024⟩,⟨1024,-203,228⟩,⟨72,1024,-10⟩⟩,333199*2^44,290439*2^43,844949*2^29,5,6,1⟩,.no),
(⟨pk2 290 53 [[529890036960,31678894323,206083917,-127984112,5820450,-117873,-7934,100,95]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-238⟩,⟨-74,1024,11⟩⟩,360363*2^44,160307*2^44,429185*2^30,5,6,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_6 : SU := ⟨⟨⟨pk2 290 53 [],2^61*pk2 290 53 [[0x382d1a008a2df,-0x2034be69580e,237795923995,140101688472,-8738397000,367806550,-18385506,390204,105195,-12684,662,-1,-3,1],[3549447280,-21446522,8587727,-973267,52725,182,-251,18,-1],[1447,263,8,-2]],2^60*pk2 290 53 [[0x4e38d46ef0fe,-0x5950de64846,149824125346,22856177021,-2369715858,122758826,-4075263,-16306,30494,-3820,245,-4,-1],[615222620,-25490001,1756906,-135945,9620,133,-92,8],[1342,24,5,-1]],0x8d374cbd1e9f4995,0x46eaaa2c8a4e3053,0x1ccaf5d75d75e⟩,⟨⟨0,0,-1024⟩,⟨-1024,-203,-305⟩,⟨-86,1024,20⟩⟩⟩,2^125*pk2 290 53 [[-0x151d77d42d2dbe8cdfe0b8,-0x17b340b41330154900df5,-0x795aafdfdce126db77d,0x18a600437f5f582f6d3,-0x5ad5a074fb7c2f0c7,-0x3a22c43e152c3f45,-0x1bede3b74c96c1e,0xc625743125e0fb,-0xf42769233c7b2,-0x3c431613003d,0x23427f2be65,236983202313,-21345637937,4110565689,518872619,17418416,-2819385,-538901,-247123,-92039,-562579,-30831,12118,-454,-345,34,10,-1],[0x271af8f00a1ea1a4e,0x1a14f781974c1950,0x1bbaac38efb5b42,-0x3775c1d7f41176,0x1a14268d12d22,-0x3443faec67a,-173561355591,-96629775278,6799843425,-28124071,-91138805,3594480,92208,694358,21177,-17481,-1688,255,53,-2,-1],[-222192798589,0x239a7b0a967,134114066399,-11050687796,-963782359,11871001,3704303,-130045,-8186,407,28,-6],[-1036751,165304,-18088,1146,-56,-2]],1163790655573032092982109743104526602199287235123625786926432256,0x74b5d2d66a0ea38ef3a4a928bec0d46cad45dd52800⟩
set_option maxRecDepth 100000 in
def dtD_5 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[529890040371,32492620070,261648595,-133774247,5418367,-59235,-6994,-386,107]],⟨⟨0,0,1024⟩,⟨1024,-203,249⟩,⟨76,1024,-13⟩⟩,195093*2^45,708735*2^42,218001*2^31,5,6,1⟩,.no),
(⟨pk2 290 53 [[529890038442,33321164203,328299012,-139172465,4870817,-3379,-4511,-881,106]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-261⟩,⟨-79,1024,14⟩⟩,843831*2^43,195963*2^44,885855*2^29,5,6,1⟩,.no),
(⟨pk2 290 53 [[529890037936,34152045271,406368762,-143863617,4178141,44881,-456,-1325,88]],⟨⟨0,0,1024⟩,⟨1024,-203,274⟩,⟨81,1024,-16⟩⟩,912625*2^43,865055*2^42,449963*2^30,5,6,1⟩,.no),
(⟨pk2 290 53 [[529890031867,34969407507,495614821,-147498336,3354161,80380,4982,-1657,56]],⟨⟨0,0,1024⟩,⟨1024,-203,289⟩,⟨84,1024,-18⟩⟩,986839*2^43,478245*2^43,228555*2^31,5,6,1⟩,.no),
(⟨pk2 290 53 [[529890053142,35753771189,595022655,-149721425,2428825,98353,11363,-1823,15]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-305⟩,⟨-86,1024,20⟩⟩,266823*2^45,131925*2^45,928741*2^29,5,6,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_7 : SU := ⟨⟨⟨pk2 290 53 [],2^62*pk2 290 53 [[0x21ae6a50730d3,-0xf7e5d5320b1,-40825098440,64654076999,-2913856440,155057034,-11302314,134067,54111,-4846,152,4,-1,1],[2543401260,20582555,5792858,-795760,35583,419,-99,3],[2787,346,21,-2]],2^61*pk2 290 53 [[0x38253c1f41fa,-0x33660fda31f,41568976527,13658631345,-983538443,48201256,-2486486,27300,15486,-1729,77,1],[527344229,-10672566,1038299,-142693,9906,134,-56,3],[1693,74,7,-1]],0xdeb95ec3346b2586,0x79645e378967b2da,0x1f273efbefbf0⟩,⟨⟨0,0,1024⟩,⟨1024,-203,426⟩,⟨103,1024,-44⟩⟩⟩,2^125*pk2 290 53 [[-0x1d26b4c7f857d1001f7761,-0x24a5bdc65a7bb519b6e36,-0xf5f3a88764c62f309dc,0x23d95000afa80189515,-0xdeeeaaad27da2a2,-0x37e5a924cdcc8495,-0xe1b80b7bc8535a8,0x1045ab109887d05,-0x7a60c1d8e65b2,0x2b81ef387297,-0x486327e4590,265941163092,-15601167345,10584917935,1260967274,38656803,-5181264,-572701,-248390,-91366,-562595,-30833,12118,-454,-345,34,10,-1],[0x45af2169ed8c467de,0x3d3964ceb51a174d,0x3c24821fc73a7ca,-0x6934c77de52366,0x144973d34f1a4,-0x2c691e9d3e2,0x343bed3e341,-322111928584,1061707822,-512649525,-104146799,6228349,-122671,711349,21497,-17400,-1688,255,53,-2,-1],[0x17eb53863246,0x7399d28e28f,614611020415,-25546717305,-3790415388,-112071284,14889668,179363,-18290,-4136,59,1],[-1036751,165304,-18088,1146,-56,-2]],1620335258910158802769466959361269731022544325103064843540234240,0xdf1bb3d209b21ab106f0a49d0c1224333ce8e208f00⟩
set_option maxRecDepth 100000 in
def dtD_6 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[529890009657,36481941356,702619607,-150213051,1448843,95377,18024,-1791,-29]],⟨⟨0,0,1024⟩,⟨1024,-203,324⟩,⟨89,1024,-23⟩⟩,289049*2^45,584295*2^43,943493*2^29,5,6,1⟩,.no),
(⟨pk2 290 53 [[529890080072,37127203012,815330934,-148740363,475223,70342,24166,-1564,-67]],⟨⟨0,0,1024⟩,⟨1024,-203,344⟩,⟨92,1024,-26⟩⟩,312555*2^45,645815*2^43,958479*2^29,6,6,1⟩,.no),
(⟨pk2 290 53 [[529890045573,37659765133,928918836,-145212227,-422930,25125,29015,-1186,-91]],⟨⟨0,0,-1024⟩,⟨-1024,-203,-368⟩,⟨-95,1024,31⟩⟩,686675*2^44,178447*2^45,973703*2^29,6,7,1⟩,.no),
(⟨pk2 290 53 [[529890045424,38047682490,1038053469,-139726416,-1178032,-35306,32002,-731,-99]],⟨⟨0,0,1024⟩,⟨1024,-203,395⟩,⟨99,1024,-37⟩⟩,754161*2^44,200697*2^45,989169*2^29,6,6,1⟩,.no),
(⟨pk2 290 53 [[529890044646,38258091256,1136550868,-132594040,-1735405,-103573,32912,-283,-92]],⟨⟨0,0,1024⟩,⟨1024,-203,426⟩,⟨103,1024,-44⟩⟩,828281*2^44,444363*2^44,1004881*2^29,6,7,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_8 : SU := ⟨⟨⟨pk2 290 53 [],2^63*pk2 290 53 [[0x1501c1a79a8d3,-0x62aabf3eb17,-65427087662,23549128462,-855830237,66393919,-4424589,5903,17554,-1087,16,2,0,1],[1969025918,56660813,5779885,-660768,15653,70,21,-1],[4152,550,47,-2]],2^62*pk2 290 53 [[0x2b9311bd4257,-0x196d6290971,-1118008244,6375939886,-328346326,19995800,-1219756,5333,6013,-472,13,1],[507434030,5458303,1135289,-168049,6613,125,-13],[2398,200,18,-1]],0x182027c957e286dcd,0xdf847168ddf56df9,0x21b5145145146⟩,⟨⟨0,0,-1024⟩,⟨-1024,-202,-714⟩,⟨-127,1024,180⟩⟩⟩,2^125*pk2 290 53 [[-0x2389f1eedae3b199f2ccf6,-0x2f45a7b6615865f65f2fd,-0x177caf621cb447dfe89c,0x29efc7709d19add0f4d,0x5aa2b4e95864ac989,0x29398a7832e2b413,-0x15aa3242b764593a,0xc3d69714588a82,-0x7d92beb9cc19c,0x8edf5850559b,-0x71888f116c1,244565254223,-17321901909,28767414430,2910176315,105702438,-9214200,-712368,-262903,-90241,-562561,-30833,12118,-454,-345,34,10,-1],[0x733d0189e6d2a6b09,0x7de413ece0437e3c,0x850202596877c11,-0xa2696b3f35bb20,-0x125ae22df3c27,-0x305613274501,0x8fd2449dd24,-394552972802,8688451007,-1477214079,-97880878,9140067,-221445,726069,24608,-17057,-1681,254,53,-2,-1],[0x64824a6306b2,0x1648848c8e13,0x226a4ee27b2,-5783790655,-8746817888,-654793396,17885420,1122107,108255,-8340,-142,-10,1],[-1036751,165304,-18088,1146,-56,-2]],1984660859252911782818348892329582009399972531035564154254524416,0x19160ef3dd7687573b07dd6c4525548fd5d89dde70e0⟩
set_option maxRecDepth 100000 in
def dtD_7 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[529889979623,38258865981,1217798621,-124327808,-2063546,-171273,31930,86,-74]],⟨⟨0,0,1024⟩,⟨1024,-203,463⟩,⟨107,1024,-54⟩⟩,455801*2^45,1001475*2^43,510421*2^30,6,7,1⟩,.no),
(⟨pk2 290 53 [[529890059477,38020567840,1275352670,-115585701,-2159946,-230715,29574,334,-53]],⟨⟨0,0,1024⟩,⟨1024,-203,507⟩,⟨111,1024,-69⟩⟩,1001199*2^44,140739*2^46,1037057*2^29,7,7,1⟩,.no),
(⟨pk2 290 53 [[529890040703,37518433346,1303642628,-107072627,-2049956,-276415,26518,458,-34]],⟨⟨0,0,1024⟩,⟨1024,-203,561⟩,⟨116,1024,-90⟩⟩,69803*2^48,316971*2^45,526765*2^30,7,7,1⟩,.no),
(⟨pk2 290 53 [[529890140372,36734373856,1298690997,-99417304,-1778525,-305858,23401,482,-21]],⟨⟨0,0,1024⟩,⟨1024,-202,628⟩,⟨121,1024,-123⟩⟩,311635*2^46,713905*2^44,133783*2^32,7,7,1⟩,.no),
(⟨pk2 290 53 [[529890069759,35658485592,1258711961,-93051859,-1397412,-319338,20675,444,-14]],⟨⟨0,0,-1024⟩,⟨-1024,-202,-714⟩,⟨-127,1024,180⟩⟩,173785*2^47,805135*2^44,33977*2^34,8,8,1⟩,.no)]
set_option maxRecDepth 100000 in
def sD_9 : SU := ⟨⟨⟨pk2 290 53 [],2^64*pk2 290 53 [[0xded6befa5017,-0x137c289d40f,-17252874406,4433660603,-146389652,13467503,-837434,-1170,3131,-105,-9,2,0,1],[1717278515,93185197,7747186,-517072,-454,-848,77,-1],[6427,1005,106,1]],2^63*pk2 290 53 [[0x26284227f412,-454941331704,-4647350440,1537785938,-57575310,4736767,-292215,-72,1181,-49,-3,1],[583466592,28545537,2422644,-181629,822,-216,23],[4181,547,58]],0x300445ac80a5f91ce,0x391aa28a28a29,0x1e3729d13834b6f05⟩,⟨⟨0,-654,0⟩,⟨1024,-1024,-202⟩,⟨165,-621,1024⟩⟩⟩,2^125*pk2 290 53 [[-0x2758cd83c5d72dec654137,-0x350c753c29617fbd8faf6,-0x1bbfb15ad82616577611,0x2cde88e4c828d8298d5,0x7b1100b77d9aa94ad,0x669c3f1ab6266dfa,-0x183ad105e48bab0b,0xabc143d9898a8e,-0x909a529a1efac,0xbed1b8f4841f,-0x89fdb5a3c8d,302641504695,-8717646735,71397969147,5955152008,227530209,-15667012,-852855,-295366,-88950,-562521,-30832,12118,-454,-345,34,10,-1],[0xbe1da2dafc6c72c32,0xf494c25ee7ff1bb0,0x11a5dc1588c9e569,-0xded538240acea5,-0x5afa69269fd91,-0xb186f9c94e52,0xfa929bc81e7,-414734869604,39311209455,-3122386784,-103121343,7714702,-43707,790410,36222,-15853,-1646,252,53,-2,-1],[0x14a76fc87138b,0x44adf96b7de7,0x7af2c100a75,177106179825,-13727889681,-2085266882,-14757045,450088,465192,-5476,-112,-72,1],[-1036751,165304,-18088,1146,-56,-2]],2199941763817439342559877368625050220741067499792829464637865984,0x2e07cd4ca9e862ed2312be9a9adace6e8694e899fbd0⟩
set_option maxRecDepth 100000 in
def dtD_8 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[529889949069,34290105986,1184476356,-88126961,-952534,-319111,18550,378,-12]],⟨⟨0,0,-1024⟩,⟨-1024,-202,-833⟩,⟨-133,1024,292⟩⟩,789679*2^45,462329*2^45,552267*2^30,8,8,1⟩,.no),
(⟨pk2 290 53 [[529890115294,32638035872,1079350177,-84486651,-476069,-308367,17028,306,-15]],⟨⟨0,0,-1024⟩,⟨-1024,-202,-1021⟩,⟨-140,1024,593⟩⟩,894559*2^45,530433*2^45,561039*2^30,8,9,1⟩,.no),
(⟨pk2 290 53 [[529890239323,30719911009,948987282,-81710877,14274,-290462,15972,238,-19]],⟨⟨0,0,-387⟩,⟨-1024,-202,-612⟩,⟨-147,1024,1024⟩⟩,1013375*2^45,154517*2^47,754043*2^31,9,9,1⟩,.no),
(⟨pk2 290 53 [[529889835559,28560918576,800733196,-79213568,509693,-268552,15180,178,-24]],⟨⟨0,561,0⟩,⟨-1024,539,-202⟩,⟨-155,1024,1024⟩⟩,582993*2^46,528431*2^31,180309*2^47,9,1,9⟩,.no),
(⟨pk2 290 53 [[529890916701,26192024174,642850020,-76368134,1001960,-245483,14460,124,-31]],⟨⟨0,-654,0⟩,⟨1024,-1024,-202⟩,⟨165,-621,1024⟩⟩,335273*2^47,460487*2^31,843961*2^45,10,1,10⟩,.no)]
set_option maxRecDepth 100000 in
def sD_10 : SU := ⟨⟨⟨pk2 290 53 [],2^65*pk2 290 53 [[0xa5ee382110e4,0x514c3fded1f,450487249100,8717982263,-592815178,-132322700,-4229464,52610,33398,3544,210,6,0,1],[1875179751,234115197,27921955,1208796,50301,-4929,-487,-40],[12915,3318,564,56,4]],2^65*pk2 290 53 [[0x14ff5c050485,0x14581408e4d,133442245159,5509044191,47905400,-32595282,-2354524,-103004,5127,1234,114,6],[469246868,72489011,9831387,667554,38918,-381,-190,-23,-1],[5565,1504,278,32,3]],2,0x9fff293815cd48ed4,0x967a4d2c469e2860f⟩,⟨⟨1,0,0⟩,⟨0,1024,-200⟩,⟨0,236,1024⟩⟩⟩,2^125*pk2 290 53 [[-0x2677ceebb96bb8b0fee418,-0x30dfd2b1aba75f4d6b193,-0x133031c192ff280c8ac8,0x34300b3520f30e3ac02,0x59a3e4427d841812a,-0x7a71c11f90c77400,-0x25a72d2650f0776c,0xcd432d1808771f,0xdcbfab41f8393,0x265a354d5422f,0x4ff0de86072,-41817103129,-76904003629,164443532791,16991055488,1110666608,3232846,-1577978,-550619,-98034,-562543,-30781,12122,-454,-345,34,10,-1],[0x1531ff6893dbc98b18,0x28874eedf404e7610,0x40c712c2435d0b83,0x13fb71719498248,-0x165d572f2bbb5,-0x41593bf30f736,-0x2679aeb5e657,-0x2a64a09365c,254307194695,20269641454,1908839950,75609569,-644742,640253,85016,-3010,-164,353,55,-2,-1],[0x48ab3a6dd3065,0x1370a3eb56e98,0x31e66784ab7c,0x45d2e4d55e1,294053309088,4992653494,-845471243,-133831745,-7247783,-42632,49344,5505,353,8],[-1036751,165304,-18088,1146,-56,-2]],2139711372675782542667274256056620189622124115224507752457961472,0x6e172384c6f0dd5da7bcc41dc310f836539fea74a5c0⟩
set_option maxRecDepth 100000 in
def dtD_9 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[529890644150,23647353506,483689002,-72625311,1476463,-223682,13660,78,-34]],⟨⟨0,-421,0⟩,⟨1024,-1024,-201⟩,⟨175,-370,1024⟩⟩,785765*2^46,726703*2^31,1005379*2^45,10,1,10⟩,.no),
(⟨pk2 290 53 [[529888369999,20962300314,330980293,-67600018,1909366,-204912,12732,37,-46]],⟨⟨1024,0,0⟩,⟨0,1024,-201⟩,⟨0,187,1024⟩⟩,303517*2^31,229457*2^48,149755*2^48,11,11,11⟩,.z 362),
(⟨pk2 290 53 [[546669001199,67967853278,4847559828,11890688,-11559311,-1492635,-10188,3401,408]],⟨⟨1,0,0⟩,⟨0,1024,-201⟩,⟨0,201,1024⟩⟩,6,678991*2^47,555429*2^47,224,13,13⟩,.k 361),
(⟨pk2 290 53 [[546669018446,56877971427,2777988837,-160519007,-14146956,-678896,75371,5535,78]],⟨⟨1,0,0⟩,⟨-5,1024,-201⟩,⟨-1,217,1024⟩⟩,7,207721*2^49,694387*2^47,478,14,16⟩,.k 358),
(⟨pk2 290 53 [[546668594645,45607489791,1019704253,-252893249,-8714062,299883,111033,1925,-400]],⟨⟨1,0,0⟩,⟨0,1024,-200⟩,⟨0,236,1024⟩⟩,7,1033221*2^47,912409*2^47,769,15,19⟩,.k 352)]
set_option maxRecDepth 100000 in
def sD_11 : SU := ⟨⟨⟨pk2 290 53 [],2^67*pk2 290 53 [[0x3fd95e8b023c,0x425e8695396,347688337067,3785456221,-685163353,-107339315,-1948322,177150,30676,225,-188,-24,-1,1],[1084065890,206607899,28990089,2068716,87131,-5310,-872,-64],[12759,4400,920,122,11]],2^67*pk2 290 53 [[0xc4a886d66d0,0x1923935c21d,185242410957,9502138455,119266237,-51693745,-4461853,-171492,12763,1500,24,-13,-1],[410616371,103712827,17704289,1832417,129595,2531,-511,-77,-4],[7858,3103,738,116,13,1]],2,0x1c31f50d1ebf07460a,0x2373c1c497dd314c6d⟩,⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,369,1024⟩⟩⟩,2^125*pk2 290 53 [[-0x1f9a97a30d6980c28251c9,-0x1f3b585f5a6cb9fdb3f5b,0xa166f2bc307d2fbce,0x2bdc5e69c948b346c0b,-0x15fac9a7469304f7da,-0x1958678ec6be6380e,-0x5b75a1d02eded0a,0x32b50d478e62ed6,0xcbbe7e62fbf80,-0x2b2b798366b87,-0x5c45ed38c4fe,-0x3e03d5d86fa,142542300275,348925703610,29593818916,1076296530,-89067000,-3517348,-313073,-62962,-562611,-30991,12107,-454,-345,34,10,-1],[0x247af41de08a8ba1c4,0x57e550e557f9d4595,0x9bbc4250347290ca,0x58c023e0354c987,-0x6e151feee1e53,-0xc0b762f141713,-0x998a7b216791,-0x4892a7fe703,964514780410,27555929597,-5233157821,-1034478281,-58113668,1956306,664299,50015,1612,199,31,-3,-1],[0xde9d9a73d06b8,0x4674b0e4cd94f,0xd11247b40a30,0x16e4752f9e05,0x19b6602843b,11900744553,-7452631179,-626473582,2436467,2205798,71404,-24747,-3715,-279,-2,2],[-1036751,165304,-18088,1146,-56,-2]],1726120765977243899829535242953748084068798420868816554151641088,0xf7a40ae624b37877e49f3992d9e15adf51c5434f7690⟩
set_option maxRecDepth 100000 in
def dtD_10 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[546668475885,34250991672,-392152020,-274706114,876830,982343,86440,-3790,-597]],⟨⟨-1,0,0⟩,⟨2,-1024,-200⟩,⟨0,-259,1024⟩⟩,7,326365*2^49,315397*2^49,1111,16,22⟩,.k 343),
(⟨pk2 290 53 [[490507193251,21055896684,-1254717817,-218400021,9464459,1038338,24657,-6668,-376]],⟨⟨1,0,0⟩,⟨-1,1024,-199⟩,⟨0,287,1024⟩⟩,7,836553*2^48,914599*2^48,1325,16,20⟩,.k 331),
(⟨pk2 290 53 [[370726957810,9861035416,-1345817615,-128017643,11707530,644387,-18152,-5278,-83]],⟨⟨1,0,0⟩,⟨-1,1024,-199⟩,⟨0,316,1024⟩⟩,7,535451*2^49,80167*2^52,1218,13,14⟩,.k 319),
(⟨pk2 290 53 [[303817767998,4217053378,-1268354459,-73927196,11656968,338043,-34297,-3526,58]],⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,343,1024⟩⟩,7,20463*2^54,408243*2^50,1166,12,11⟩,.k 307),
(⟨pk2 290 53 [[258771042076,864135156,-1147019688,-38279628,10785373,115701,-38608,-2041,114]],⟨⟨1,0,0⟩,⟨-1,1024,-198⟩,⟨0,369,1024⟩⟩,7,787551*2^49,990215*2^49,1130,10,10⟩,.k 295)]
set_option maxRecDepth 100000 in
def sD_12 : SU := ⟨⟨⟨pk2 290 53 [],2^68*pk2 290 53 [[0x2a52dc5db3ba,0x35162d62003,261840785369,646225701,-636725173,-78383545,-169876,201626,20137,-1168,-223,-18,0,1],[932522680,200625044,28934526,2145382,78465,-6833,-969,-57,1],[14952,5585,1217,167,15]],2^68*pk2 290 53 [[0xab0fb54ffdf,0x1a46fba27bf,196394037669,9733913401,16938853,-62726281,-4566765,-92297,20182,1168,-80,-22,-1],[461588104,133450667,23985928,2608733,180527,2435,-896,-114,-5],[11765,5156,1300,215,25,2]],2,0x385f831c9ec1413821,0x47db41e163151e1d6c⟩,⟨⟨1,0,0⟩,⟨-1,1024,-196⟩,⟨0,492,1024⟩⟩⟩,2^125*pk2 290 53 [[-0x18aea8e5a348b8da03df38,-0x13399a0a547e106781b02,0x4c704930aebb76a34aa,0x1b02b09b9a1e22f5985,-0x1c279903243359d586,-0xbd7eaa06d7edb910,0x10afde7e538a6cb2,0x230a22150e43b49,-0x10df748b4b2581,-0x511b2877d54ea,-0x56c3c2d8e638,-0x1a142cce825,490652717257,576900462099,24271185565,-319305425,-92421809,9357889,-282418,-117419,-564705,-30754,12120,-454,-345,34,10,-1],[0x32b18e0880737dbbb5,0x81e21c89b1aee365a,0xe765b02dc188333a,0x84b1c9d5a5a4410,-0x2116e3182f9719,-0x133e3be5ad4bf8,-0xd42104088ab8,-0x212ce91c6db,0x18713b8445e,-40918413634,-15849627260,-1173171035,23565434,7349254,648845,28435,-50,167,40,-2,-1],[0x1ae1c4add1954e,0x8d4ce280be1bb,0x1abedc6180cea,0x2fac13786110,0x32f8b6c9b0f,-109589150329,-16135901318,193384648,97685321,-2352181,-593562,-35592,-1379,-72,13,2],[-1036751,165304,-18088,1146,-56,-2]],1332366965606516992667873766109576474265406567412117668267819008,0x189ee9e8d3965a47710ee023b139254e8bdde4f05e790⟩
set_option maxRecDepth 100000 in
def dtD_11 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[225815124000,-1281571484,-1018948258,-13856535,9632562,-40616,-37402,-916,126]],⟨⟨1,0,0⟩,⟨-1,1024,-197⟩,⟨0,394,1024⟩⟩,7,115137*2^52,591865*2^50,1116,10,9⟩,.k 283),
(⟨pk2 290 53 [[200419269084,-2713854727,-896620337,3237475,8422459,-148016,-33716,-108,117]],⟨⟨1,0,0⟩,⟨-1,1024,-197⟩,⟨0,419,1024⟩⟩,7,536861*2^50,347281*2^51,1112,9,8⟩,.k 271),
(⟨pk2 290 53 [[180120904324,-3692336394,-784097924,15324038,7251629,-219735,-29068,451,99]],⟨⟨1,0,0⟩,⟨-1,1024,-197⟩,⟨0,443,1024⟩⟩,7,308081*2^51,200411*2^52,1109,9,8⟩,.k 258),
(⟨pk2 290 53 [[163456084359,-4366902731,-682325338,23875042,6160887,-265483,-24225,826,78]],⟨⟨1,0,0⟩,⟨-1,1024,-196⟩,⟨0,468,1024⟩⟩,7,707901*2^50,926111*2^50,1106,9,7⟩,.k 246),
(⟨pk2 290 53 [[149479009914,-4829740852,-590971623,29865160,5164542,-292264,-19562,1064,58]],⟨⟨1,0,0⟩,⟨-1,1024,-196⟩,⟨0,492,1024⟩⟩,7,406259*2^51,526081*2^51,1104,8,7⟩,.k 234)]
set_option maxRecDepth 100000 in
def sD_13 : SU := ⟨⟨⟨pk2 290 53 [],2^69*pk2 290 53 [[0x1aaea2f909bc,0x24515c9473c,168122551371,-928308113,-445095541,-45690376,583981,126293,8554,-1173,-132,-8,0,1],[725367136,164262413,23622354,1712772,51491,-6553,-773,-36,2],[14730,5659,1239,168,15]],2^69*pk2 290 53 [[0x86961fc454d,0x1658cadf9c3,164442096174,7450230464,-79737110,-54777886,-3207734,-11153,17302,426,-109,-17,-1],[446328218,136527723,24781400,2677166,173559,606,-1038,-110,-4],[14216,6486,1659,275,31,2]],2,0x64fe650ce0be7cade6,0x829ab994631fbaa200⟩,⟨⟨1,0,0⟩,⟨-1,1024,-194⟩,⟨0,619,1024⟩⟩⟩,2^125*pk2 290 53 [[-0x11d823fb774ed2451bf2fb,-0xab09f0e8fc685a5a5e24,0x4773448f72aea969d72,0xdb09381db7201a0c23,-0x15df0f0a24a6cb0b3b,0x6879bbe19ccaf4,0x12171f08b0d58652,0xbee48890169621,-0x17efa262745eb0,-0x4e5acd21c2f2f,-0x392c33482d9b,66239513883,571929156377,816974765085,9295739989,-1268240978,14903427,18399085,-1147341,-159259,-561159,-30569,12113,-455,-345,34,10,-1],[0x41c8a1630de24f80e7,0xac4ce92ce987a3017,0x12f6d186d0a1ee047,0xa41aa60b9d3537a,-0x44333f1f7d20ea,-0x198d27b75faadd,-0xe5edf56cb0d5,0x13d31f03c3e,0x1d2a12146c0,-162192526072,-20057207155,-166621359,106054347,5045837,252673,24289,165,213,43,-2,-1],[0x2cdf271d8acb63,0xed60b8b632a91,0x2cb986e093ec8,0x4e699027078d,0x4e071a78fb4,-325070285253,-17414950806,2170067533,136820665,-16148593,-877727,36200,2850,-21,7,1],[-1036751,165304,-18088,1146,-56,-2]],953093071923221378140723743516202995131445174085665900000706560,0x24091376d52856563b40a911641bce3409322f3cbbd40⟩
set_option maxRecDepth 100000 in
def dtD_12 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[137557584857,-5140671176,-509284282,33963487,4264887,-305138,-15255,1204,39]],⟨⟨1,0,0⟩,⟨-1,1024,-195⟩,⟨0,517,1024⟩⟩,7,920951*2^50,599555*2^51,1103,8,7⟩,.k 221),
(⟨pk2 290 53 [[127269374080,-5340975083,-436449859,36649132,3459015,-307831,-11372,1274,23]],⟨⟨1,0,0⟩,⟨-1,1024,-195⟩,⟨0,542,1024⟩⟩,7,260107*2^52,170357*2^53,1102,8,7⟩,.k 209),
(⟨pk2 290 53 [[118263398919,-5457678401,-371480394,38256881,2740085,-302964,-7923,1292,9]],⟨⟨1,0,0⟩,⟨-1,1024,-195⟩,⟨0,567,1024⟩⟩,7,146929*2^53,193589*2^53,1101,8,6⟩,.k 196),
(⟨pk2 290 53 [[110329401252,-5512237181,-313651110,39048716,2102035,-292598,-4899,1271,-4]],⟨⟨1,0,0⟩,⟨-1,1024,-194⟩,⟨0,593,1024⟩⟩,7,664643*2^51,433667*2^52,1100,7,6⟩,.k 183),
(⟨pk2 290 53 [[103262327945,-5518379943,-262150422,39207862,1537527,-278168,-2277,1223,-14]],⟨⟨1,0,0⟩,⟨-1,1024,-194⟩,⟨0,619,1024⟩⟩,7,92385*2^54,970829*2^51,1099,7,6⟩,.k 171)]
set_option maxRecDepth 100000 in
def sD_14 : SU := ⟨⟨⟨pk2 290 53 [],2^69*pk2 290 53 [[0x20bd0d509049,0x2e36496986d,200924769462,-2492325557,-528311882,-48756107,1071317,113033,7117,-1491,-139,-8,0,1],[1067537751,246490397,34898404,2426050,58491,-10456,-1056,-40,3],[26398,10184,2205,292,25]],2^70*pk2 290 53 [[0x643d0e617ba,0x1131908a7a8,122938674834,4991206501,-110677896,-40088593,-1929604,12431,11179,25,-87,-11,-1],[397187024,124103388,22333534,2348478,140887,-951,-958,-88,-2],[15266,7044,1792,291,32,2]],2,0xac57d4d5cdd3f11500,0xdf6fd27789c83a5718⟩,⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,754,1024⟩⟩⟩,2^125*pk2 290 53 [[-0xb0ec7e33686a12f1d6d8f,-0x479af69e8549e9c56c8b,0x259d56c0b5bec2a97d4,0x4e7c6c2a5cab7d8bb7,-0xad6b926fd0fc646bb,0x3b7f57f0d496a326,0x926f0216642d88f,-0x8a342f1123758,-0xc41025bc54461,-0x49f96c5fd77cf,-0x3a1312aba578,-717533688648,407181521686,0x113c471567b,-15658430347,-1942533551,200834710,20887667,-2439595,-150849,-554677,-30755,12100,-455,-345,34,10,-1],[0x5256c6562e58eb82e7,0xd891ad90cfa0ffa23,0x176fdb201a1129639,0xbc39843841659e0,-0x680f68944b5088,-0x1efe8cea047f2d,-0xe6f696e943c4,0x2ea7ae3b50a,0x20a79b61086,-295400538542,-17696605515,1030506334,104491282,-1346077,203410,46835,-730,205,48,-2,-1],[0x4553777522c0d0,0x16be5be631d786,0x4395bdc0122bb,0x73128c80df1d,0x6cf0b69b15f,-626438856376,-6697908650,4728662008,51653178,-31985404,-173043,129242,1077,-238,7,2],[-1036751,165304,-18088,1146,-56,-2]],583613272385451084034677312120685694347146053326223184238739456,0x328f319cdeed3c655107c178717b0d1dae4e52e75df30⟩
set_option maxRecDepth 100000 in
def dtD_13 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[96938057443,-5488039884,-216366332,38886549,1040387,-260858,-29,1153,-23]],⟨⟨1,0,0⟩,⟨-1,1024,-193⟩,⟨0,645,1024⟩⟩,7,206235*2^53,545005*2^52,1098,7,6⟩,.k 158),
(⟨pk2 290 53 [[91233265324,-5428997223,-175684628,38193862,604429,-241523,1870,1067,-31]],⟨⟨1,0,0⟩,⟨-1,1024,-193⟩,⟨0,672,1024⟩⟩,7,917241*2^51,610239*2^52,1096,7,6⟩,.k 145),
(⟨pk2 290 53 [[86066374345,-5348183221,-139604853,37222375,224214,-220884,3446,970,-37]],⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,705,1024⟩⟩,7,1020083*2^51,686205*2^52,1095,7,6⟩,.k 133),
(⟨pk2 290 53 [[81359547344,-5250351503,-107657905,36041121,-105344,-199493,4720,864,-42]],⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,726,1024⟩⟩,7,567701*2^52,382529*2^53,1094,7,5⟩,.k 120),
(⟨pk2 290 53 [[77055394433,-5139636978,-79439587,34708305,-388872,-177818,5717,754,-45]],⟨⟨1,0,0⟩,⟨-1,1024,-192⟩,⟨0,754,1024⟩⟩,7,631177*2^52,843581*2^52,1093,7,5⟩,.k 107)]
set_option maxRecDepth 100000 in
def sD_15 : SU := ⟨⟨⟨pk2 290 53 [[0x872db9e8c3a1,8259,-14421,-10682,-14483,-9806,-3706,10359,-9901,-2377,2768,107,-532,1773,-47,-2],[8395,-5881,-7166,-9873,-1443,6632,-5665,2391,155,-449,-1,4],[5315,16444,14392,3281,367,-931,105,16]],2^70*pk2 290 53 [[0x139e5e986ef8,0x1c0598f5b82,115199508761,-2031730504,-283939430,-25931090,610853,44331,3948,-154,-4,0,0,1],[-129095098,-17904966,-1809339,-28901,3119,554,3,1],[728,128,21,2,1]],2^71*pk2 290 53 [[0x473925f8247,846356594663,85231433879,3105822380,-97034629,-26547108,-1123949,8594,6608,234,-1,-1],[-56739598,-12508600,-1687841,-104596,-1461,545,42,2],[475,124,22,2]],11803422,0x565680ddf9eafdd3fead5,0x99651281610940b441e97⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 53 [[-0x120938657eec997efb764dd89,0x187cffa6617a86e,-0x2ac239c03035735,-0x1fabaaaeaa2b601,-0x2af13adf6e9e27f,-0x1d1318592094f57,-0xafd385d7cf7524,0x1eb6c47bb0b0f50,-0x1d5b705b38de84a,-0x70c0b42be45110,0x834c340ddaa99b,0x50e125aa053ca,-0x193a5393c9545d,0x541b7b56a670a2,-0x2355062c44a93,-0x1b07b9fe4e69,0x5219a293291,272053501942,-52041113344,-1856483549,-9042681097,-509169939,199172870,-7500186,-5652916,557107,163847,-16385],[0x18e460b8c696ab5,-0x116fe6374f00395,-0x153f99f7dd7871b,-0x1d46214a2c9b211,-0x4476ee4c97291d,0x13a9f9c2810693b,-0x10cc3a819b3c780,0x7168a407296edd,0x75d5b9904e354,-0x154afa3b731fea,-0x116af910805b,0x34115f376cfa,0x1e47ddf2b6c,-0x107667cb63c,-40148828004,-2943485750,309194726,-4034010,710172,-30548,-8625,189,-57,-3],[0xfc26e898e0966f,0x30c132d8b78f6bb,0x2aabe168174f3d3,0x9bac1d0e48f64d,0x1163ad3fd0b69f,-0x2c28874c0aae6b,0x5006b10a0bf12,0xc0c8b5e35e79,-0x1280e21f1bb,-610632642777,14878762740,1656901716,-474584659,7963430,5501387,1017272,43772,-749,-384,-9],[-0x1c70ba183372c3,-0xdd53125eb364e,-0x39a4fae21d7ec,-0x971941f7f592,-0x10f6b7f2c12c,-299810503737,-49334513952,-12827345709,-2048079510,-95588070,2483653,474055,15689,-1399,-135,-34,-6,-1],[25408772862,12255494500,3353138552,596664115,76255537,4040297,362954,37052,7058,608,17,-1]],231862092403417272851980994362196692771653480511100838771425280,0x4458e99d29e8f602612432f265f62664c0a3efe5f5a90⟩
set_option maxRecDepth 100000 in
def dtD_14 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[73100417302,-5018955253,-54582063,33268474,-630610,-156230,6457,641,-48]],⟨⟨1,0,0⟩,⟨-1,1024,-191⟩,⟨0,783,1024⟩⟩,7,703627*2^52,933989*2^52,1091,6,5⟩,.k 94),
(⟨pk2 290 53 [[69440314563,-4889934203,-32757319,31753447,-834301,-135025,6962,529,-49]],⟨⟨1,0,0⟩,⟨-1,1024,-191⟩,⟨0,811,1024⟩⟩,7,770133*2^52,514859*2^53,1089,6,5⟩,.k 81),
(⟨pk2 290 53 [[66014703678,-4752715003,-13684844,30182491,-1003019,-114433,7252,420,-48]],⟨⟨1,0,0⟩,⟨-1,1024,-190⟩,⟨0,841,1024⟩⟩,7,843643*2^52,568629*2^53,1087,6,5⟩,.k 68),
(⟨pk2 290 53 [[60918170978,-4469947330,2552822,27730576,-1103151,-92089,7125,308,-45]],⟨⟨1024,0,0⟩,⟨-521,1024,-190⟩,⟨-31,871,1024⟩⟩,20,57697*2^56,627425*2^53,1049,6,5⟩,.k 56),
(⟨pk2 290 53 [[53587086354,-3994197738,14290213,24209401,-1107157,-69165,6506,68,-33,61,-3],[-67071660,-3447501,-330550,18153,54,42,-2],[181,13,2]],⟨⟨1024,0,0⟩,⟨-516,1024,-189⟩,⟨-31,900,1024⟩⟩,2424232,257559*2^54,709131*2^53,963,6,4⟩,.t 45 0 111)]
set_option maxRecDepth 100000 in
def sD_16 : SU := ⟨⟨⟨pk2 290 53 [[0x7b8007bb79630059,608107593,775255658,800465397,1052242707,-182849663,-96020235,-648350246,957571676,-470044465,631178507,126994293,-19707072,111608310,-3407333,-104568,26536,891,-202,-10,-41],[-16655798,959696941,-31055247,109414839,-426764556,460419917,6277490,160535458,9426323,-26970703,-85493,255323,9220,-5035,-184,-13,1],[-1025398123,-1147110816,641983924,187828463,26944416,-56214920,6341528,951257,-6005,-2711,65,7,-2]],2^71*pk2 290 53 [[0xa199eabc619,980137332776,58605871713,-1054372692,-145388548,-13040208,313346,22495,2009,-83],[-65708236,-9109488,-916789,-14339,1595,281,2,1],[366,58,10,1]],2^72*pk2 290 53 [[0x25af1e4b1f1,442459178242,44311578022,1586518738,-52106627,-13773605,-571582,5098,3425,117],[-29662387,-6506300,-874272,-53677,-711,283,22,1],[245,61,11,1]],769362056742,0xa820ae953e7654963a80a,0x10226be71aabfe9e996681⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 53 [[-0xda09102baae0abb987162b3f,0x1e1d0e5c57fcc9c,0x26640356097dc87,0x27a3999d0616925,0x341b699c2a20f48,-0x90e02113faf793,-0x4c142b318a6867,-0x201b379cd331b2c,0x2f6b418b1d8b9e4,-0x1746d001dd367fd,0x1f418769e2b3fe9,0x649ec2ca2e2829,-0xf9d43a6d86b38,0x586df5d8f5ee6e,-0x2b31f7d02ee70,-0x1535bdcad007,0x561e657409a,198676390569,-45047085040,-2236307873,-9038502329,-507301617,198910666,-7473326,-5653036,557109,163847,-16385],[-0xd325cb77572d5,0x2f8632c27756edb,-0x189b0f6205e439,0x56b10cc612c145,-0x152225d02c2b4e5,0x16cccd0a060363d,0x4f949d7b232a4,0x7f320cb53e60d9,0x777fa907a787a,-0x155e935ccdf0ef,-0x11573ff0417c,0x33c9c0ce4e63,0x1dec39ec3c8,-0x10573a80987,-40991715609,-2861608008,305027086,-3922382,737802,-30859,-8607,188,-57,-3],[-0x32c719b26b225e3,-0x38ce11434d45e5e,0x1fca82b51b9b514,0x94d1ffbbdaf99e,0x15593e622f5f85,-0x2c8a4c150d4ead,0x50647111f17b7,0xc0f27afe84f9,-0x137d2fd20ca,-604562097278,14564345364,1662834246,-472744457,7754537,5501820,1017251,43771,-750,-384,-9],[-0x1c6a597c1d4597,-0xdd17bf8782f35,-0x399be4ca048f7,-0x970c639835bc,-0x10f4a00d1764,-300559102288,-49289169017,-12830559140,-2047981100,-95562757,2483515,474078,15689,-1399,-135,-34,-6,-1],[25408772862,12235681706,3349855794,596125069,76206144,4015418,362956,37048,7058,608,17,-1]],175184692039582693194606498165542476147323207451040403387580416,0x4a67f52fcfbff1c108110f2c3051a68e08a06e0f74b50⟩
set_option maxRecDepth 100000 in
def dtD_15 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[8109681858,-907902509,47331867,1741099,-485394,45502,-2511,26,13]],⟨⟨1024,0,0⟩,⟨0,-189,-1024⟩,⟨0,1024,-131⟩⟩,11656,658017*2^54,458779*2^54,157,5,1⟩,.no),
(⟨pk2 290 53 [[8042764978,-897553839,46476440,1756726,-479956,44594,-2428,22,12]],⟨⟨0,0,-1024⟩,⟨189,-1024,0⟩,⟨-1024,-131,0⟩⟩,711933*2^54,233033*2^55,138277,5,1,155⟩,.no),
(⟨pk2 290 53 [[7970004719,-886635676,45603111,1769690,-474168,43671,-2347,19,12]],⟨⟨0,0,1024⟩,⟨-189,-1024,0⟩,⟨1024,-131,0⟩⟩,385133*2^55,473469*2^54,1588186,4,1,153⟩,.no),
(⟨pk2 290 53 [[7896646084,-875735757,44742427,1781147,-468347,42761,-2268,15,12]],⟨⟨0,0,1024⟩,⟨-189,-1024,0⟩,⟨1024,-131,0⟩⟩,820357*2^54,961979*2^53,17674304,4,1,151⟩,.no),
(⟨pk2 290 53 [[7815539599,-864064469,43854248,1789488,-462074,41828,-2190,12,12]],⟨⟨0,0,-1024⟩,⟨189,-1024,0⟩,⟨-1024,-131,0⟩⟩,436853*2^55,977259*2^53,190590464,4,1,150⟩,.no),
(⟨pk2 290 53 [[7686941850,-847257135,42720072,1785369,-453020,40646,-2100,31,11,-10,1],[353913,-29557,2446,-146,3,1],[0,-1]],⟨⟨0,0,-1024⟩,⟨189,-1024,0⟩,⟨-1024,-131,0⟩⟩,232631*2^56,496391*2^54,2023114752,4,1,148⟩,.t 34 0 111)]
set_option maxRecDepth 100000 in
def sD_17 : SU := ⟨⟨⟨2^1*pk2 290 53 [[0x14c1078fe4a9d6c1656a,0x9577fe75dc2,-0x3694b4d4bf1,0x65040f77752,-0x88b04dd9780,0x966bdf3fee9,-0x302fe7f6378,0x74a8d61511a,0x7824881f8ea,0x8505e72a6e1,-0x3ea595086fb,542869391160,-233579397109,0x11e96f36fe9,-37335261721,-1152303041,292239082,9756118,-2222986,-110410,-446347],[-0x35156132ce6,-0x601304cdab3,-990184176601,0x741e6cdddc2,0x6fd5d84545b,-0x9e38e9e49ac,0x11ab9020253,0x1afec559a1c,101460498107,-297498987711,-782059278,2812735522,102614787,-55465440,-2029188,-141168,15043,-194,36,-2],[-174947880123,-0xa2c6f1ba7fc,0x6b155cef14a,0x1ed15d1258a,288871796876,-618089149738,69805220493,10475674745,-65830048,-29882594,720078,82096,-23367,383,272,50,2]],2^72*pk2 290 53 [[0x52f395de46e,498062547710,29760111541,-545046784,-74240137,-6556320,160645,11384,1017,-42,-1],[-33390027,-4626253,-463956,-7112,816,140,1,1],[188,30,5]],2^73*pk2 290 53 [[0x13d325e381c,230301342723,22948541016,808448681,-27753620,-7119841,-290020,2930,1768,59,-1],[-15439362,-3371028,-451278,-27471,-344,146,11,1],[128,32,6,1]],0x441339fe66e012,0x130bdf7a9aae9b80658d4c,0x1b9d37d1c3af2ad8a130b4⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 53 [[-0x99e847a65d1533bd05687dd1,0x2e2f3ada6406a62,-0x10dd70c8a3f9e1f,0x1f3686a8f320a7d,-0x2a3c4ea1a7bd641,0x2e7a9605f7c233c,-0xee3af1adc6208e,0x240bf73983460f1,0x251f7dd980e8361,0x291a5982eea16bc,-0x135b77f66368d76,0x270e3019b4d071,-0x10cde6cef89cae,0x588dba4fe1440f,-0x2af9d5b8ca0b7,-0x1538e948d19e,0x561db6f29b1,197561717602,-45015536745,-2235804685,-9038535647,-507294880,198910900,-7473343,-5653038,557109,163847,-16385],[-0x1066fefdfccd236,-0x1dafa3b7f5002ba,-0x473c849e4f30d6,0x23e132ae0759a81,0x228e5d4e214860f,-0x30e3a7668ef840d,0x575bd8227db49a,0x8575db46a2b70b,0x74ca0da392fd2,-0x156720b7fc3b23,-0xe674680ec32,0x33cd90d3169d,0x1e3cfa5dab8,-0x10582920afc,-41091134262,-2858651143,304624180,-3921231,737715,-30870,-8606,188,-57,-3],[-0xc961142399d41,-0x324bf2667811ef0,0x21167b882968818,0x985be0b7c8e3e5,0x14c83cfe3bb2ce,-0x2c77885d7974d4,0x5059fa560fa15,0xc0ef02a262e8,-0x136609ca36a,-605123561849,14581602157,1662446855,-473180767,7762291,5501604,1017225,43773,-750,-384,-9],[-0x1c6804b5e3c496,-0xdd17f384ecfb9,-0x399abdadc2bf4,-0x970b07ba75bb,-0x10f4c2093858,-300468558088,-49295201691,-12830275114,-2047978383,-95563302,2483553,474077,15689,-1399,-135,-34,-6,-1],[25428789006,12238833432,3350399872,596177334,76205669,4015466,362957,37048,7058,608,17,-1]],123659782619152026532372389331591731259097257281422541585383424,0x5421f858c51d986f259bb8ed2b43ef0d0e6f47075d890⟩
set_option maxRecDepth 100000 in
def dtD_16 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[8506372122,-934564226,46801587,2004339,-499595,44449,-2265,6,13]],⟨⟨0,0,-1024⟩,⟨189,-1024,0⟩,⟨-1024,-131,0⟩⟩,279769*2^56,863435*2^54,751339520,6,1,177⟩,.no),
(⟨pk2 290 53 [[8436653196,-923816423,45931351,2016994,-493684,43520,-2185,3,13]],⟨⟨0,0,-1024⟩,⟨189,-1024,0⟩,⟨-1024,-131,0⟩⟩,307497*2^56,438575*2^55,186183*2^16,6,1,170⟩,.no),
(⟨pk2 290 53 [[8361741898,-912588415,45049467,2027020,-487479,42582,-2107,0,13]],⟨⟨0,0,-1024⟩,⟨189,-1024,0⟩,⟨-1024,-131,0⟩⟩,337973*2^56,445541*2^55,338499*2^19,5,1,167⟩,.no),
(⟨pk2 290 53 [[8286093850,-901370298,44180369,2035500,-481246,41660,-2031,-3,12]],⟨⟨0,0,-1024⟩,⟨188,-1024,0⟩,⟨-1024,-131,0⟩⟩,182855*2^57,906631*2^54,587025*2^22,5,1,166⟩,.no),
(⟨pk2 290 53 [[8141207393,-882746236,42964198,2025329,-471032,40401,-1941,13,10,-7],[305372,-24342,1943,-113,3],[1]],⟨⟨0,0,-1024⟩,⟨188,-1024,0⟩,⟨-1024,-131,0⟩⟩,395675*2^56,115129*2^57,7829*2^32,4,1,162⟩,.t 24 1 111)]
set_option maxRecDepth 100000 in
def sD_18 : SU := ⟨⟨⟨2^58*pk2 290 53 [[16028173931,21291,2750,182,0,7,1,-13,-3,4,2],[-237848,-7510,-971,74,1,0,1],[2,-2,1]],2^72*pk2 290 53 [[0x55270085777,506227578523,30220431054,-563392766,-75788432,-6594659,164962,11492,1025,-42,1],[-34162141,-4717614,-471577,-7024,837,144,2,1],[192,30,5]],2^73*pk2 290 53 [[0x14dad253b14,239737631735,23768099684,823634051,-29533114,-7359982,-294138,3320,1821,60],[-16178400,-3510460,-467957,-28201,-332,153,12,1],[134,33,6,1]],0xf0c70b6fea0eaa3,0x5d979eeb69bdc602409,0xa928dc29250c00ff080⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^125*pk2 290 53 [[-0x16561a46e446b88ff7473,0x23bad00443a62b4,0x49d6f09ac83092,0x4e125627429d9,-0x10d17396852,0x31b6a4e40338,0x4ffe46434d4,-0x5c22ba7a3934,-0x1207d6dc6bdc,0x192b577c8909,0xc4f3e90c40e,0x2c3ca6ad631,-114820240473,0x161c5ed6016,-46412448267,-1469185882,362386024,12071605,-2739810,-136649,-551674,-30961,12141,-456,-345,34,10,-1],[-0x18f236146552317e,-0xc9a47031daecf0,-0x1a127ec7fd2645,0x1f9d4457bce64,0x8079e7b561a,0x1d5f4f28fd7,0x543bca8c2c3,0x27fa546f519,101479381226,-367764689697,-1026171028,3438225630,125858853,-68643996,-2508388,-173139,18552,-232,45,-2,-1],[-0x13c2ede9eb3,-0xd146f3c3257,0x8842e3c7640,0x25420bd3d51,359797556834,-763444533748,86175854895,12949537025,-81510363,-36938044,892848,101562,-28852,475,336,62,3],[-487728398913,-237373669515,-61846383680,-10136641984,-1137892075,-18337789,-3008618,-783063,-124998,-5833,152,29,1],[1552050,746999,204492,36388,4651,245,22,2]],71786311070764067413482074171378999029840479539773134042300416,0x5f6a9cf26677d5baf68143b32410b032ef50c04d69460⟩
set_option maxRecDepth 100000 in
def dtD_17 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[8216839868,-888055207,42921707,2069114,-473563,40273,-1908,-8,13]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,557679*2^25,312059*2^56,452435*2^56,176,2,6⟩,.no),
(⟨pk2 290 53 [[8154376101,-878463004,42160005,2077629,-468107,39458,-1841,-10,12]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,557197*2^29,644095*2^55,124319*2^58,170,2,6⟩,.no),
(⟨pk2 290 53 [[8091412771,-868890286,41409317,2084919,-462637,38657,-1777,-13,12]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,1013039*2^32,83089*2^58,546561*2^56,167,3,5⟩,.no),
(⟨pk2 290 53 [[7962331539,-852323835,40338719,2073836,-453429,37551,-1696,-4,9,-6,1],[233817,-17914,1388,-80,2,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,439203*2^37,348439*2^56,36959*2^60,163,3,5⟩,.t 16 12 111),
(⟨pk2 290 53 [[8246060798,-879856410,41351427,2170391,-467642,38401,-1711,-18,11]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,896465*2^36,91325*2^58,639797*2^56,182,3,5⟩,.no)]
set_option maxRecDepth 100000 in
def sD_19 : SU := ⟨⟨⟨2^69*pk2 290 53 [[23196232587,-8370,-343,57,4,6,4,-7,-1,3,1],[-174195,-5737,-702,57,3,-2,1,1],[3,-2,2]],2^73*pk2 290 53 [[0x2b73d9a5c44,256410147104,15292420195,-289152172,-38498893,-3313702,84319,5795,518,-22],[-17242004,-2382764,-237542,-3491,425,72,1,1],[98,15,3]],2^74*pk2 290 53 [[745672879555,123726593761,12217179083,417798209,-15497415,-3777345,-148651,1825,934,30],[-8322260,-1800660,-239382,-14337,-161,78,6],[69,17,3]],0x7c20ab1f66924d745c,0x7c7e1703b7d74428f84,0xdd70d95cef48dd66dd5⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩,2^125*pk2 290 53 [[-0x98519f9444ff608f8fb7,-0x9b478ae99f4d2e,-0x65b2332f054c6,0x10f8ee052e4f0,0x144af34f951d,0x1ab4c9da3844,0x1381ef3abf84,-0x200cce8a5abc,-0x3b476629367,0xf58ffb0b515,0x3401bf8279b,0x20382df3fbf,-124043076626,0x1620e9aa214,-46184967922,-1474136023,362231203,12066158,-2741828,-136489,-551526,-30977,12142,-456,-345,34,10,-1],[-0xc9fd03848e585e6,-0x6a715050102be5,-0xd083c95a5edad,0x10ded28ebf5e1,0xd28176ed336,-0xba659a311c2,0x65f78be0f8c,0x2a791bf0607,88483263951,-367312929541,-871464518,3434061722,127341464,-68671778,-2514102,-172759,18506,-231,45,-2,-1],[0xbbdaa0ee94e,-0xb920e125aa3,0x8bdbcdeb32c,0x24a19b4bd9b,361654944344,-762699097560,86074420670,12955054506,-81331683,-36980370,894644,101514,-28866,476,336,62,3],[-487633340643,-237378094204,-61843092326,-10137048232,-1137868270,-18336594,-3008797,-783054,-124997,-5833,152,29,1],[1553296,747194,204524,36388,4651,245,22,2]],30595909698089925891331452646208080779780231068008712165654528,0x6a63047e55ea66d41e774806a8cb321765a18ebb51700⟩
set_option maxRecDepth 100000 in
def dtD_18 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[8224899001,-874747877,40818038,2187252,-464450,37802,-1658,-20,11]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,986237*2^40,191679*2^57,692885*2^56,176,3,5⟩,.no),
(⟨pk2 290 53 [[7308654889,-774921093,35916059,1961951,-411022,33168,-1434,-10,11,-3],[169579,-12603,954,-54,1],[1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,985383*2^44,803817*2^55,374829*2^57,153,3,4⟩,.t 10 21 111),
(⟨pk2 290 53 [[6018995131,-636500452,29330739,1628388,-337292,27030,-1153,-17,8]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,381891*2^46,421357*2^56,798409*2^56,131,3,3⟩,.no),
(⟨pk2 290 53 [[5702509910,-601664552,27587112,1552859,-318563,25371,-1069,-13,7,-2],[83006,-6050,452,-25,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,751361*2^48,883493*2^55,209261*2^58,122,5,3⟩,.t 7 25 111),
(⟨pk2 290 53 [[4123209492,-434253113,19833525,1128353,-229763,18213,-761,-13,6]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,499723*2^50,955883*2^55,877549*2^56,89,4,2⟩,.no)]
set_option maxRecDepth 100000 in
def sD_20 : SU := ⟨⟨⟨2^34*pk2 290 53 [[0x178b56362751b52719fc,-0x4a3d134b5d3,772123689940,0xc82eca4d621,0xc9734a59f81,0xdaf00beabfa,-0x8e167484646,-189388437342,0x24e8cc17af9,0xa7128f8e0e9,-0x213bbba4c5d,0x161e25eb8a7,-107682230906,0x1391729a614,-34378297054,-1888218378,318881780,16454731,-2978960,-103170,-487552],[-0xb71ffd5698c,0x9db45c7b654,-0xf58502d714,-0xbd608408a2a,0x307981d89cc,0x60dee33d6e3,0x8f2890a2bca,0x2b705cb7db5,70078799348,-325361362193,-2232870136,3127982613,129394289,-62394146,-2407687,-148515,16284,-184,46,-3,-1],[250560588609,-0xb32d633ec48,0x7c392fba986,0x208432d2aac,330974597383,-673698712720,72798690056,12018071080,-36881097,-38567429,1006579,98864,-27184,472,299,56,3]],2^76*pk2 290 53 [[365792439478,32546794309,1914209812,-37292264,-4732375,-426172,11191,729,62,-4],[-2181930,-298220,-29903,-428,53,8,-1],[12,3,-1]],2^74*pk2 290 53 [[761415813589,126258707339,12421541904,421281511,-15908362,-3843316,-149336,1927,947,30],[-8464361,-1826709,-242586,-14472,-159,80,6],[70,17,3]],0xf58796d8f4721000000000,0x111cdc8987c44dc07d43400,0x58e3b1ffbafb5b31956800⟩,⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩⟩,2^111*pk2 290 53 [[-0x669ada6f00459a509ae078b,-0x143873c039aef9a,0x30f726ccac7bf0,0x3686320cc7c4f12,0x36de948ecc6a52c,0x3ba1ec79f69e042,-0x26b362efd60bd48,-0xc02a74865a9bf,0xa0d96b39456c9f,0x2d8181d4394859e,-0x90d44dfa44f6e9,0x606360ceac8403,-0x6d42eb51cabd9,0x5546f09eb78552,-0x22e1e8d0b5e76,-0x1ea790874fd1,0x52d4b61baaf,293719860567,-53174972316,-1841603887,-8702886136,-545377010,200837033,-7393420,-5671449,558659,163765,-16384],[-0x31e0cd065a9b37d,0x2af44df57848e9d,-0x42df67fac4504a,-0x3394bd52419bdec,0xd3400e214e2d42,0x1a628661cd66870,0x26fe0bdd178de45,0xbd4e0567d00458,0x471b446f6e868,-0x14a2200bfe8f95,-0x243ff5f7dc43,0x32c81c02926a,0x219c58132e8,-0x1035078198b,-42977635541,-2651018639,290668478,-3285138,815892,-51021,-11873,-294,18],[0xfe3c2ec13264e,-0x30cd8a869e3e079,0x21d5c175d5571b7,0x8db478507d0e6d,0x14fd410926b7c3,-0x2ab941dee7cdcb,0x49ddc542b1861,0xc31beca34bc8,-658334131126,-688435449986,17967606653,1764744001,-485234298,8421502,5345210,990795,50948,201,-173,55,-7],[-0x1c5f3aefe897f3,-0xdd0e73b8d7bbb,-0x39981593a45d9,-0x9710b579d5a5,-0x10f4bed4d46a,-296872676706,-50020392050,-12822336651,-2046872988,-95703934,2503716,474874,16464,-11],[25449201664,12242026496,3350921216,596180992,76201984,4014080,360448,32768]],5152490950017878021245000857426713118785443536899683169337344,0x85bec28abfe1e92b7d0270b37dbbbe133b1baffabd5f0⟩
set_option maxRecDepth 100000 in
def dtD_19 : List (SF6 × Ev) := [
(⟨pk2 290 53 [[3631956676,-382060013,17406919,996786,-202046,15968,-665,-9,5,-1],[54726,-3951,293,-17,0,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,31777*2^56,509927*2^56,907031*2^56,77,8,2⟩,.t 5 28 111),
(⟨pk2 290 53 [[4116823136,-432852243,19706904,1130319,-228836,18075,-750,-13,5]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,476191*2^53,18075*2^61,7313*2^63,90,15,3⟩,.no),
(⟨pk2 290 53 [[3605370619,-379443967,17335576,984032,-200619,15926,-669,-9,5,-1],[54456,-3930,292,-16]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,982435*2^54,45783*2^60,61335*2^60,78,28,4⟩,.t 3 31 111),
(⟨pk2 290 53 [[3869876414,-409505373,18991375,1031541,-216753,17559,-767,-7,5,-1],[27453,-2023,153,-9,1]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,462737*2^56,284625*2^58,1045179*2^56,88,36,7⟩,.t 2 33 111),
(⟨pk2 290 53 [[3920788871,-422303729,20523550,960270,-223861,19322,-948,1,6],[28311,-2212,176,-11]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,662915*2^57,501761*2^58,583501*2^57,93,51,14⟩,.t 1 34 111)]
set_option maxRecDepth 100000 in
def fD_21 : Sf := ⟨⟨pk2 290 53 [[0xffffffffaa0e14cb3fdb75c3e838,-0x81e1f7ae4736f3346a9a,-0x37a0fcb1728224061526,-0x5250a47b5752742bbe31,-0x6630133cc8206be45d30,-0x1cd41de105ffed21d04c,0x5a9ccb753d1af654a6ce,-0x2c829449d6ddf0f3a0d2,0x225d26ddc51b9ee6305a,0x6f847a2ad4af8b0fbf98,-0x2e600360e4131ce7d81e,0xcf95122059920475e2f,-0xfc603815d8f2d2ba16,0xce27a9fd2731a17cc0f,-0x462fae040fea6a1d2b,-0x6001cbb95ba50a7ee,0xcafc513e7744cee7,0xd6c0d2d5598c37a,-0x235be36486748b2,-0xc7e47d35b7332,-0x4e863ca55fef1d],[0x5df0a453abe90e948906,-0x40b16a34131e94255e74,-0x7f9354fce1247740401a,0x53b1744c36326f0901a6,-0x4eaded7c11ad602b64b6,0x136e092a8ff185a31133,0x5c596c6d4175a7f1eb0e,0x1d56acb0704ee5308c2c,0xc22f5ad3fcdd80bf05,-0x320421d7e3f94866ae8,-0x8bf12d574f63488bf,0x7e7be0f626cfc6f70,0x598d9e0e01ef196b,-0x2821a5d614777ae4,-0x19a92022c285237,-0x178f6ebaf2eb82,0x29f16e882dcb4,-0xf8608a508d7,-572552084638,-230150422097,-23714768998],[-0xefecc75e3c7f0e1deeb,-0x72bdd435f2bcfe9189a8,0x4c1e2f539936311d7470,0x164c080f56fae9c19c42,0x337d7a56c6524a603da,-0x673937dd463ca5ae0eb,0xab780cb85c4241aebc,0x1ec2a48e0153225241,-0x5be565aba2302b5,-0x1b7c4b147b2331b7,0xc835b483dc358d,0x100aa50ac97a1c,-0x49838ddc82ca4,0x11c0e9bc9020,0xd031b352f38,0x265e2885fd6,162594831607,-29935549861,21426999524,-5723483925,229078273]],pk2 290 53 [[0x506c52198fb61551e1c3a5ad7520b,0x7b2d6e3885c963ae2b5558ed43f3,0x70b343023ac8939cdf760b72b85,-0x2445bfa736d04d579b944c01b9,-0x44aee9e8d65409bea1101dbc4,-0x6e58c37743c0058c0732e20d,0x3280874b6008e85a4d1aed1,0x2a41013e33b6e6d3a09bc0,0x3899669af6c7cc0566136,-0x51fb2867b2c477d09cb6,0x11afa3be7092d142e18d,-0x423515918ad62e9168c,0x67ec6d2f124f971de6,-0x3fe97def46572c987a7,0x2b50f070d04e8f8ce4,0x2a7c8afc79ecd922,-0x48d480fbaccf46d9,0xbdf159a1ef9bcb,0x553f36df7f9de5,0x4841d58c7b07c,0x185e1a0cd7ad3a],[-0x21d2efd4c9dd730c3317bcb44,-0x4833b917fb305f97a65746e9,-0x76002fe4e3ee9cc6a40c67b,-0x19cb4a0ab30a35f18bcdba,0x375828a83ab15be13c1b8,0x7ed3f14681018554f6fa,-0x2bee0d93d241c0f0a1cb,-0x887b000db690da45543,-0x13734a2e1208842554,0xf5b83fecebd6c13fbc,-0x298da762f582156b6,-0x22f82b243e7e5ff92,-0xc659838478e95ee,0xb368c1e010b6a14,0x4ba7ff1caada65,0x7f2123dc8d394,-0xc3ec54dc3da4,0x700ea495b94,713931220718,7192080401,20782717465],[0xc6d91c168231ad71f6f9,0x52eac5af786fd972b775,-0x2780b6cf84133325d4d4,-0x66995176e38d287fa18,-0xe0163a83024d1e038b,0x2019d222a2be8a24e2a,-0x401df276c01e735e03,-0x7c25d579393e28320,0x2832c2b2eaa536d6,0x3cc626083e3f2e4,-0x2e127837b5035c,-0x156039c700026,0x12a305df0ac47,-0x7490efd1ffb,-0x3e599c1215e,-754147418592,-36547798905,13464312367,-9268173454,2489422352,-116129758]],pk2 290 53 [[0x2c41dd3a0117a6d37dee995dee7e2,0x763de7cf72f0091db9b40aec72ec,0xb98d49a0cb39251599a2aceae23,0x6494c0ba72e5610b389c3f4409,-0x3ca7f215fc9e5fff231978b37,-0xec18217b00c35180550b161a,-0x912095fef93b3e4fb5480f1,0x1de84bf789d72a14b43d19,0xececa05585082fcfd9def,0x77ca7601d0badda7d5be,0x5f08a69de099b51d53,-0x337c5ab558a30a9e53,0x283b0cca79a1b9d1c,-0x1aad9c687e27812ce2,0x1b49d7ef5ccf8e48a,-0xd3852513d69a9fa,-0x1c40e3c33d5bb29,0x2621c6a1ec54e8,-0x1753b1000c7c4,0x49750b7988d2,0xa068d1f4b0aa],[-0x2077f7d2196830ab1f240b486,-0x6fcc856ec0137710d465f1a5,-0xedc6dfe2af2b09c1944064b,-0xe27c23e0ea8bfe3dff7263,-0x278dbaed9eaf051085597,0x13f8eabdc180f6d0d411e,0x163b1a7d2e59f12b5abc,-0x2538e57a71282d3beb,-0x1bfd19898933c9b78,0x6648adc1fa00ad98e,-0x337a6de787b01c22,-0xc339c2457baad24,0xc5f7f378f8d9a,0x401bd28b02e5b4,0x106736d54c39f,0x392265728976,-0x51adebdd913,311795117568,32788901502,-3413064981,814643061],[0x118dace9a50e0a8c8da27,0x4624836d598149cb27e4,0xa193ac73daf79a30fb2,-0x13c5bf3e4fc3c5dd24,-0x651d5c056f786c631,0xd588c36f250612aef,-0x1f33a70d92ddc98b9,-0x260cb025283aeffa,0x1c33cd9e78e9e69,-0x9ce28c1c09e6f,0x6f8c5bbfcdfe,-0x556a7a8bf1b,0x5dc5499d0fa,-85034638309,-122123964783,-18698254851,-483486006,441475816,-250203666,70291124,-4527312]],0x1287ae2ebf9a76292647b,0xb0190ace119c7e8da3ea,0x1fec54f026897e7b9f70⟩,⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def dtD_20 : List SF6 := [
⟨pk2 290 53 [[2128372270,-239272483,12924208,390740,-125225,12496,-830,26,32]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,251425*2^60,140189*2^61,364095*2^58,52,28,10⟩,
⟨pk2 290 53 [[1963261737,-225588325,12895494,275905,-115787,12605,-806,22,-27,-1],[31165,-2869,264,-17]],⟨⟨1024,0,0⟩,⟨0,1024,0⟩,⟨0,0,1024⟩⟩,570247*2^60,435765*2^60,53275*2^61,48,32,13⟩]
set_option maxRecDepth 100000 in
def eD : St := fD_21.out
set_option maxRecDepth 100000 in
def runA_0 : runU fd cfgA dtA_0 sA_0 sA_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_1 : runU fd cfgA dtA_1 sA_1 sA_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_2 : runU fd cfgA dtA_2 sA_2 sA_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_3 : runU fd cfgA dtA_3 sA_3 sA_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_4 : runU fd cfgA dtA_4 sA_4 sA_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_5 : runU fd cfgA dtA_5 sA_5 sA_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_6 : runU fd cfgA dtA_6 sA_6 sA_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_7 : runU fd cfgA dtA_7 sA_7 sA_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_8 : runU fd cfgA dtA_8 sA_8 sA_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_9 : runU fd cfgA dtA_9 sA_9 sA_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_10 : runU fd cfgA dtA_10 sA_10 sA_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_11 : runU fd cfgA dtA_11 sA_11 sA_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_12 : runU fd cfgA dtA_12 sA_12 sA_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_13 : runU fd cfgA dtA_13 sA_13 sA_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_14 : runU fd cfgA dtA_14 sA_14 sA_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_15 : runU fd cfgA dtA_15 sA_15 sA_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_16 : runU fd cfgA dtA_16 sA_16 sA_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_17 : runU fd cfgA dtA_17 sA_17 sA_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_18 : runU fd cfgA dtA_18 sA_18 sA_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_19 : runU fd cfgA dtA_19 sA_19 sA_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_20 : runU fd cfgA dtA_20 sA_20 sA_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_21 : runU fd cfgA dtA_21 sA_21 sA_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_22 : runU fd cfgA dtA_22 sA_22 sA_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_23 : runU fd cfgA dtA_23 sA_23 sA_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_24 : runU fd cfgA dtA_24 sA_24 sA_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_25 : run6 fd cfgA dtA_25 sA_25.s fA_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_0 : runU fd cfgB dtB_0 sB_0 sB_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_1 : runU fd cfgB dtB_1 sB_1 sB_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_2 : runU fd cfgB dtB_2 sB_2 sB_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_3 : runU fd cfgB dtB_3 sB_3 sB_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_4 : runU fd cfgB dtB_4 sB_4 sB_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_5 : runU fd cfgB dtB_5 sB_5 sB_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_6 : runU fd cfgB dtB_6 sB_6 sB_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_7 : runU fd cfgB dtB_7 sB_7 sB_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_8 : runU fd cfgB dtB_8 sB_8 sB_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_9 : runU fd cfgB dtB_9 sB_9 sB_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_10 : runU fd cfgB dtB_10 sB_10 sB_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_11 : runU fd cfgB dtB_11 sB_11 sB_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_12 : runU fd cfgB dtB_12 sB_12 sB_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_13 : runU fd cfgB dtB_13 sB_13 sB_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_14 : runU fd cfgB dtB_14 sB_14 sB_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_15 : runU fd cfgB dtB_15 sB_15 sB_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_16 : run6 fd cfgB dtB_16 sB_16.s fB_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_0 : runU fd cfgD dtD_0 sD_0 sD_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_1 : runU fd cfgD dtD_1 sD_1 sD_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_2 : runU fd cfgD dtD_2 sD_2 sD_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_3 : runU fd cfgD dtD_3 sD_3 sD_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_4 : runU fd cfgD dtD_4 sD_4 sD_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_5 : runU fd cfgD dtD_5 sD_5 sD_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_6 : runU fd cfgD dtD_6 sD_6 sD_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_7 : runU fd cfgD dtD_7 sD_7 sD_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_8 : runU fd cfgD dtD_8 sD_8 sD_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_9 : runU fd cfgD dtD_9 sD_9 sD_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_10 : runU fd cfgD dtD_10 sD_10 sD_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_11 : runU fd cfgD dtD_11 sD_11 sD_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_12 : runU fd cfgD dtD_12 sD_12 sD_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_13 : runU fd cfgD dtD_13 sD_13 sD_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_14 : runU fd cfgD dtD_14 sD_14 sD_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_15 : runU fd cfgD dtD_15 sD_15 sD_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_16 : runU fd cfgD dtD_16 sD_16 sD_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_17 : runU fd cfgD dtD_17 sD_17 sD_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_18 : runU fd cfgD dtD_18 sD_18 sD_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_19 : runU fd cfgD dtD_19 sD_19 sD_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_20 : run6 fd cfgD dtD_20 sD_20.s fD_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
def pfd : fd.pure = true := by decide +kernel
set_option maxRecDepth 100000 in
def kA : cfgOk cfgA = true := by decide +kernel
set_option maxRecDepth 100000 in
def iA : iniOk fd cfgA bxA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def jA : startOk cfgA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem guA : GoesU fd cfgA sA_0 sA_25 :=
  ((((((((((((((((((((((((goesU_of kA pfd (by simp [dtA_0]) runA_0).trans
    (goesU_of kA pfd (by simp [dtA_1]) runA_1)).trans
    (goesU_of kA pfd (by simp [dtA_2]) runA_2)).trans
    (goesU_of kA pfd (by simp [dtA_3]) runA_3)).trans
    (goesU_of kA pfd (by simp [dtA_4]) runA_4)).trans
    (goesU_of kA pfd (by simp [dtA_5]) runA_5)).trans
    (goesU_of kA pfd (by simp [dtA_6]) runA_6)).trans
    (goesU_of kA pfd (by simp [dtA_7]) runA_7)).trans
    (goesU_of kA pfd (by simp [dtA_8]) runA_8)).trans
    (goesU_of kA pfd (by simp [dtA_9]) runA_9)).trans
    (goesU_of kA pfd (by simp [dtA_10]) runA_10)).trans
    (goesU_of kA pfd (by simp [dtA_11]) runA_11)).trans
    (goesU_of kA pfd (by simp [dtA_12]) runA_12)).trans
    (goesU_of kA pfd (by simp [dtA_13]) runA_13)).trans
    (goesU_of kA pfd (by simp [dtA_14]) runA_14)).trans
    (goesU_of kA pfd (by simp [dtA_15]) runA_15)).trans
    (goesU_of kA pfd (by simp [dtA_16]) runA_16)).trans
    (goesU_of kA pfd (by simp [dtA_17]) runA_17)).trans
    (goesU_of kA pfd (by simp [dtA_18]) runA_18)).trans
    (goesU_of kA pfd (by simp [dtA_19]) runA_19)).trans
    (goesU_of kA pfd (by simp [dtA_20]) runA_20)).trans
    (goesU_of kA pfd (by simp [dtA_21]) runA_21)).trans
    (goesU_of kA pfd (by simp [dtA_22]) runA_22)).trans
    (goesU_of kA pfd (by simp [dtA_23]) runA_23)).trans
    (goesU_of kA pfd (by simp [dtA_24]) runA_24)
set_option maxRecDepth 100000 in
theorem gfA : GoesF fd cfgA sA_25.s fA_26 :=
  goes6_of kA (by simp [dtA_25]) runA_25
set_option maxRecDepth 100000 in
theorem okA : RunOk fd cfgA bxA stA_0 eA := ⟨kA, iA, by decide +kernel, GoesU.goes jA guA gfA⟩
set_option maxRecDepth 100000 in
def kB : cfgOk cfgB = true := by decide +kernel
set_option maxRecDepth 100000 in
def iB : iniOk fd cfgB bxB stB_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def jB : startOk cfgB stB_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem guB : GoesU fd cfgB sB_0 sB_16 :=
  (((((((((((((((goesU_of kB pfd (by simp [dtB_0]) runB_0).trans
    (goesU_of kB pfd (by simp [dtB_1]) runB_1)).trans
    (goesU_of kB pfd (by simp [dtB_2]) runB_2)).trans
    (goesU_of kB pfd (by simp [dtB_3]) runB_3)).trans
    (goesU_of kB pfd (by simp [dtB_4]) runB_4)).trans
    (goesU_of kB pfd (by simp [dtB_5]) runB_5)).trans
    (goesU_of kB pfd (by simp [dtB_6]) runB_6)).trans
    (goesU_of kB pfd (by simp [dtB_7]) runB_7)).trans
    (goesU_of kB pfd (by simp [dtB_8]) runB_8)).trans
    (goesU_of kB pfd (by simp [dtB_9]) runB_9)).trans
    (goesU_of kB pfd (by simp [dtB_10]) runB_10)).trans
    (goesU_of kB pfd (by simp [dtB_11]) runB_11)).trans
    (goesU_of kB pfd (by simp [dtB_12]) runB_12)).trans
    (goesU_of kB pfd (by simp [dtB_13]) runB_13)).trans
    (goesU_of kB pfd (by simp [dtB_14]) runB_14)).trans
    (goesU_of kB pfd (by simp [dtB_15]) runB_15)
set_option maxRecDepth 100000 in
theorem gfB : GoesF fd cfgB sB_16.s fB_17 :=
  goes6_of kB (by simp [dtB_16]) runB_16
set_option maxRecDepth 100000 in
theorem okB : RunOk fd cfgB bxB stB_0 eB := ⟨kB, iB, by decide +kernel, GoesU.goes jB guB gfB⟩
set_option maxRecDepth 100000 in
def kD : cfgOk cfgD = true := by decide +kernel
set_option maxRecDepth 100000 in
def iD : iniOk fd cfgD bxD stD_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def jD : startOk cfgD stD_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem guD : GoesU fd cfgD sD_0 sD_20 :=
  (((((((((((((((((((goesU_of kD pfd (by simp [dtD_0]) runD_0).trans
    (goesU_of kD pfd (by simp [dtD_1]) runD_1)).trans
    (goesU_of kD pfd (by simp [dtD_2]) runD_2)).trans
    (goesU_of kD pfd (by simp [dtD_3]) runD_3)).trans
    (goesU_of kD pfd (by simp [dtD_4]) runD_4)).trans
    (goesU_of kD pfd (by simp [dtD_5]) runD_5)).trans
    (goesU_of kD pfd (by simp [dtD_6]) runD_6)).trans
    (goesU_of kD pfd (by simp [dtD_7]) runD_7)).trans
    (goesU_of kD pfd (by simp [dtD_8]) runD_8)).trans
    (goesU_of kD pfd (by simp [dtD_9]) runD_9)).trans
    (goesU_of kD pfd (by simp [dtD_10]) runD_10)).trans
    (goesU_of kD pfd (by simp [dtD_11]) runD_11)).trans
    (goesU_of kD pfd (by simp [dtD_12]) runD_12)).trans
    (goesU_of kD pfd (by simp [dtD_13]) runD_13)).trans
    (goesU_of kD pfd (by simp [dtD_14]) runD_14)).trans
    (goesU_of kD pfd (by simp [dtD_15]) runD_15)).trans
    (goesU_of kD pfd (by simp [dtD_16]) runD_16)).trans
    (goesU_of kD pfd (by simp [dtD_17]) runD_17)).trans
    (goesU_of kD pfd (by simp [dtD_18]) runD_18)).trans
    (goesU_of kD pfd (by simp [dtD_19]) runD_19)
set_option maxRecDepth 100000 in
theorem gfD : GoesF fd cfgD sD_20.s fD_21 :=
  goes6_of kD (by simp [dtD_20]) runD_20
set_option maxRecDepth 100000 in
theorem okD : RunOk fd cfgD bxD stD_0 eD := ⟨kD, iD, by decide +kernel, GoesU.goes jD guD gfD⟩
set_option maxRecDepth 100000 in
def f0 : finOk fd cfgA eA ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m0 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v0 : cov cfgA eA bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar0 : ArOk fd cfgA eA cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f0, m0, v0⟩
set_option maxRecDepth 100000 in
def f1 : finOk fd cfgA eA ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m1 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v1 : cov cfgA eA bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar1 : ArOk fd cfgA eA cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f1, m1, v1⟩
set_option maxRecDepth 100000 in
def f2 : finOk fd cfgB eB ggD (2 ^ 40) bxD.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m2 : cmpt cfgD bxD stD_0 ggD (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v2 : cov cfgB eB bxD = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar2 : ArOk fd cfgB eB cfgD bxD stD_0 ggD (2 ^ 40) := ⟨rfl, f2, m2, v2⟩
set_option maxRecDepth 100000 in
def f3 : finOk fd cfgD eD ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m3 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v3 : cov cfgD eD bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar3 : ArOk fd cfgD eD cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f3, m3, v3⟩

set_option maxRecDepth 100000 in
theorem fd_ok : FdOk fd := Fd.ok_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chaotic : ∃ Φ, CF fd Φ ∧ 0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box) := by
  obtain ⟨Φ, C⟩ := exists_CF fd_ok
  exact ⟨Φ, C, ent4_of C okA okB okD okA ar0 ar1 ar2 ar3 ar0 ar1 rfl (by decide +kernel)⟩
end Chem

namespace Chem
open Set OMA.S_chem_chaos_four_reactions_two_molecules

/-- `Z → ∅`, `Y → 2X`, `X + Z → 2Z`, `2X → X + Y`, for the species in the order `Z, X, Y` -/
noncomputable def net : List Reaction :=
  [⟨![1, 0, 0], ![0, 0, 0], 1⟩, ⟨![0, 0, 1], ![0, 2, 0], 1 / 4⟩,
    ⟨![1, 1, 0], ![2, 0, 0], 1⟩, ⟨![0, 2, 0], ![0, 1, 1], 1 / 400⟩]

/-- the units of the three concentrations -/
noncomputable def un : Fin 3 → ℝ := ![2 / 5, 1, 1 / 10]

lemma un_pos (i : Fin 3) : 0 < un i := by
  fin_cases i <;> simp [un]

noncomputable def toC (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => un i * v i
noncomputable def ofC (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (un i)⁻¹ * v i

lemma ofC_toC (v : Fin 3 → ℝ) : ofC (toC v) = v := by
  funext i; simp only [ofC, toC]; rw [inv_mul_cancel_left₀ (un_pos i).ne']

/-- the network, in the units `un`, is the system `fd` -/
lemma net_field (v : Fin 3 → ℝ) (i : Fin 3) : field net (toC v) i = un i * pf fd v i := by
  fin_cases i <;>
  · simp [field, net, toC, un, pf, Row.ev, Fd.row, fd, Fin.prod_univ_three]
    ring

set_option maxRecDepth 100000 in
theorem net_chaotic {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF fd Φ)
    (h : 0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box)) : Chaotic (field net) := by
  have hc : Continuous toC := by unfold toC; fun_prop
  have hK : ∀ v ∈ Kinv Φ Box, ∀ t, Φ t v ∈ Box := fun v hv t => hv t
  refine ⟨toC '' Kinv Φ Box, fun t w => toC (Φ t (ofC w)), (Kinv_compact C.F isCompact_Icc).image hc, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ i
    have := hK v hv 0
    rw [C.F.zero] at this
    exact mul_nonneg (un_pos i).le (mem_Box.1 this i).1
  · rintro _ ⟨v, hv, rfl⟩
    simp only [ofC_toC]
    refine ⟨by rw [C.F.zero], fun t => ⟨⟨Φ t v, fun s => ?_, rfl⟩, ?_⟩⟩
    · rw [← C.F.add]; exact hv _
    · have h1 := C.der v t
      rw [cfld_eq (hK v hv t)] at h1
      refine hasDerivAt_pi.2 fun i => ?_
      rw [net_field]
      exact (hasDerivAt_pi.1 h1 i).const_mul (un i)
  · have hu : UniformContinuous ofC := by
      refine uniformContinuous_pi.2 fun i => ?_
      exact (uniformContinuous_const_smul ((un i)⁻¹)).comp (Pi.uniformContinuous_proj _ i)
    have := Dynamics.coverEntropy_image_le_of_uniformContinuous (S := fun w => toC (Φ 1 (ofC w))) (T := Φ 1) (φ := ofC)
      (fun w => ofC_toC _) hu (toC '' Kinv Φ Box)
    rw [image_image] at this
    simp only [ofC_toC, image_id'] at this
    exact h.trans_le this
end Chem

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_chem_chaos_four_reactions_two_molecules.main) := fun H => by
  obtain ⟨Φ, C, h⟩ := Chem.chaotic
  refine H Chem.net (by simp [Chem.net]) (fun r hr => ?_) (Chem.net_chaotic C h)
  simp only [Chem.net, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by decide, by decide⟩

