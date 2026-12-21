import OMAStatements.S_mo_395050

open OMA.S_mo_395050 Finset

variable {V A I K : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A] [Group K]

private lemma expUnique {T : Module.End ℂ V} {v w u : V}
    (h : ExpAt T v w) (k : ExpAt T v u) : w = u := by
  obtain ⟨a,m,ha,da,za,rfl⟩ := h
  obtain ⟨b,n,hb,db,zb,rfl⟩ := k
  have eq : a = b := by
    funext j
    induction j with
    | zero => exact ha.trans hb.symm
    | succ j ih =>
      apply smul_right_injective V (by exact_mod_cast (Nat.succ_ne_zero j) : (j : ℂ) + 1 ≠ 0)
      dsimp only
      rw [← da, ← db, ih]
  subst b
  have same (r s : ℕ) (hrs : r ≤ s) (h0 : ∀ i ≥ r, a i = 0) :
      ∑ i ∈ range r, a i = ∑ i ∈ range s, a i :=
    sum_subset (range_mono hrs) (fun i _ hi => h0 i (le_of_not_gt (mt mem_range.mpr hi)))
  rcases le_total m n with hmn | hnm
  · exact same m n hmn za
  · exact (same n m hnm zb).symm

set_option maxHeartbeats 1500000 in
private lemma expPair (T : Module.End ℂ V) (S : Module.End ℂ A)
    (L : A →ₗ[ℂ] Module.End ℂ V)
    (leib : ∀ a v, T (L a v) = L (S a) v + L a (T v))
    {a b : A} {v w : V} (ha : ExpAt S a b) (hv : ExpAt T v w) :
    ExpAt T (L a v) (L b w) := by
  obtain ⟨x,m,rfl,dx,zx,rfl⟩ := ha
  obtain ⟨y,n,rfl,dy,zy,rfl⟩ := hv
  let f : ℕ × ℕ → V := fun p => L (x p.1) (y p.2)
  let c : ℕ → V := fun k => ∑ p ∈ antidiagonal k, f p
  refine ⟨c,m+n,by simp [c,f],?_,?_,?_⟩
  · intro k
    have split : ((k : ℂ) + 1) • c (k+1) =
        (∑ p ∈ antidiagonal (k+1), (p.1 : ℂ) • f p) +
        (∑ p ∈ antidiagonal (k+1), (p.2 : ℂ) • f p) := by
      unfold c
      rw [smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [← add_smul, ← Nat.cast_add, mem_antidiagonal.mp hp, Nat.cast_add, Nat.cast_one]
    rw [split, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ' (f := fun p => (p.2 : ℂ) • f p)]
    simp only [Nat.cast_zero, zero_smul, zero_add, ← sum_add_distrib]
    unfold c
    rw [map_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [f, leib, dx, dy, map_smul, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one]
  · intro k hk
    refine sum_eq_zero fun p hp => ?_
    have he := mem_antidiagonal.mp hp
    by_cases h : m ≤ p.1
    · simp [f,zx _ h]
    · simp [f,zy p.2 (by omega)]
  · let R := range m ×ˢ range n
    have bound : ∀ p ∈ R, p.1 + p.2 ∈ range (m+n) := by
      intro p hp
      simp only [R, mem_product, mem_range] at hp ⊢
      omega
    calc
      _ = ∑ k ∈ range (m+n), ∑ p ∈ R with p.1 + p.2 = k, f p := by
        refine sum_congr rfl fun k _ => Eq.symm (sum_subset ?_ ?_)
        · exact fun p hp => mem_antidiagonal.mpr (mem_filter.mp hp).2
        · intro p hp hn
          have he := mem_antidiagonal.mp hp
          simp only [R, mem_filter, mem_product, mem_range, he, and_true] at hn
          by_cases h : m ≤ p.1
          · simp [f,zx _ h]
          · simp [f,zy p.2 (by omega)]
      _ = ∑ p ∈ R, f p := sum_fiberwise_of_maps_to (s := R) (t := range (m+n)) (g := fun p : ℕ × ℕ => p.1 + p.2) bound f
      _ = _ := by
        simp only [R, sum_product, f, map_sum, LinearMap.sum_apply]
        exact sum_comm

private lemma stableDerivative {g : I → K} {D : I → Module.End ℂ V}
    {R : K →* Module.End ℂ V}
    (scale : ∀ i (t : ℂ), ∃ j, D j = t • D i)
    (hexp : ∀ i v, ExpAt (D i) v (R (g i) v))
    (W : Submodule ℂ V) (stable : ∀ k, ∀ u ∈ W, R k u ∈ W)
    (i : I) (v : V) (hv : v ∈ W) : D i v ∈ W := by
  obtain ⟨c,N,h0,dc,zc,_⟩ := hexp i v
  have h1 : D i v = c 1 := by simpa [h0] using dc 0
  rw [h1]
  by_contra hn
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  have hN : 1 < N := by
    by_contra! h
    exact hn (by rw [zc 1 h]; exact W.zero_mem)
  let p := ∑ j ∈ range N, Polynomial.monomial j (l (c j))
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    obtain ⟨j,hj⟩ := scale i t
    have hx : ExpAt (D j) v (∑ k ∈ range N, t ^ k • c k) := by
      refine ⟨fun k => t ^ k • c k, N, by simp [h0], ?_, ?_, rfl⟩
      · intro k
        dsimp only
        rw [hj, LinearMap.smul_apply, map_smul, dc, pow_succ]
        module
      · intro k hk
        simp [zc k hk]
    have hz : l (∑ k ∈ range N, t ^ k • c k) = 0 :=
      hker (by rw [expUnique hx (hexp j v)]; exact stable _ _ hv)
    simpa only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Polynomial.eval_zero, map_sum, map_smul, smul_eq_mul, mul_comm] using hz
  have he := congrArg (fun q : Polynomial ℂ => q.coeff 1) hp
  apply hl
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hN] using he

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_395050.main := by
  intro V 𝔤 I K _ _ _ _ _ O g x br Ad L diag D ad gen hspan hx had hrep localInt
  have scale : ∀ i (t : ℂ), ∃ j, D j = t • D i := by
    intro i t
    obtain ⟨j,hj⟩ := hx i t
    refine ⟨j, ?_⟩
    change L (x j,x j) = t • L (x i,x i)
    rw [hj, ← map_smul]
    rfl
  have leib : ∀ i a v, D i (L a v) = L (ad i a) v + L a (D i v) := by
    intro i a v
    exact (sub_eq_iff_eq_add.mp (hrep (x i,x i) a v).symm)
  constructor
  · intro lf
    choose r hr using localInt
    have pieceFor (v : V) : ∃ W : Submodule ℂ V, Piece diag W ∧ v ∈ W := by
      obtain ⟨W,hW,hv,_⟩ := lf v v
      exact ⟨W,hW,hv⟩
    choose U hu using pieceFor
    let F (k : K) (v : V) := (r (U v) (hu v).1 k ⟨v,(hu v).2⟩).val
    have Fone (v : V) : F 1 v = v := by unfold F; rw [map_one]; rfl
    have Fstep (i : I) (k : K) (v : V) : ExpAt (D i) (F k v) (F (g i * k) v) := by
      unfold F
      rw [map_mul]
      exact (hr _ _).2 i _
    have agree (W : Submodule ℂ V) (hW : Piece diag W) (v : W) (k : K) :
        F k v.val = (r W hW k v).val := by
      induction k using gen
      · rw [Fone,map_one]; rfl
      · intro i k ih
        have h := Fstep i k v.val
        rw [ih] at h
        rw [map_mul]
        exact expUnique h ((hr W hW).2 i (r W hW k v))
    let lin : K → Module.End ℂ V := fun k =>
      { toFun := F k
        map_add' := by
          intro v w
          obtain ⟨W,hW,hv,hw⟩ := lf v w
          have h := agree W hW (⟨v,hv⟩ + ⟨w,hw⟩) k
          rw [map_add, Submodule.coe_add, Submodule.coe_add, ← agree, ← agree] at h
          exact h
        map_smul' := by
          intro t v
          have h := agree (U v) (hu v).1 (t • ⟨v,(hu v).2⟩) k
          rw [map_smul, Submodule.coe_smul, Submodule.coe_smul, ← agree] at h
          exact h }
    let R : K →* Module.End ℂ V :=
      { toFun := lin
        map_one' := by ext v; exact Fone v
        map_mul' := by
          intro k l
          ext v
          change F (k*l) v = F k (F l v)
          have h := agree (U v) (hu v).1 (r (U v) (hu v).1 l ⟨v,(hu v).2⟩) k
          unfold F at h ⊢
          rw [map_mul]
          exact h.symm }
    have hR : Integrates O g D R := by
      refine ⟨?_,?_,?_⟩
      · intro v l
        exact (hr (U v) (hu v).1).1 ⟨v,(hu v).2⟩ (l.comp (U v).subtype)
      · intro i v
        have h := Fstep i 1 v
        rw [Fone, mul_one] at h
        exact h
      · intro v w
        obtain ⟨W,hW,hv,hw⟩ := lf v w
        refine ⟨W,hW.1,hv,hw,?_⟩
        intro k u h
        change F k u ∈ W
        rw [agree W hW ⟨u,h⟩ k]
        exact Subtype.property _
    refine ⟨R,⟨hR,?_⟩,?_⟩
    · intro k a v
      induction k using gen
      · simp
      · intro i k ih
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, ih]
        exact expUnique (hR.2.1 i _) (expPair _ _ L (leib i) (had i _) (hR.2.1 i _))
    · intro S hs
      ext k v
      induction k using gen
      · simp
      · intro i k ih
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ih]
        exact expUnique (hs.1.2.1 i _) (hR.2.1 i _)
  · rintro ⟨R,⟨hR,_⟩,_⟩ v w
    obtain ⟨W,hW,hv,hw,stable⟩ := hR.2.2 v w
    refine ⟨W,⟨hW,?_⟩,hv,hw⟩
    intro y u hu
    have hy : y ∈ Submodule.span ℂ (Set.range x) := by rw [hspan]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ => L (z,z) u ∈ W) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i,rfl⟩
      exact stableDerivative scale hR.2.1 W stable i u hu
    · change L 0 u ∈ W
      rw [map_zero]; exact W.zero_mem
    · intro a b _ _ ha hb
      change L ((a,a) + (b,b)) u ∈ W
      rw [map_add]
      exact W.add_mem ha hb
    · intro t a _ ha
      change L (t • (a,a)) u ∈ W
      rw [map_smul]
      exact W.smul_mem t ha
