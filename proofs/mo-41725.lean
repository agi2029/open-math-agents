import OMAStatements.S_mo_41725
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_41725

private theorem scale {A B R t e : ℕ} (h : A*R ≤ B*R+e) (ht : t ≤ R) :
    A*t ≤ B*t+e := by
  rcases le_total A B with h'|h'
  · exact le_trans (Nat.mul_le_mul_right _ h') (Nat.le_add_right _ _)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [add_mul] at h ⊢
    exact Nat.add_le_add_left (le_trans (Nat.mul_le_mul_left _ ht) (Nat.le_of_add_le_add_left h)) _

private theorem five {N D H : ℕ} (hp : 0 < H) (hd : D ≤ H) (hs : N+D ≤ H^3)
    (w : Block) (hw : good N H w) (t y : ℕ) (ht : t < w.R)
    (lo : N ≤ (w.b+t)*y) (hi : (w.b+t)*y ≤ N+D) : line N w t y := by
  obtain ⟨b,R,a,q⟩ := w
  simp only [good,line] at *
  obtain ⟨hb,hr,hq,hqr,up,dn⟩ := hw
  have bp : 0 < b := by omega
  have tb : t ≤ b := by
    have := Nat.mul_le_mul_left R hp
    nlinarith
  obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le lo
  have dH : d ≤ H := by omega
  have qd : q*d ≤ b := (Nat.mul_le_mul hqr dH).trans hr
  have by' : b*y ≤ H^3 := (Nat.mul_le_mul_right y (Nat.le_add_right b t)).trans (hi.trans hs)
  have rem : q*t^2*y ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_left _ bp
    calc
      b * (q*t^2*y) = q*t^2*(b*y) := by ring
      _ ≤ (R*R^2)*H^3 := Nat.mul_le_mul (Nat.mul_le_mul hqr (Nat.pow_le_pow_left ht.le 2)) by'
      _ = (R*H)^3 := by ring
      _ ≤ b^3 := Nat.pow_le_pow_left hr 3
      _ = b*b^2 := by ring
  have err1 := scale up ht.le
  have err2 := scale dn ht.le
  have id : b^2*(q*y+a*t) + N*q*t + q*t*d =
      N*q*b + q*b*d + q*t^2*y + a*b^2*t := by
    have e := congrArg (fun z : ℕ => z*q*b) hd'
    have g := congrArg (fun z : ℕ => z*q*t) hd'
    linarith only [e,g]
  have low : N*q/b ≤ q*y+a*t+1 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos bp (n:=2))
    have e := Nat.mul_le_mul_left b (Nat.div_mul_le_self (N*q) b)
    have g := Nat.mul_le_mul_right d (Nat.mul_le_mul_left q tb)
    linarith only [e,g,err2,id,Nat.zero_le (q*t^2*y)]
  have high : q*y+a*t < N*q/b+4 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b^2)
    have e := Nat.mul_lt_mul_of_pos_left (Nat.lt_div_mul_add (a:=N*q) bp) bp
    have g := Nat.mul_le_mul_left b qd
    linarith only [e,g,err1,id,rem,Nat.zero_le (q*t*d)]
  exact ⟨⟨q*y+a*t+1-N*q/b,by omega⟩,by simp only; omega⟩

private theorem small {H r d : ℕ} (pos : 0 < r)
    (rough : ∀ p : ℕ, p.Prime → p ∣ r → H < p)
    (h : d ∣ r) (bd : d ≤ H^2) : d = 1 ∨ d.Prime := by
  by_cases e : d = 1
  · exact Or.inl e
  right
  by_contra hn
  have hp := rough d.minFac (Nat.minFac_prime e) ((Nat.minFac_dvd d).trans h)
  have he := (Nat.minFac_sq_le_self (Nat.pos_of_dvd_of_pos h pos) hn).trans bd
  nlinarith

private theorem prev : recovery := by
  intro N D H hp hd hs
  refine ⟨five hp hd hs, ?_⟩
  intro ws valid cover x r hx ub xp hr rough
  have rp := Nat.pos_of_dvd_of_pos hr xp
  have cap := ub.trans hs
  constructor
  · rintro m ⟨w,hw,t,_,_,em,_,_,mm,dv⟩
    have wh := (valid w hw).1
    have mh : H < m := by omega
    have eq := Nat.mul_div_cancel' dv
    have bound : m ≤ H^2 := by
      apply Nat.le_of_mul_le_mul_left _ hp
      nlinarith [mm.trans cap]
    have bound' : r/m ≤ H^2 := by
      apply Nat.le_of_mul_le_mul_left _ hp
      have g := Nat.mul_le_mul_right (r/m) mh.le
      linarith [Nat.le_of_dvd xp hr]
    exact ⟨(small rp rough dv bound).resolve_left (by omega),
      small rp rough (dvd_of_mul_left_dvd (dvd_of_eq eq)) bound',eq⟩
  · intro hn
    by_cases one : r = 1
    · exact Or.inl one
    right
    by_contra np
    have fac := Nat.minFac_dvd r
    have h := rough r.minFac (Nat.minFac_prime one) fac
    have ms : r.minFac*r.minFac ≤ x := by
      simpa only [pow_two] using (Nat.minFac_sq_le_self rp np).trans (Nat.le_of_dvd xp hr)
    obtain ⟨w,hw,t,ht,e⟩ := cover _ h (ms.trans ub)
    obtain ⟨y,ey⟩ := fac.trans hr
    have ex : (w.b+t)*y = x := by rw [← e,← ey]
    exact hn ⟨r.minFac,w,hw,t,y,ht,e,ey.symm,
      five hp hd hs w (valid w hw) t y ht (ex.symm ▸ hx) (ex.symm ▸ ub),ms,fac⟩
private theorem euclid (N B R : ℕ) (j u v c d a q : ℕ)
    (fuel : 2*R < 2^j*(q+d)) (qu : 0 < q) (cap : q ≤ R) (dq : d ≤ q)
    (uv : v < u) (inv : q*u+d*v = B)
    (err : (N*q = a*B+v ∧ c*B = N*d+u) ∨ (a*B = N*q+v ∧ N*d = c*B+u)) :
    let z := approx R (2*j) u v c d a q
    0 < z.2 ∧ z.2 ≤ R ∧ z.1*B*R ≤ N*z.2*R+B ∧ N*z.2*R ≤ z.1*B*R+B := by
  induction j generalizing u v c d a q with
  | zero => simp at fuel;omega
  | succ j ih =>
    have stop (h : v = 0 ∨ R < d+u/v*q) :
        0 < q ∧ q ≤ R ∧ a*B*R ≤ N*q*R+B ∧ N*q*R ≤ a*B*R+B := by
      have le : v*R ≤ B := by
        rcases h with h|h
        · simp [h]
        have g := Nat.mul_le_mul_left v h.le
        have f := Nat.mul_le_mul_right q (Nat.div_mul_le_self u v)
        linarith
      rcases err with ⟨e,_⟩|⟨e,_⟩
      · rw [e,add_mul]; exact ⟨qu,cap,by omega,by omega⟩
      · rw [e,add_mul]; exact ⟨qu,cap,by omega,by omega⟩
    rw [show 2*(j+1)=2*j+1+1 by omega,approx]
    dsimp only
    split
    next h => exact stop h
    next h =>
      let t := u/v
      have vp : 0 < v := by omega
      have tp : 1 ≤ t := (Nat.le_div_iff_mul_le vp).mpr (by simpa using uv.le)
      have tq : q ≤ t*q := by simpa using Nat.mul_le_mul_right q tp
      have m := Nat.div_add_mod u v
      have vp' := Nat.mod_lt u vp
      have inv' : (d+t*q)*v+q*(u%v)=B := by
        unfold t
        linarith only [inv,congrArg (fun x => q*x) m]
      have err' : (N*(d+t*q) = (c+t*a)*B+u%v ∧ a*B = N*q+v) ∨
          ((c+t*a)*B = N*(d+t*q)+u%v ∧ N*q = a*B+v) := by
        unfold t
        rcases err with ⟨e,f⟩|⟨e,f⟩
        · exact .inr ⟨by linarith only [m,f,congrArg (fun x => u/v*x) e],e⟩
        · exact .inl ⟨by linarith only [m,f,congrArg (fun x => u/v*x) e],e⟩
      have step (u v c d a q : ℕ) (qu : 0 < q) (cap : q ≤ R) (dq : d ≤ q)
          (uv : v < u) (inv : q*u+d*v = B)
          (err : (N*q = a*B+v ∧ c*B = N*d+u) ∨ (a*B = N*q+v ∧ N*d = c*B+u))
          (ff : 2*R < 2^j*(2*q+d)) :
          let z := approx R (2*j+1) u v c d a q
          0 < z.2 ∧ z.2 ≤ R ∧ z.1*B*R ≤ N*z.2*R+B ∧ N*z.2*R ≤ z.1*B*R+B := by
        rw [approx]
        dsimp only
        split
        next h =>
          have le : v*R ≤ B := by
            rcases h with h|h
            · simp [h]
            have g := Nat.mul_le_mul_left v h.le
            have f := Nat.mul_le_mul_right q (Nat.div_mul_le_self u v)
            linarith
          dsimp only
          rcases err with ⟨e,_⟩|⟨e,_⟩
          · rw [e,add_mul]; exact ⟨qu,cap,by omega,by omega⟩
          · rw [e,add_mul]; exact ⟨qu,cap,by omega,by omega⟩
        next h =>
          have vp : 0 < v := by omega
          have tp : 1 ≤ u/v := (Nat.le_div_iff_mul_le vp).mpr (by simpa using uv.le)
          have tq : q ≤ u/v*q := by simpa using Nat.mul_le_mul_right q tp
          have m := Nat.div_add_mod u v
          have ee : (N*(d+u/v*q) = (c+u/v*a)*B+u%v ∧ a*B = N*q+v) ∨
              ((c+u/v*a)*B = N*(d+u/v*q)+u%v ∧ N*q = a*B+v) := by
            rcases err with ⟨e,f⟩|⟨e,f⟩
            · exact .inr ⟨by linarith only [m,f,congrArg (fun x => u/v*x) e],e⟩
            · exact .inl ⟨by linarith only [m,f,congrArg (fun x => u/v*x) e],e⟩
          apply ih _ _ _ _ _ _ (ff.trans_le (Nat.mul_le_mul_left _ (by omega)))
            (by omega) (by omega) (by omega) (Nat.mod_lt _ vp)
            (by linarith only [inv,congrArg (fun x => q*x) m]) ee
      have lim : d+t*q ≤ R := le_of_not_gt (fun z => h (.inr z))
      apply step _ _ _ _ _ _ (by omega) (by omega) (by omega) vp' inv' err'
      rw [pow_succ,mul_assoc] at fuel
      exact fuel.trans_le (Nat.mul_le_mul_left _ (by omega))

private theorem blockOK (N H L i j : ℕ) (hj : j < L) :
    good N H (makeBlock N L ((H+i)*2^j+1) (2^j)) := by
  let b := (H+i)*2^j+1
  have pos : 0 < b^2 := Nat.pow_pos (by unfold b;omega)
  have f : 2*2^j < 2^(L+1)*(1+0) := by
    rw [pow_succ,add_zero,mul_one,mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hj) (by decide)
  have e := euclid N (b^2) (2^j) (L+1) (b^2) (N%b^2) 1 0 (N/b^2) 1 f
    (by decide) (Nat.two_pow_pos j) (by decide) (Nat.mod_lt _ pos) (by simp)
    (.inl ⟨by simpa [Nat.mul_comm] using (Nat.div_add_mod N (b^2)).symm,by simp⟩)
  have g : H ≤ (H+i)*2^j := by simpa using Nat.mul_le_mul (Nat.le_add_right H i) (Nat.two_pow_pos j)
  exact ⟨by exact Nat.lt_succ_of_le g,by
    change 2^j*H ≤ (H+i)*2^j+1
    rw [mul_comm];exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ (by omega)),e⟩

private theorem coverAux (H m n : ℕ) (low : H < m) (hi : m ≤ H*2^n) :
    ∃ j < n, ∃ i < H, ∃ t < 2^j, m = (H+i)*2^j+1+t := by
  induction n with
  | zero => simp at hi;omega
  | succ n ih =>
    rw [pow_succ,← mul_assoc] at hi
    by_cases h : m ≤ H*2^n
    · obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j,by omega,e⟩
    let x := m-H*2^n-1
    have pos := Nat.two_pow_pos n
    have u : x/2^n < H := (Nat.div_lt_iff_lt_mul pos).mpr (by unfold x;omega)
    refine ⟨n,by omega,x/2^n,u,x%2^n,Nat.mod_lt _ pos,?_⟩
    rw [add_mul,mul_comm (x/2^n)]
    have := Nat.div_add_mod x (2^n)
    unfold x at *
    omega

private def covers (n : ℕ) (xs : List ℕ) := ∀ d, d ∣ n → d ∈ xs

private theorem roughList (n s : ℕ) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → 2^s ≤ p) :
    ∃ xs : List ℕ, covers n xs ∧ xs.length^s ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      exact ⟨[1],by simp [covers],by simp⟩
    let p := n.minFac
    have pp := Nat.minFac_prime one
    obtain ⟨a,e⟩ := Nat.minFac_dvd n
    have ap : 0 < a := Nat.pos_of_mul_pos_left (e ▸ hn : 0 < n.minFac*a)
    have lt : a < n := by rw [e];simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt ap
    have ad : a ∣ n := ⟨_,e.trans (Nat.mul_comm _ _)⟩
    obtain ⟨xs,g,b⟩ := ih a lt ap (fun q hp hd => h q hp (hd.trans ad))
    refine ⟨xs ++ xs.map (p*·),?_,?_⟩
    · intro d hd
      rw [e] at hd
      obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
      rcases (Nat.dvd_prime pp).mp hx with rfl|rfl
      · simp [g y hy]
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,g y hy,rfl⟩))
    · rw [List.length_append,List.length_map,← two_mul,mul_pow]
      exact (Nat.mul_le_mul (h _ pp (Nat.minFac_dvd n)) b).trans_eq e.symm

private theorem strip (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    ∃ i a : ℕ, n = p^i*a ∧ ¬ p ∣ a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨b,e⟩ := h
      have bp : 0 < b := Nat.pos_of_mul_pos_left (e ▸ hn : 0 < p*b)
      have lt : b < n := by rw [e];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt bp
      obtain ⟨i,a,r,j⟩ := ih b lt bp
      exact ⟨i+1,a,by rw [e,r,pow_succ];ring,j⟩
    · exact ⟨0,n,by simp,h⟩

private theorem allList (s L U : ℕ) (sp : 0 < s) (lp : 0 < L)
    (t n : ℕ) (hn : 0 < n) (hl : n < 2^L) (hu : n ≤ U^s)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p < t ∨ 2^s ≤ p) :
    ∃ xs : List ℕ, covers n xs ∧ xs.length ≤ L^t*U := by
  induction t generalizing n with
  | zero =>
    obtain ⟨xs,g,b⟩ := roughList n s hn (fun p pp pd => (h p pp pd).resolve_left (by omega))
    refine ⟨xs,g,?_⟩
    simp only [pow_zero,one_mul]
    by_contra! e
    exact (Nat.pow_lt_pow_left e sp.ne').not_ge (b.trans hu)
  | succ t ih =>
    rw [pow_succ',mul_assoc]
    by_cases tp : t.Prime
    · obtain ⟨i,a,e,nd⟩ := strip t n tp hn
      have ap : 0 < a := Nat.pos_of_mul_pos_left (e ▸ hn : 0 < t^i*a)
      have ad : a ∣ n := ⟨_,e.trans (Nat.mul_comm _ _)⟩
      have le := Nat.le_of_dvd hn ad
      have il : i < L := by
        by_contra! il
        have j := Nat.pow_le_pow_right (by decide : 0 < 2) il
        have k := Nat.pow_le_pow_left tp.two_le i
        have l : t^i ≤ n := Nat.le_of_dvd hn ⟨a,e⟩
        omega
      obtain ⟨xs,g,b⟩ := ih a ap (le.trans_lt hl) (le.trans hu) (by
        intro p pp pd
        have : p ≠ t := by rintro rfl;contradiction
        have := h p pp (pd.trans ad)
        omega)
      refine ⟨(List.range L).flatMap (fun j => xs.map (t^j*·)),?_,?_⟩
      · intro d hd
        rw [e] at hd
        obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
        obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow tp).mp hx
        exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨y,g y hy,rfl⟩⟩
      · have len (l : List ℕ) : (l.flatMap (fun j => xs.map (t^j*·))).length = l.length*xs.length := by
          induction l with
          | nil => simp
          | cons _ l ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,add_comm]
        rw [len,List.length_range]
        exact Nat.mul_le_mul_left _ b
    · obtain ⟨xs,g,b⟩ := ih n hn hl hu (by
        intro p pp pd
        have : p ≠ t := by rintro rfl;contradiction
        have := h p pp pd
        omega)
      exact ⟨xs,g,b.trans (Nat.le_mul_of_pos_left _ lp)⟩

private theorem cop (R j u v c d a q : ℕ)
    (det : c*q = a*d+1 ∨ a*d = c*q+1) :
    let z := approx R j u v c d a q
    Nat.Coprime z.1 z.2 := by
  have base (x y m n : ℕ) (g : x*n = m*y+1) : Nat.Coprime m n := by
    have e : Nat.gcd m n ∣ x*n := (Nat.gcd_dvd_right m n).trans (Nat.dvd_mul_left _ _)
    rw [g] at e
    have h := (Nat.dvd_add_right ((Nat.gcd_dvd_left m n).trans (Nat.dvd_mul_right m y))).mp e
    exact Nat.dvd_one.mp h
  have simple (c d a q : ℕ) (det : c*q = a*d+1 ∨ a*d = c*q+1) : Nat.Coprime a q := by
    rcases det with e|e
    · exact base _ _ _ _ e
    · exact (base d c q a (by linarith)).symm
  clear base
  induction j generalizing u v c d a q with
  | zero => exact simple _ _ _ _ det
  | succ j ih =>
    rw [approx]
    dsimp only
    split
    · exact simple _ _ _ _ det
    · apply ih
      rcases det with e|e
      · right;linarith
      · left;linarith

private theorem visitsBound (N D L s U : ℕ) (ws : List Block) (v : List (ℕ × ℕ))
    (np : 0 < N) (lg : N+D < 2^L) (sp : 0 < s) (ub : N+D ≤ U^s)
    (hv : visits N D ws v) : v.length ≤ (D+1)*(L^(2^s)*U) := by
  have lp : 0 < L := by
    by_contra! h
    rw [show L = 0 by omega,pow_zero] at lg
    omega
  have aux (k : ℕ) (le : k ≤ D+1) :
      ∃ ys : List (ℕ × ℕ), ys.length ≤ k*(L^(2^s)*U) ∧
      ∀ x m : ℕ, N ≤ x → x < N+k → m ∣ x → (x,m) ∈ ys := by
    induction k with
    | zero => exact ⟨[],by simp,by intro x m lo hi;omega⟩
    | succ k ih =>
      obtain ⟨ys,b,g⟩ := ih (by omega)
      obtain ⟨xs,h,e⟩ := allList s L U sp lp (2^s) (N+k) (by omega) (by omega)
        (by omega) (fun p _ _ => lt_or_ge _ _)
      refine ⟨ys ++ xs.map (fun d => (N+k,d)),?_,?_⟩
      · rw [List.length_append,List.length_map,Nat.succ_mul]
        exact Nat.add_le_add b e
      · intro x m lo hi dvd
        apply List.mem_append.mpr
        by_cases l : x < N+k
        · exact .inl (g _ _ lo l dvd)
        have eq : x = N+k := by omega
        subst x
        exact .inr (List.mem_map.mpr ⟨m,h m dvd,rfl⟩)
  obtain ⟨ys,b,g⟩ := aux (D+1) le_rfl
  apply le_trans _ b
  apply hv.1.length_le_of_subset
  rintro ⟨x,m⟩ hm
  obtain ⟨l,u,_,_,_,_,y,_,_,e,_⟩ := (hv.2 x m).mp hm
  exact g x m l (by omega) ⟨y,e.symm⟩

private theorem fast : speed := by
  intro N D H L s U np hp hd hs lg sp ub
  let ws := blocks N H L
  have len : ws.length = L*H := by
    have r (l : List ℕ) :
        (l.flatMap fun j => (List.range H).map fun i =>
          makeBlock N L ((H+i)*2^j+1) (2^j)).length = l.length*H := by
      induction l with
      | nil => simp
      | cons _ l ih => rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.succ_mul,add_comm]
    unfold ws blocks
    rw [r,List.length_range]
  have ok : ∀ w ∈ ws, good N H w ∧ Nat.Coprime w.a w.q := by
    intro w hw
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    refine ⟨blockOK N H L i j (List.mem_range.mp hj),?_⟩
    exact cop _ _ _ _ 1 0 _ 1 (by simp)
  have cover : ∀ m : ℕ, H < m → m*m ≤ N+D → ∃ w ∈ ws, ∃ t < w.R, m = w.b+t := by
    intro m low hi
    have h := Nat.le_mul_of_pos_left (2^L) hp
    have mm := Nat.le_mul_of_pos_left m (by omega : 0 < m)
    obtain ⟨j,hj,i,hi,t,ht,e⟩ := coverAux H m L low (by omega)
    exact ⟨makeBlock N L ((H+i)*2^j+1) (2^j),
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩,
      t,ht,e⟩
  refine ⟨len,ok,cover,?_,?_⟩
  · intro x m l u low mm dvd
    obtain ⟨w,hw,t,ht,e⟩ := cover m low (mm.trans u)
    obtain ⟨y,rfl⟩ := dvd
    subst m
    exact ⟨w,hw,t,y,ht,rfl,rfl,five hp hd hs w (ok w hw).1 t y ht l u⟩
  · intro v hv
    have b := visitsBound N D L s U ws v np lg sp ub hv
    change 2*(L+1)*ws.length+5*ws.length+v.length ≤ _
    rw [len,← add_mul]
    exact Nat.add_le_add_left b _


private theorem ceilTest {x y z : ℕ} (p : 0 < y) :
    (x+y-1)/y ≤ z ↔ x ≤ y*z := by
  rw [Nat.div_le_iff_le_mul p,mul_comm z];omega

private theorem windowTest (Z a T K m : ℕ) :
    (window Z a T K).1 ≤ m ∧ m < (window Z a T K).2 ↔
    m < Z ∧ a*m*m+K ≤ T*m := by
  unfold window
  split
  next h =>
    subst a
    split
    next g => subst T;split <;> simp_all
    next g =>
      simp only [ceilTest (Nat.pos_of_ne_zero g),zero_mul,zero_add]
      tauto
  next h =>
    have p : 0 < 2*a := by omega
    have aa : 0 < 4*a := by omega
    split
    next g =>
      simp only [not_lt_zero,and_false,false_iff]
      rintro ⟨_,e⟩
      have := Nat.mul_le_mul_left (4*a) e
      nlinarith only [this,g,sq_nonneg ((2:ℤ)*a*m-T)]
    next g =>
      let r := Nat.sqrt (T*T-4*a*K)
      change ((T-r+2*a-1)/(2*a) ≤ m ∧ m < min Z ((T+r)/(2*a)+1)) ↔ _
      rw [ceilTest p,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le p,mul_comm m (2*a)]
      have sq (d : ℕ) : d ≤ r ↔ d*d+4*a*K ≤ T*T := by
        unfold r;rw [Nat.le_sqrt];omega
      rcases le_total T (2*a*m) with e|e
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le e
        have z : d*d+4*a*K ≤ T*T ↔ a*m*m+K ≤ T*m := by
          rw [← Nat.mul_le_mul_left_iff aa (n:=a*m*m+K)]
          have := congrArg (fun x => x*x) hd
          have := congrArg (fun x => 2*T*x) hd
          constructor <;> intro h <;> linarith
        rw [← z,← sq];omega
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le e
        have z : d*d+4*a*K ≤ T*T ↔ a*m*m+K ≤ T*m := by
          rw [← Nat.mul_le_mul_left_iff aa (n:=a*m*m+K),hd]
          constructor <;> intro h <;> linarith
        rw [← z,← sq];omega

private theorem resTest (a q T : ℕ) (hp : 0 < q) (cop : Nat.Coprime a q) :
    residue a q T < q ∧ ∀ m : ℕ, m % q = residue a q T ↔ a*m ≡ T [MOD q] := by
  have qp : (0:ℤ) < q := by exact_mod_cast hp
  have e : (residue a q T : ℤ) = (Nat.gcdA a q * (T:ℤ)) % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ qp.ne')
  have lt : residue a q T < q := by
    have r := Int.emod_lt_of_pos (Nat.gcdA a q * (T:ℤ)) qp
    rw [← e] at r
    exact_mod_cast r
  have h : a*residue a q T ≡ T [MOD q] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨Nat.gcdB a q * (T:ℤ) + a * (Nat.gcdA a q * (T:ℤ) / q),?_⟩
    have u := Nat.gcd_eq_gcd_ab a q
    rw [show Nat.gcd a q = 1 from cop] at u
    push_cast at u ⊢
    rw [e]
    have z := Int.emod_add_mul_ediv (Nat.gcdA a q * (T:ℤ)) q
    linarith only [congrArg (fun x : ℤ => x*T) u,congrArg (fun x : ℤ => a*x) z]
  refine ⟨lt,fun m => ⟨fun g => ?_,fun g => ?_⟩⟩
  · rw [← g] at h
    exact ((Nat.mod_modEq m q).symm.mul_left _).trans h
  · have p := Nat.ModEq.cancel_left_of_coprime cop.symm (g.trans h.symm)
    exact Eq.trans p (Nat.mod_eq_of_lt lt)

private theorem progTest (l u q r : ℕ) (hp : 0 < q) (lt : r < q) :
    (progression l u q r).Nodup ∧ ∀ m, m ∈ progression l u q r ↔
      l ≤ m ∧ m < u ∧ m%q = r := by
  unfold progression
  dsimp only
  constructor
  · apply List.Nodup.map _ (List.nodup_range' _)
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel e)
  intro m
  let j := (l+q-1-r)/q
  let k := (u+q-1-r)/q
  have jl (i : ℕ) : j ≤ i ↔ l ≤ r+q*i := by
    unfold j;rw [Nat.div_le_iff_le_mul hp,mul_comm i];omega
  have kl (i : ℕ) : i < k ↔ r+q*i < u := by
    unfold k;rw [← not_le,Nat.div_le_iff_le_mul hp,mul_comm i];omega
  change m ∈ (List.range' j (k-j)).map (fun i => r+q*i) ↔ _
  simp only [List.mem_map,List.mem_range',one_mul]
  constructor
  · rintro ⟨i,⟨a,ha,e⟩,rfl⟩
    exact ⟨(jl i).mp (by omega),(kl i).mp (by omega),by simp [Nat.mod_eq_of_lt lt]⟩
  · rintro ⟨a,b,c⟩
    have g := Nat.mod_add_div m q
    rw [c] at g
    have p := (jl (m/q)).mpr (by omega)
    have t := (kl (m/q)).mpr (by omega)
    exact ⟨m/q,⟨m/q-j,by omega,by omega⟩,g⟩

private theorem offTest (N D T : ℕ) (w : Block) (hp : 0 < w.q)
    (cp : Nat.Coprime w.a w.q) :
    (offsets N D w T).Nodup ∧ ∀ m, m ∈ offsets N D w T ↔
      w.b ≤ m ∧ m < w.b+w.R ∧ ∃ y, w.a*m+w.q*y=T ∧ m ≤ y ∧ N ≤ m*y ∧ m*y ≤ N+D := by
  let Z := min (w.b+w.R) (T/(w.a+w.q)+1)
  let p := window Z w.a T (w.q*N)
  let g := window Z w.a T (w.q*(N+D+1))
  let l := max w.b p.1
  let r := residue w.a w.q T
  obtain ⟨lt,res⟩ := resTest w.a w.q T hp cp
  obtain ⟨nd,A⟩ := progTest l (min p.2 g.1) w.q r hp lt
  obtain ⟨ne,B⟩ := progTest (max l (max g.1 g.2)) p.2 w.q r hp lt
  unfold offsets
  dsimp only
  constructor
  · apply List.nodup_append.mpr
    refine ⟨nd,ne,?_⟩
    intro a ha b hb
    have := (A a).mp ha
    have := (B b).mp hb
    omega
  intro m
  rw [List.mem_append,A,B]
  have low : p.1 ≤ m ∧ m < p.2 ↔ m < Z ∧ w.a*m*m+w.q*N ≤ T*m :=
    windowTest _ _ _ _ _
  have high : g.1 ≤ m ∧ m < g.2 ↔ m < Z ∧ w.a*m*m+w.q*(N+D+1) ≤ T*m :=
    windowTest _ _ _ _ _
  have z : m < Z ↔ m < w.b+w.R ∧ (w.a+w.q)*m ≤ T := by
    unfold Z;rw [lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by omega),mul_comm m]
  have test : m%w.q = r ↔ w.a*m ≡ T [MOD w.q] := res m
  unfold l
  constructor
  · intro h
    have range : p.1 ≤ m ∧ m < p.2 := by omega
    obtain ⟨mz,mn⟩ := low.mp range
    have mx : T*m < w.a*m*m+w.q*(N+D+1) := by
      by_contra! bad
      have := high.mpr ⟨mz,bad⟩
      omega
    obtain ⟨mr,aa⟩ := z.mp mz
    rw [add_mul] at aa
    have div := (Nat.modEq_iff_dvd' (by omega : w.a*m ≤ T)).mp (test.mp (by omega))
    obtain ⟨y,e⟩ := div
    have eq : w.a*m+w.q*y=T := by omega
    refine ⟨by omega,mr,y,eq,(Nat.mul_le_mul_left_iff hp).mp (by omega),?_,?_⟩
    · apply (Nat.mul_le_mul_left_iff hp).mp
      rw [← eq] at mn
      linarith
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a:=w.q)
      rw [← eq] at mx
      linarith
  · rintro ⟨mb,mr,y,eq,my,mn,mx⟩
    have mz := z.mpr ⟨mr,by rw [add_mul,← eq];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ my) _⟩
    have t := low.mpr ⟨mz,by rw [← eq];linarith [Nat.mul_le_mul_left w.q mn]⟩
    have u : ¬ (g.1 ≤ m ∧ m < g.2) := by
      intro a
      have b := (high.mp a).2
      rw [← eq] at b
      linarith [Nat.mul_le_mul_left w.q mx]
    have rr := test.mpr (by rw [← eq];simp [Nat.ModEq])
    omega

private theorem emitTest {N D H : ℕ} (w : Block) (j : ℕ)
    (ok : good N H w ∧ Nat.Coprime w.a w.q) :
    (emit N D w j).Nodup ∧ ∀ x m, (x,m) ∈ emit N D w j ↔
      N ≤ x ∧ x ≤ N+D ∧ m*m ≤ x ∧
      ∃ t y : ℕ, t < w.R ∧ m=w.b+t ∧ m*y=x ∧
        w.q*y+w.a*t+1=N*w.q/w.b+j := by
  have q := ok.1.2.2.1
  have b := ok.1.1
  unfold emit
  dsimp only
  split
  next e =>
    refine ⟨List.nodup_nil,?_⟩
    intro x m
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨_,_,_,_,_,_,_,_,g⟩
    omega
  next e =>
    have nonzero : 0 < N*w.q/w.b+j := Nat.pos_of_ne_zero e
    let T := N*w.q/w.b+j-1+w.a*w.b
    obtain ⟨nd,z⟩ := offTest N D T w q ok.2
    constructor
    · exact List.Nodup.map (fun _ _ h => congrArg Prod.snd h) nd
    intro x m
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,hpair⟩
      rw [← (Prod.mk.inj hpair).1,← (Prod.mk.inj hpair).2]
      obtain ⟨l,u,y,eq,h,g,k⟩ := (z i).mp hi
      have dy : (T-w.a*i)/w.q=y := by rw [← eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ q]
      dsimp only [T] at dy
      rw [dy]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
      unfold T at eq
      rw [mul_add] at eq
      exact ⟨g,k,Nat.mul_le_mul_left _ h,t,y,by omega,rfl,rfl,by omega⟩
    · rintro ⟨l,u,mm,t,y,ht,rfl,rfl,h⟩
      have eq : w.a*(w.b+t)+w.q*y=T := by unfold T;rw [mul_add];omega
      have dy : (T-w.a*(w.b+t))/w.q=y := by rw [← eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ q]
      refine ⟨w.b+t,(z _).mpr ⟨by omega,by omega,y,eq,
        Nat.le_of_mul_le_mul_left mm (by omega),l,u⟩,?_⟩
      exact Prod.ext (congrArg (fun a => (w.b+t)*a) dy) rfl

private theorem ordered (N H L : ℕ) :
    (blocks N H L).Pairwise (fun w z => w.b+w.R ≤ z.b) := by
  unfold blocks
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i k h
    change (H+i)*2^j+1+2^j ≤ (H+k)*2^j+1
    have := Nat.mul_le_mul_right (2^j) (by omega : H+i+1 ≤ H+k)
    rw [add_mul,one_mul] at this
    omega
  · apply List.Pairwise.imp _ List.pairwise_lt_range
    intro j k h x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
    have u := List.mem_range.mp hi
    change (H+i)*2^j+1+2^j ≤ (H+l)*2^k+1
    have b := Nat.mul_le_mul_right (2^j) (by omega : H+i+1 ≤ (H+l)*2)
    rw [add_mul,one_mul] at b
    have a := Nat.mul_le_mul_left (H+l) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [pow_succ] at a
    linarith

private theorem generated {N D H L : ℕ}
    (ok : ∀ w ∈ blocks N H L, good N H w ∧ Nat.Coprime w.a w.q) :
    visits N D (blocks N H L) (records N D H L) := by
  constructor
  · unfold records List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro w hw
      rw [List.pairwise_flatMap]
      refine ⟨fun j _ => (emitTest (D:=D) w j (ok w hw)).1,?_⟩
      apply List.Pairwise.imp _ List.pairwise_lt_range
      rintro i j lt ⟨x,m⟩ hx ⟨y,n⟩ hy eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨_,_,_,t,a,_,e,g,h⟩ := (emitTest w i (ok w hw)).2 _ _ |>.mp hx
      obtain ⟨_,_,_,u,b,_,f,q,r⟩ := (emitTest w j (ok w hw)).2 _ _ |>.mp hy
      have wb := (ok w hw).1.1
      have : a=b := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (g.trans q.symm)
      have : t=u := by omega
      subst u b
      omega
    · apply List.Pairwise.imp_of_mem _ (ordered N H L)
      rintro w v hw hv lt ⟨x,m⟩ hx ⟨y,n⟩ hy eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨i,_,a⟩ := List.mem_flatMap.mp hx
      obtain ⟨j,_,b⟩ := List.mem_flatMap.mp hy
      obtain ⟨_,_,_,t,_,ht,e,_⟩ := (emitTest w i (ok w hw)).2 _ _ |>.mp a
      obtain ⟨_,_,_,u,_,_,f,_⟩ := (emitTest v j (ok v hv)).2 _ _ |>.mp b
      omega
  · intro x m
    constructor
    · intro h
      obtain ⟨w,hw,g⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp g
      obtain ⟨l,u,mm,r,y,a,b,c,e⟩ := (emitTest w i (ok w hw)).2 _ _ |>.mp t
      exact ⟨l,u,mm,w,hw,r,y,a,b,c,⟨i,List.mem_range.mp hi⟩,e⟩
    · rintro ⟨l,u,mm,w,hw,t,y,a,b,c,j,e⟩
      exact List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,
        ((emitTest (D:=D) w j.val (ok w hw)).2 x m).mpr ⟨l,u,mm,t,y,a,b,c,e⟩⟩⟩

private theorem primeCover {y : ℕ} (ps : List ℕ)
    (full : ∀ p : ℕ, p.Prime → p ≤ y → p ∈ ps)
    (L d : ℕ) (dp : 0 < d) (dy : d ≤ y) (dl : d < 2^L) : d ∣ ps.prod^L := by
  induction L generalizing d with
  | zero => simp at dl;omega
  | succ L ih =>
    by_cases h : d = 1
    · simp [h]
    let p := d.minFac
    have pp : p.Prime := Nat.minFac_prime h
    have pd : p ∣ d := Nat.minFac_dvd d
    have mem := full p pp ((Nat.le_of_dvd dp pd).trans dy)
    have divides (xs : List ℕ) (m : p ∈ xs) : p ∣ xs.prod := by
      induction xs with
      | nil => simp at m
      | cons a xs step =>
        rw [List.prod_cons]
        rcases List.mem_cons.mp m with rfl|e
        · exact Nat.dvd_mul_right _ _
        · exact (step e).trans (Nat.dvd_mul_left _ _)
    obtain ⟨a,e⟩ := pd
    have ap := Nat.pos_of_mul_pos_left (e ▸ dp : 0 < p*a)
    have ay := (Nat.le_of_dvd dp (show a ∣ d from ⟨p,e.trans (mul_comm _ _)⟩)).trans dy
    rw [pow_succ] at dl
    have al : a < 2^L := by nlinarith [pp.two_le]
    rw [e,pow_succ']
    exact Nat.mul_dvd_mul (divides ps mem) (ih a ap ay al)

private theorem binDiv (M y : ℕ) (hits : ∀ d, 0 < d → d ≤ y → d ∣ M)
    (a b : ℕ) (ap : 0 < a) (lim : a+b ≤ y) :
    a * (a+b).choose b ∣ M := by
  induction b generalizing a with
  | zero => simpa using hits a ap (by omega)
  | succ b ih =>
    obtain ⟨u,hu⟩ := ih a ap (by omega)
    obtain ⟨v,hv⟩ := ih (a+1) (by omega) (by omega)
    rw [show a+1+b = a+b+1 by omega] at hv
    let C := a*(a+b+1).choose (b+1)
    have left : C*(b+1) = (a+b+1)*(a*(a+b).choose b) := by
      unfold C
      rw [mul_assoc,← Nat.add_one_mul_choose_eq];ring
    have right : C*(b+1) = a*((a+1)*(a+b+1).choose b) := by
      have h := Nat.choose_succ_right_eq (a+b+1) b
      rw [show a+b+1-b = a+1 by omega] at h
      unfold C;rw [mul_assoc,h];ring
    have eq : C*u = M+C*v := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b+1)
      calc
        _ = C*(b+1)*u := by ring
        _ = (a+b+1)*M := by rw [left,mul_assoc,← hu]
        _ = (b+1)*M+a*M := by ring
        _ = (b+1)*M+C*(b+1)*v := by rw [right,mul_assoc a,← hv]
        _ = _ := by ring
    exact ⟨u-v,by change M = C*(u-v);rw [Nat.mul_sub,eq,Nat.add_sub_cancel]⟩

private theorem scanLower {L y : ℕ} (yp : 0 < y) (yl : y < 2^L)
    (ps : List ℕ) (smallP : ∀ p ∈ ps, 0 < p ∧ p ≤ 2^L) (full : ∀ p : ℕ, p.Prime → p ≤ y → p ∈ ps) :
    y ≤ 1+L+L*L*ps.length := by
  have big : ps.prod ≤ 2^(L*ps.length) := by
    clear full
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.prod_cons,List.length_cons,Nat.mul_succ,pow_add,mul_comm]
      exact Nat.mul_le_mul (ih (fun i hi => smallP _ (List.mem_cons_of_mem _ hi))) (smallP _ (by simp)).2
  let M := ps.prod^L
  have pos : 0 < M := by
    have h : 0 < ps.prod := by
      clear full big M
      induction ps with
      | nil => simp
      | cons p ps ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (smallP _ (by simp)).1 (ih (fun i hi => smallP _ (List.mem_cons_of_mem _ hi)))
    exact Nat.pow_pos h
  have div (d : ℕ) (dp : 0 < d) (dy : d ≤ y) : d ∣ M :=
    primeCover ps full L d dp dy (dy.trans_lt yl)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero yp.ne'
  have le : 2^n ≤ (n+1)*M := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _i ∈ Finset.range (n+1), M := by
        apply Finset.sum_le_sum
        intro i hi
        have il := Finset.mem_range.mp hi
        have h := binDiv M (n+1) div (n+1-i) i (by omega) (by omega)
        rw [Nat.sub_add_cancel il.le] at h
        have g := Nat.le_of_dvd pos h
        have c := Nat.choose_mul_succ_eq n i
        nlinarith
      _ = _ := by simp
  have ub : M ≤ 2^(L*L*ps.length) := by
    have h := Nat.pow_le_pow_left big L
    rwa [← pow_mul,show L*ps.length*L=L*L*ps.length by ring] at h
  have z := le.trans (Nat.mul_le_mul yl.le ub)
  rw [← pow_add] at z
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z
  omega

private theorem algo : algorithm := by
  intro N D H L s U np hp hd hs lg sp ub
  obtain ⟨len,ok,cover,_,_⟩ := fast N D H L s U np hp hd hs lg sp ub
  have gen := generated (D:=D) ok
  refine ⟨gen,?_,?_⟩
  · unfold charge
    rw [len]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 10
      (visitsBound N D L s U _ _ np lg sp ub gen)) _
  intro r x l u dv rough
  obtain ⟨goodHit,absent⟩ := (prev N D H hp hd hs).2 _ (fun w hw => (ok w hw).1)
    cover x (r x) l u (np.trans_le l) dv rough
  constructor
  · intro m y mem
    obtain ⟨⟨a,b⟩,h,e⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨hq,hr⟩ := List.mem_filter.mp h
    obtain ⟨_,_,mm,w,hw,t,y,ht,e,g,line⟩ := (gen.2 _ _).mp hq
    exact goodHit b ⟨w,hw,t,y,ht,e,g,line,mm,of_decide_eq_true hr⟩
  · intro hn
    apply absent
    rintro ⟨m,w,hw,t,y,ht,e,g,line,mm,hr⟩
    have mem := (gen.2 x m).mpr ⟨l,u,mm,w,hw,t,y,ht,e,g,line⟩
    exact hn ⟨m,r x / m,List.mem_map.mpr ⟨(x,m),List.mem_filter.mpr
      ⟨mem,decide_eq_true hr⟩,rfl⟩⟩

private theorem coarse (N D H L U : ℕ) (np : 0 < N) (hp : 0 < H)
    (hd : D+1 ≤ H) (hs : N+D ≤ H^3) (lg : N+D < 2^L) (up : 0 < U)
    (ub : N+D ≤ U^8) :
    charge N D H L ≤ 130*((L+1)^256*(H*U)) := by
  have h := (algo N D H L 8 U np hp (by omega) hs lg (by decide) ub).2.1
  apply le_trans h
  let A := (L+1)^256
  have la : (L+1) ≤ A := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < L+1) (by decide : 1 ≤ 256)
  have lb : (L+1)*L ≤ A := by
    have h := Nat.pow_le_pow_right (by omega : 0 < L+1) (by decide : 2 ≤ 256)
    rw [sq] at h
    exact (Nat.mul_le_mul_left _ (Nat.le_succ L)).trans h
  have lc : L^(2^8) ≤ A := Nat.pow_le_pow_left (Nat.le_succ L) 256
  have hu := Nat.le_mul_of_pos_right H up
  have x := Nat.mul_le_mul la (show H+D+1 ≤ 2*(H*U) by omega)
  have y := Nat.mul_le_mul lb hu
  have z := Nat.mul_le_mul hd (Nat.mul_le_mul_right U lc)
  change _ ≤ 130*(A*(H*U))
  linarith only [x,y,z]

private theorem rearrange (a b c d : ℕ) : a*(b*(130*(c*d))) = 130*(a*c*(b*d)) := by ring
private theorem finishCount {L y m w B : ℕ} (pr : y ≤ 1+L+m) (small : L+1 ≤ B) (bill : w ≤ 130*B) (fin : 1024*B < 4*y) (b : m ≤ w) : False := by omega

private theorem compareScan : comparison := by
  intro t N D tp L H large low cap dh ps spec
  let U := 2^(6*t+1)
  let y := 2^(24*t)
  have yp : 0 < y := Nat.two_pow_pos _
  have yy : y*y ≤ N := by
    unfold y; rw [← pow_add,show 24*t+24*t=48*t by omega];exact low
  have np : 0 < N := (Nat.two_pow_pos _).trans_le low
  have yl : y < 2^L := (Nat.le_mul_of_pos_left _ yp).trans_lt (yy.trans_lt (by omega))
  have pr := scanLower yp yl ps (by
    intro p h
    obtain ⟨pp,pl⟩ := (spec p).mp h
    exact ⟨pp.pos,((Nat.le_mul_of_pos_left p pp.pos).trans pl).trans (by omega)⟩)
    (fun p pp le => (spec p).mpr ⟨pp,(Nat.mul_le_mul le le).trans yy⟩)
  have h3 : N+D ≤ H^3 := by
    unfold H;rw [← pow_mul]
    exact cap.le.trans (Nat.pow_le_pow_right (by decide) (by unfold L;omega))
  have u8 : N+D ≤ U^8 := by
    unfold U;rw [← pow_mul]
    exact cap.le.trans (Nat.pow_le_pow_right (by decide) (by unfold L;omega))
  have g := coarse N D H L U np (Nat.two_pow_pos _) dh h3 cap (Nat.two_pow_pos _) u8
  let W := 2^t*(H*U)
  have wp : 0 < W := Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have rel : 2^t*W = 4*y := by
    unfold W H U y
    rw [← pow_add,← pow_add,← pow_add,show (4:ℕ)=2^2 by decide,← pow_add]
    congr 1
    omega
  let A := (L+1)^258
  have small : L+1 ≤ A*W := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ wp)
    simpa using Nat.pow_le_pow_right (by omega : 0 < L+1) (by decide : 1 ≤ 258)
  have p : L*L*(L+1)^256 ≤ A := by
    unfold A;rw [show 258=2+256 by decide,pow_add,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ L) (Nat.le_succ L))
  have bill : L*L*(2^t*charge N D H L) ≤ 130*(A*W) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g))
    apply le_trans _ (Nat.mul_le_mul_left 130 (Nat.mul_le_mul_right W p))
    unfold W
    exact le_of_eq (rearrange _ _ _ _)
  have fin : 1024*A*W < 4*y := (Nat.mul_lt_mul_of_pos_right large wp).trans_eq rel
  rw [mul_assoc 1024] at fin
  by_contra! bad
  have b := Nat.mul_le_mul_left (L*L) bad
  exact finishCount pr small bill fin b
end OMA.S_mo_41725
open OMA.S_mo_41725
theorem OMA.solution : type_of% @OMA.S_mo_41725.main := by
  exact ⟨prev,fast,algo,compareScan⟩
