import OMAStatements.S_mo_61072

open Complex Metric Filter Topology Set

noncomputable section

private def mo61Coef (r n : ℕ) : ℝ := 1 / (n : ℝ) ^ (r + 2)

private lemma mo61Coef_nonneg (r n : ℕ) : 0 ≤ mo61Coef r n := by
  unfold mo61Coef; positivity

private lemma mo61Coef_le_one (r n : ℕ) : mo61Coef r n ≤ 1 := by
  unfold mo61Coef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (r + 2) := one_le_pow₀ (by exact_mod_cast hn)
    rw [div_le_one (by positivity)]
    exact h1

private lemma mo61Coef_summable (r : ℕ) : Summable (mo61Coef r) :=
  Real.summable_one_div_nat_pow.mpr (by omega)

private def mo61F (r : ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, (mo61Coef r n : ℂ) * z ^ n

private def mo61Bdry (r : ℕ) (θ : ℝ) : ℂ := mo61F r (cexp ((θ : ℂ) * I))

private lemma mo61_term_le {r n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(mo61Coef r n : ℂ) * z ^ n‖ ≤ mo61Coef r n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (mo61Coef_nonneg r n)]
  exact mul_le_of_le_one_right (mo61Coef_nonneg r n) (pow_le_one₀ (norm_nonneg _) hz)

private lemma mo61F_continuousOn (r : ℕ) : ContinuousOn (mo61F r) (closedBall 0 1) := by
  show ContinuousOn (fun z => ∑' n : ℕ, (mo61Coef r n : ℂ) * z ^ n) (closedBall 0 1)
  refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
    (mo61Coef_summable r) ?_
  intro n z hz
  exact mo61_term_le (by simpa using hz)

private lemma mo61F_differentiableOn (r : ℕ) : DifferentiableOn ℂ (mo61F r) (ball 0 1) := by
  show DifferentiableOn ℂ (fun z => ∑' n : ℕ, (mo61Coef r n : ℂ) * z ^ n) (ball 0 1)
  refine differentiableOn_tsum_of_summable_norm (mo61Coef_summable r)
    (fun n => ((differentiable_const _).mul (differentiable_pow n)).differentiableOn) isOpen_ball ?_
  intro n z hz
  exact mo61_term_le (le_of_lt (by simpa using hz))

private lemma mo61F_harmonic (r : ℕ) : InnerProductSpace.HarmonicOnNhd (mo61F r) (ball 0 1) :=
  fun z hz => ((mo61F_differentiableOn r).analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt

/-! ### The boundary function is `C^r` -/

private lemma mo61_hasDerivAt_cexp (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (c * t)) (c * cexp (c * θ)) θ := by
  have h := (((hasDerivAt_id (θ : ℂ)).const_mul c).cexp).comp_ofReal
  simpa [mul_comm] using h

private lemma mo61_iteratedDeriv_cexp (b c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => b * cexp (c * t)) = fun t : ℝ => b * c ^ k * cexp (c * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((mo61_hasDerivAt_cexp c t).const_mul (b * c ^ k)).deriv]
    ring

private def mo61Wave (r n : ℕ) (θ : ℝ) : ℂ := (mo61Coef r n : ℂ) * cexp (((n : ℂ) * I) * θ)

private lemma mo61Bdry_eq (r : ℕ) : mo61Bdry r = fun θ => ∑' n, mo61Wave r n θ := by
  funext θ
  unfold mo61Bdry mo61F mo61Wave
  congr 1
  funext n
  rw [← Complex.exp_nat_mul]
  congr 2
  ring

private lemma mo61_norm_cexp (n : ℕ) (θ : ℝ) : ‖cexp (((n : ℂ) * I) * θ)‖ = 1 := by
  rw [show ((n : ℂ) * I) * (θ : ℂ) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma mo61Bdry_contDiff (r : ℕ) : ContDiff ℝ (r : WithTop ℕ∞) (mo61Bdry r) := by
  rw [mo61Bdry_eq]
  have key := contDiff_tsum (𝕜 := ℝ) (f := mo61Wave r) (v := fun k n => mo61Coef r n * (n : ℝ) ^ k)
    (N := (r : ℕ∞)) ?_ ?_ ?_
  · exact_mod_cast key
  · intro n
    have h1 : ContDiff ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun θ : ℝ => (θ : ℂ)) := ofRealCLM.contDiff
    exact contDiff_const.mul ((contDiff_const.mul h1).cexp)
  · intro k hk
    have hk' : k ≤ r := by exact_mod_cast hk
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mo61Coef_nonneg r n) (by positivity))
      (fun n => ?_) (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [mo61Coef]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      unfold mo61Coef
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (n : ℝ) ^ k * (n : ℝ) ^ 2 = (n : ℝ) ^ (k + 2) := by ring
        _ ≤ (n : ℝ) ^ (r + 2) := pow_le_pow_right₀ hn1 (by omega)
  · intro k n θ _
    have hw : mo61Wave r n = fun t : ℝ => (mo61Coef r n : ℂ) * cexp (((n : ℂ) * I) * t) := rfl
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hw, mo61_iteratedDeriv_cexp]
    simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Complex.norm_I, mul_one,
      mo61_norm_cexp, Real.norm_of_nonneg (mo61Coef_nonneg r n)]
    exact le_rfl

/-! ### Uniqueness of the continuous harmonic extension -/

private lemma mo61_sphere_eq_exp {z : ℂ} (hz : ‖z‖ = 1) : cexp ((z.arg : ℂ) * I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

private lemma mo61_harmonic_zero {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    (hc : ContinuousOn u (closedBall 0 1)) (hb : ∀ z : ℂ, ‖z‖ = 1 → u z = 0) :
    ∀ w ∈ ball (0 : ℂ) 1, u w = 0 := by
  intro w hw
  have hP := (InnerProductSpace.HarmonicContOnCl.mk_ball hu hc).circleAverage_poissonKernel_smul hw
  rw [← hP]
  have h0 : Real.circleAverage (poissonKernel 0 w • u) 0 1 =
      Real.circleAverage (fun _ : ℂ => (0 : ℝ)) 0 1 := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    simp [hb z hz1]
  rw [h0]
  simp [Real.circleAverage]

private lemma mo61_eqOn {r : ℕ} {H : ℂ → ℂ} (hH : InnerProductSpace.HarmonicOnNhd H (ball 0 1))
    (hc : ContinuousOn H (closedBall 0 1))
    (hb : ∀ θ : ℝ, H (cexp ((θ : ℂ) * I)) = mo61Bdry r θ) :
    EqOn H (mo61F r) (closedBall 0 1) := by
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → H z = mo61F r z := by
    intro z hz
    rw [← mo61_sphere_eq_exp hz, hb]
    rfl
  let D : ℂ → ℂ := fun z => H z - mo61F r z
  have hD : InnerProductSpace.HarmonicOnNhd D (ball 0 1) := hH.sub (mo61F_harmonic r)
  have hDc : ContinuousOn D (closedBall 0 1) := hc.sub (mo61F_continuousOn r)
  have hre := mo61_harmonic_zero (hD.comp_CLM reCLM) (reCLM.continuous.comp_continuousOn hDc)
    (by intro z hz; simp [D, hbd z hz])
  have him := mo61_harmonic_zero (hD.comp_CLM imCLM) (imCLM.continuous.comp_continuousOn hDc)
    (by intro z hz; simp [D, hbd z hz])
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  rcases lt_or_eq_of_le hz' with h | h
  · have hzb : z ∈ ball (0 : ℂ) 1 := by simpa using h
    have h1 : (H z - mo61F r z).re = 0 := by simpa [D] using hre z hzb
    have h2 : (H z - mo61F r z).im = 0 := by simpa [D] using him z hzb
    exact sub_eq_zero.mp (Complex.ext (by simpa using h1) (by simpa using h2))
  · exact hbd z h

/-! ### Blow-up of a derivative along the real axis -/

private def mo61Phi (r k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, mo61Coef r n * (n.descFactorial k : ℝ) * t ^ (n - k)

private lemma mo61_term_bound (r k n : ℕ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : |t| ≤ ρ) :
    ‖mo61Coef r n * (n.descFactorial k : ℝ) * t ^ (n - k)‖ ≤ (n : ℝ) ^ k * ρ ^ n / ρ ^ k := by
  rcases lt_or_ge n k with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    simp only [Nat.cast_zero, mul_zero, zero_mul, norm_zero]
    positivity
  · have hd : ((n.descFactorial k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow n k
    have hp : |t| ^ (n - k) ≤ ρ ^ (n - k) := pow_le_pow_left₀ (abs_nonneg t) ht _
    calc ‖mo61Coef r n * (n.descFactorial k : ℝ) * t ^ (n - k)‖
        = mo61Coef r n * (n.descFactorial k : ℝ) * |t| ^ (n - k) := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (mo61Coef_nonneg r n), Real.norm_natCast,
            norm_pow, Real.norm_eq_abs]
      _ ≤ 1 * (n : ℝ) ^ k * ρ ^ (n - k) := by
          gcongr
          exact mo61Coef_le_one r n
      _ = (n : ℝ) ^ k * ρ ^ n / ρ ^ k := by
          rw [pow_sub₀ ρ hρ.ne' h]
          ring

private lemma mo61_geom_summable (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * ρ ^ n / ρ ^ k) :=
  (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r := ρ) k
    (by rw [Real.norm_eq_abs, abs_of_pos hρ]; exact hρ1)).div_const _

private lemma mo61Phi_summable (r k : ℕ) {ρ t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : |t| ≤ ρ) :
    Summable (fun n : ℕ => mo61Coef r n * (n.descFactorial k : ℝ) * t ^ (n - k)) :=
  Summable.of_norm_bounded (mo61_geom_summable k hρ hρ1) (fun n => mo61_term_bound r k n hρ ht)

private lemma mo61Phi_hasDerivAt (r k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {y : ℝ}
    (hy : y ∈ Ioo (-ρ) ρ) : HasDerivAt (mo61Phi r k) (mo61Phi r (k + 1) y) y := by
  have key := hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℕ => (n : ℝ) ^ (k + 1) * ρ ^ n / ρ ^ (k + 1))
    (g := fun (n : ℕ) (t : ℝ) => mo61Coef r n * (n.descFactorial k : ℝ) * t ^ (n - k))
    (g' := fun (n : ℕ) (t : ℝ) => mo61Coef r n * (n.descFactorial (k + 1) : ℝ) * t ^ (n - (k + 1)))
    (t := Ioo (-ρ) ρ) (y₀ := 0) (y := y)
    (mo61_geom_summable (k + 1) hρ hρ1) isOpen_Ioo isPreconnected_Ioo ?_ ?_
    (by constructor <;> linarith)
    (mo61Phi_summable r k hρ hρ1 (by simp [hρ.le])) hy
  · exact key
  · intro n z _
    have h := (hasDerivAt_pow (n - k) z).const_mul (mo61Coef r n * (n.descFactorial k : ℝ))
    refine h.congr_deriv ?_
    rw [Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring
  · intro n z hz
    exact mo61_term_bound r (k + 1) n hρ (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)

private lemma mo61_iteratedDeriv_phi (r k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ y ∈ Ioo (-ρ) ρ, iteratedDeriv k (mo61Phi r 0) y = mo61Phi r k y := by
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (mo61Phi r 0) =ᶠ[𝓝 y] mo61Phi r k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) ih
    rw [hev.deriv_eq]
    exact (mo61Phi_hasDerivAt r k hρ hρ1 hy).deriv

private lemma mo61Phi_large (r : ℕ) (M : ℝ) : ∃ t ∈ Ioo (0 : ℝ) 1, M < mo61Phi r (r + 2) t := by
  set c : ℕ := ⌈(2 : ℝ) ^ (r + 3) * |M|⌉₊ with hc
  set N : ℕ := 2 * (r + 2) + c with hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set t : ℝ := 1 - 1 / (2 * N) with ht
  have hsmall : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have ht0 : 0 < t := by
    have : 0 < 1 / (2 * (N : ℝ)) := by positivity
    linarith
  have ht1 : t < 1 := by
    have : 0 < 1 / (2 * (N : ℝ)) := by positivity
    linarith
  have htN : (1 : ℝ) / 2 ≤ t ^ N := by
    have hb := one_add_mul_le_pow (a := -(1 / (2 * (N : ℝ)))) (by linarith) N
    have h1 : 1 + (N : ℝ) * -(1 / (2 * (N : ℝ))) = 1 / 2 := by
      field_simp
      ring
    rw [h1] at hb
    simpa [ht, sub_eq_add_neg] using hb
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  have hterm : ∀ n ∈ Finset.Icc (2 * (r + 2)) N,
      1 / 2 ^ (r + 2) * t ^ N ≤ mo61Coef r n * (n.descFactorial (r + 2) : ℝ) * t ^ (n - (r + 2)) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd : ((n : ℝ) / 2) ^ (r + 2) ≤ (n.descFactorial (r + 2) : ℝ) := by
      have h3 : ((n + 1 - (r + 2) : ℕ) : ℝ) ^ (r + 2) ≤ (n.descFactorial (r + 2) : ℝ) := by
        exact_mod_cast Nat.pow_sub_le_descFactorial n (r + 2)
      have h4 : (n : ℝ) / 2 ≤ ((n + 1 - (r + 2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have : (2 * (r + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
        push_cast at this ⊢
        linarith
      exact (pow_le_pow_left₀ (by positivity) h4 _).trans h3
    have hcoef : 1 / 2 ^ (r + 2) ≤ mo61Coef r n * (n.descFactorial (r + 2) : ℝ) := by
      unfold mo61Coef
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      calc 1 / 2 ^ (r + 2) * (n : ℝ) ^ (r + 2) = ((n : ℝ) / 2) ^ (r + 2) := by
            rw [div_pow]; ring
        _ ≤ _ := hd
    have hpow : t ^ N ≤ t ^ (n - (r + 2)) := pow_le_pow_of_le_one ht0.le ht1.le (by omega)
    calc 1 / 2 ^ (r + 2) * t ^ N
        ≤ mo61Coef r n * (n.descFactorial (r + 2) : ℝ) * t ^ N := by
          gcongr
      _ ≤ mo61Coef r n * (n.descFactorial (r + 2) : ℝ) * t ^ (n - (r + 2)) := by
          gcongr
          exact mul_nonneg (mo61Coef_nonneg r n) (by positivity)
  have hsum : Summable (fun n : ℕ => mo61Coef r n * (n.descFactorial (r + 2) : ℝ) * t ^ (n - (r + 2))) :=
    mo61Phi_summable r (r + 2) ht0 ht1 (by rw [abs_of_pos ht0])
  have hle := Summable.sum_le_tsum (Finset.Icc (2 * (r + 2)) N)
    (fun n _ => mul_nonneg (mul_nonneg (mo61Coef_nonneg r n) (by positivity)) (by positivity)) hsum
  have hlow := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hlow
  have hcard : ((N + 1 - 2 * (r + 2) : ℕ) : ℝ) = (c : ℝ) + 1 := by
    rw [show N + 1 - 2 * (r + 2) = c + 1 by omega]
    push_cast
    ring
  rw [hcard] at hlow
  have hcM : (2 : ℝ) ^ (r + 3) * M ≤ c := by
    calc (2 : ℝ) ^ (r + 3) * M ≤ (2 : ℝ) ^ (r + 3) * |M| := by
          gcongr
          exact le_abs_self M
      _ ≤ c := Nat.le_ceil _
  have hfinal : M < ((c : ℝ) + 1) * (1 / 2 ^ (r + 2) * t ^ N) := by
    have h2 : (0 : ℝ) < 2 ^ (r + 2) := by positivity
    have hge : ((c : ℝ) + 1) * (1 / 2 ^ (r + 2) * (1 / 2)) ≤ ((c : ℝ) + 1) * (1 / 2 ^ (r + 2) * t ^ N) := by
      gcongr
    have heq : ((c : ℝ) + 1) * (1 / 2 ^ (r + 2) * (1 / 2)) = ((c : ℝ) + 1) / 2 ^ (r + 3) := by
      rw [pow_succ]
      ring
    rw [heq] at hge
    have hlt : M < ((c : ℝ) + 1) / 2 ^ (r + 3) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  unfold mo61Phi
  linarith

private lemma mo61_ofReal_mem {s : ℝ} (h : |s| ≤ 1) : (s : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  simpa using h

private lemma mo61_no_smooth_ext {r : ℕ} {H : ℂ → ℂ} (hEq : EqOn H (mo61F r) (closedBall 0 1)) :
    ¬ ∃ (U : Set ℂ) (H_ext : ℂ → ℂ),
      IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H_ext U ∧ EqOn H_ext H (closedBall (0 : ℂ) 1) := by
  rintro ⟨U, G, hU, hsub, hG, hGH⟩
  let V : Set ℝ := (fun t : ℝ => (t : ℂ)) ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_ofReal
  let ψ : ℝ → ℝ := fun t => (G t).re
  have hψ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ V := by
    refine (reCLM.contDiff.comp_contDiffOn (hG.comp ofRealCLM.contDiff.contDiffOn ?_)).congr ?_
    · intro t ht
      show (t : ℂ) ∈ U
      exact ht
    · intro t _
      simp [ψ]
  have hIcc : Icc (0 : ℝ) 1 ⊆ V := by
    intro t ht
    exact hsub (mo61_ofReal_mem (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
  have hcont : ContinuousOn (iteratedDerivWithin (r + 2) ψ V) V :=
    hψ.continuousOn_iteratedDerivWithin
      (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
      hV.uniqueDiffOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hIcc)
  obtain ⟨t, ht, hbig⟩ := mo61Phi_large r C
  have htV : t ∈ V := hIcc ⟨ht.1.le, ht.2.le⟩
  have hloc : ψ =ᶠ[𝓝 t] mo61Phi r 0 := by
    have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], ht.2⟩
    filter_upwards [hmem] with s hs
    have hsb : (s : ℂ) ∈ closedBall (0 : ℂ) 1 :=
      mo61_ofReal_mem (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
    have hF : mo61F r (s : ℂ) = ((∑' n : ℕ, mo61Coef r n * s ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      unfold mo61F
      push_cast
      rfl
    show (G s).re = mo61Phi r 0 s
    rw [hGH hsb, hEq hsb, hF, Complex.ofReal_re]
    unfold mo61Phi
    simp
  have ρpos : (0 : ℝ) < (1 + t) / 2 := by linarith [ht.1]
  have ρlt : (1 + t) / 2 < 1 := by linarith [ht.2]
  have h1 : iteratedDerivWithin (r + 2) ψ V t = iteratedDeriv (r + 2) ψ t :=
    iteratedDerivWithin_of_isOpen hV htV
  have h2 : iteratedDeriv (r + 2) ψ t = iteratedDeriv (r + 2) (mo61Phi r 0) t :=
    hloc.iteratedDeriv_eq (r + 2)
  have h3 : iteratedDeriv (r + 2) (mo61Phi r 0) t = mo61Phi r (r + 2) t :=
    mo61_iteratedDeriv_phi r (r + 2) ρpos ρlt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := hC t ⟨ht.1.le, ht.2.le⟩
  rw [h1, h2, h3, Real.norm_eq_abs] at hb
  linarith [le_abs_self (mo61Phi r (r + 2) t)]

theorem OMA.solution : type_of% @OMA.S_mo_61072.main := by
  intro r _
  refine ⟨mo61Bdry r, ?_, mo61Bdry_contDiff r,
    ⟨mo61F r, mo61F_harmonic r, mo61F_continuousOn r, fun θ => rfl⟩, ?_⟩
  · intro θ
    unfold mo61Bdry
    congr 1
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  · intro H hH hc hb
    exact mo61_no_smooth_ext (mo61_eqOn hH hc hb)
