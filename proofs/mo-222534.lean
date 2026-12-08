import OMAStatements.S_mo_222534

open MeasureTheory Set

private lemma norm_v0_le {v v' : ℝ → ℂ}
    (h : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable v' volume 0 b ∧ v b = v 0 + ∫ t in (0:ℝ)..b, v' t)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖v 0‖ ≤ ‖v t‖ + ∫ τ in (0:ℝ)..T, ‖v' τ‖ := by
  obtain ⟨_, hv⟩ := h t ht0
  have hiT := (h T (ht0.trans htT)).1
  have h1 : ‖∫ τ in (0:ℝ)..t, v' τ‖ ≤ ∫ τ in (0:ℝ)..t, ‖v' τ‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht0
  have h2 : ∫ τ in (0:ℝ)..t, ‖v' τ‖ ≤ ∫ τ in (0:ℝ)..T, ‖v' τ‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht0 htT
      (Filter.Eventually.of_forall (fun x => by simp)) hiT.norm
  have h3 : v 0 = v t - ∫ τ in (0:ℝ)..t, v' τ := by rw [hv]; ring
  calc ‖v 0‖ = ‖v t - ∫ τ in (0:ℝ)..t, v' τ‖ := by rw [← h3]
    _ ≤ ‖v t‖ + ‖∫ τ in (0:ℝ)..t, v' τ‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- `∫⁻_{(0,T]} t^r = (T^(r+1))/(r+1)` for `r > -1`. -/
private lemma lintegral_rpow_Ioc {r T : ℝ} (hr : -1 < r) (hT : 0 < T) :
    ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (T ^ (r + 1) / (r + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ r) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
      (intervalIntegral.intervalIntegrable_rpow' hr)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => Real.rpow_nonneg ht.1.le _)),
    ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hr),
    Real.zero_rpow (by linarith), sub_zero]

/-- Cauchy–Schwarz on `(0,T]` with the weights `t^{-s}` and `t^{s}`. -/
private lemma holder_step {s T : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) :
    (∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (g t)) ^ 2 ≤
      (∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (-(2 * s)))) *
        ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (2 * s) * g t ^ 2) := by
  set f1 : ℝ → ENNReal := fun t => ENNReal.ofReal (t ^ (-s))
  set f2 : ℝ → ENNReal := fun t => ENNReal.ofReal (t ^ s * g t)
  have hf1 : Measurable f1 := by
    simp only [f1]; exact (measurable_id.pow_const _).ennreal_ofReal
  have hf2 : Measurable f2 := by
    simp only [f2]; exact ((measurable_id.pow_const _).mul hg).ennreal_ofReal
  have e0 : ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (g t) = ∫⁻ t in Ioc (0:ℝ) T, (f1 * f2) t := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    simp only [Pi.mul_apply, f1, f2]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← mul_assoc,
      ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, one_mul]
  have e1 : ∫⁻ t in Ioc (0:ℝ) T, f1 t ^ (2:ℝ) =
      ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (-(2 * s))) := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    simp only [f1]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.1.le _) (by norm_num),
      ← Real.rpow_mul ht.1.le]
    ring_nf
  have e2 : ∫⁻ t in Ioc (0:ℝ) T, f2 t ^ (2:ℝ) =
      ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (2 * s) * g t ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    simp only [f2]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hg0 t))
      (by norm_num), Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (hg0 t),
      ← Real.rpow_mul ht.1.le, Real.rpow_two]
    ring_nf
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0:ℝ) T))
    Real.HolderConjugate.two_two hf1.aemeasurable hf2.aemeasurable
  rw [← e0, e1, e2] at hH
  calc (∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (g t)) ^ 2
      ≤ ((∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (-(2 * s)))) ^ (1 / (2:ℝ)) *
          (∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (2 * s) * g t ^ 2)) ^ (1 / (2:ℝ))) ^ 2 :=
        pow_le_pow_left₀ bot_le hH 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- The one-variable trace estimate, at frequency `M > 0`. -/
private lemma trace_1d {s M : ℝ} (hs0 : -(1/2:ℝ) < s) (hs1 : s < 1/2) (hM : 0 < M)
    {v v' : ℝ → ℂ} (hv : Measurable v) (hv' : Measurable v')
    (h : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable v' volume 0 b ∧ v b = v 0 + ∫ t in (0:ℝ)..b, v' t) :
    ENNReal.ofReal (M ^ (1 - 2 * s) * ‖v 0‖ ^ 2) ≤
      ENNReal.ofReal (4 / (1 - 2 * s)) *
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (2 * s) * (M ^ 2 * ‖v t‖ ^ 2 + ‖v' t‖ ^ 2)) := by
  set E := ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (2 * s) * (M ^ 2 * ‖v t‖ ^ 2 + ‖v' t‖ ^ 2))
    with hEdef
  have hc4 : 0 < 4 / (1 - 2 * s) := div_pos (by norm_num) (by linarith)
  by_cases hE : E = ⊤
  · rw [hE, ENNReal.mul_top (by simpa using hc4)]
    exact le_top
  set T : ℝ := M⁻¹ with hTdef
  have hT : 0 < T := inv_pos.2 hM
  set J : ℝ := ∫ τ in (0:ℝ)..T, ‖v' τ‖ with hJdef
  have hiT := (h T hT.le).1
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hT.le (fun _ _ => norm_nonneg _)
  set P := ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (2 * s) * ‖v t‖ ^ 2) with hPdef
  set B := ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (2 * s) * ‖v' t‖ ^ 2) with hBdef
  set wr : ℝ := T ^ (2 * s + 1) / (2 * s + 1) with hwr
  set ar : ℝ := T ^ (-(2 * s) + 1) / (-(2 * s) + 1) with har
  have hwr0 : 0 < wr := div_pos (Real.rpow_pos_of_pos hT _) (by linarith)
  have har0 : 0 < ar := div_pos (Real.rpow_pos_of_pos hT _) (by linarith)
  -- the weights
  have hw : ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (2 * s)) = ENNReal.ofReal wr :=
    lintegral_rpow_Ioc (by linarith) hT
  have ha : ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal (t ^ (-(2 * s))) = ENNReal.ofReal ar :=
    lintegral_rpow_Ioc (by linarith) hT
  -- `J` as a lintegral, and Cauchy–Schwarz
  have hJl : ENNReal.ofReal J = ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal ‖v' t‖ := by
    rw [hJdef, intervalIntegral.integral_of_le hT.le]
    exact ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hiT.norm)
      (Filter.Eventually.of_forall (fun x => by simp))
  have hCS : ENNReal.ofReal J ^ 2 ≤ ENNReal.ofReal ar * B := by
    rw [hJl, ← ha]
    exact holder_step (s := s) hv'.norm (fun t => norm_nonneg _)
  -- averaging the pointwise bound over `(0, T]` with weight `t^{2s}`
  have havg : ENNReal.ofReal (‖v 0‖ ^ 2) * ENNReal.ofReal wr ≤
      2 * P + ENNReal.ofReal (2 * J ^ 2) * ENNReal.ofReal wr := by
    rw [← hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top, hPdef, ← lintegral_const_mul' _ _ (by norm_num)]
    rw [← lintegral_add_right _ (by
      exact (measurable_const.mul (measurable_id.pow_const _).ennreal_ofReal))]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_))
    have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht.1.le _
    have hpt := norm_v0_le h ht.1.le ht.2
    have hsq : ‖v 0‖ ^ 2 ≤ 2 * ‖v t‖ ^ 2 + 2 * J ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      linarith [sq_nonneg (‖v t‖ - J)]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
        (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith [mul_le_mul_of_nonneg_left hsq htp]
  -- `M² P + B ≤ E`
  have hEge : ENNReal.ofReal (M ^ 2) * P + B ≤ E := by
    rw [hPdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hBdef,
      ← lintegral_add_left (by
        exact measurable_const.mul
          ((measurable_id.pow_const _).mul (hv.norm.pow_const 2)).ennreal_ofReal)]
    refine le_trans (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => ?_))) (lintegral_mono_set Ioc_subset_Ioi_self)
    show _ ≤ ENNReal.ofReal (t ^ (2 * s) * (M ^ 2 * ‖v t‖ ^ 2 + ‖v' t‖ ^ 2))
    have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht.1.le _
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq
    congr 1
    ring
  -- pass to real numbers
  have hEt : E < ⊤ := lt_top_iff_ne_top.2 hE
  have hPt : P ≠ ⊤ := by
    intro hP
    have h1 : ENNReal.ofReal (M ^ 2) * P = ⊤ := by
      rw [hP]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos hM 2)).ne'
    have h2 := hEge.trans_lt hEt
    rw [h1, top_add] at h2
    exact lt_irrefl _ h2
  have hBt : B ≠ ⊤ := by
    intro hB
    have h2 := hEge.trans_lt hEt
    rw [hB, add_top] at h2
    exact lt_irrefl _ h2
  set Pr := P.toReal
  set Br := B.toReal
  set Er := E.toReal
  have hP' : P = ENNReal.ofReal Pr := (ENNReal.ofReal_toReal hPt).symm
  have hB' : B = ENNReal.ofReal Br := (ENNReal.ofReal_toReal hBt).symm
  have hE' : E = ENNReal.ofReal Er := (ENNReal.ofReal_toReal hE).symm
  have hPr0 : 0 ≤ Pr := ENNReal.toReal_nonneg
  have hBr0 : 0 ≤ Br := ENNReal.toReal_nonneg
  have r_avg : ‖v 0‖ ^ 2 * wr ≤ 2 * Pr + 2 * J ^ 2 * wr := by
    rw [hP', ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at havg
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 havg
  have r_cs : J ^ 2 ≤ ar * Br := by
    rw [hB', ← ENNReal.ofReal_pow hJ0, ← ENNReal.ofReal_mul har0.le] at hCS
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hCS
  have r_E : M ^ 2 * Pr + Br ≤ Er := by
    rw [hP', hB', hE', ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) hBr0] at hEge
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hEge
  -- the scaling identities, with `T = 1/M`
  set m : ℝ := M ^ (1 - 2 * s) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hM _
  have id1 : m = (2 * s + 1) * M ^ 2 * wr := by
    have hTr : T ^ (2 * s + 1) = (M ^ (2 * s + 1))⁻¹ := by
      rw [hTdef, Real.inv_rpow hM.le]
    have hsum : M ^ (1 - 2 * s) * M ^ (2 * s + 1) = M ^ 2 := by
      rw [← Real.rpow_add hM, show (1 - 2 * s + (2 * s + 1)) = ((2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hpos : 0 < M ^ (2 * s + 1) := Real.rpow_pos_of_pos hM _
    have h21 : (2 * s + 1) ≠ 0 := by linarith
    rw [hwr, hTr, hm, ← hsum]
    field_simp
  have id2 : ar * m = 1 / (1 - 2 * s) := by
    have hTr : T ^ (-(2 * s) + 1) = (M ^ (-(2 * s) + 1))⁻¹ := by
      rw [hTdef, Real.inv_rpow hM.le]
    have hex : -(2 * s) + 1 = 1 - 2 * s := by ring
    rw [har, hTr, hm, hex]
    have hpos : 0 < M ^ (1 - 2 * s) := Real.rpow_pos_of_pos hM _
    field_simp
  -- final real inequality
  have hs2 : 0 < 1 - 2 * s := by linarith
  have key : m * ‖v 0‖ ^ 2 ≤ 4 / (1 - 2 * s) * Er := by
    have step1 : m * (‖v 0‖ ^ 2 * wr) ≤ m * (2 * Pr + 2 * J ^ 2 * wr) :=
      mul_le_mul_of_nonneg_left r_avg hm0.le
    -- divide by `wr`
    have step2 : m * ‖v 0‖ ^ 2 ≤ 2 * (2 * s + 1) * M ^ 2 * Pr + 2 * m * J ^ 2 := by
      have : m * ‖v 0‖ ^ 2 * wr ≤ (2 * (2 * s + 1) * M ^ 2 * Pr + 2 * m * J ^ 2) * wr := by
        have e : m * 2 * Pr = 2 * (2 * s + 1) * M ^ 2 * Pr * wr := by rw [id1]; ring
        linarith [e, step1]
      exact le_of_mul_le_mul_right this hwr0
    have step3 : 2 * m * J ^ 2 ≤ 2 * (1 / (1 - 2 * s)) * Br := by
      rw [← id2]; linarith [mul_le_mul_of_nonneg_left r_cs hm0.le]
    have step4 : (2 * s + 1) * (1 - 2 * s) ≤ 1 := by linarith [sq_nonneg s]
    have step5 : 2 * (2 * s + 1) ≤ 4 / (1 - 2 * s) := by
      rw [le_div_iff₀ hs2]; linarith
    have step6 : 2 * (1 / (1 - 2 * s)) ≤ 4 / (1 - 2 * s) := by
      rw [div_eq_mul_one_div 4]; linarith [one_div_pos.2 hs2]
    have hM2P : 0 ≤ M ^ 2 * Pr := by positivity
    calc m * ‖v 0‖ ^ 2 ≤ 2 * (2 * s + 1) * (M ^ 2 * Pr) + 2 * (1 / (1 - 2 * s)) * Br := by
          linarith [step2, step3]
      _ ≤ 4 / (1 - 2 * s) * (M ^ 2 * Pr) + 4 / (1 - 2 * s) * Br := by
          exact add_le_add (mul_le_mul_of_nonneg_right step5 hM2P)
            (mul_le_mul_of_nonneg_right step6 hBr0)
      _ = 4 / (1 - 2 * s) * (M ^ 2 * Pr + Br) := by ring
      _ ≤ 4 / (1 - 2 * s) * Er := mul_le_mul_of_nonneg_left r_E hc4.le
  rw [hE', ← ENNReal.ofReal_mul hc4.le]
  exact ENNReal.ofReal_le_ofReal key

/-- Part 1: the trace estimate, by the one-variable estimate at each point and Tonelli. -/
private lemma part1 {s : ℝ} (hs0 : -(1/2:ℝ) < s) (hs1 : s < 1/2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (lam : Ω → ℝ)
    (hlam : Measurable lam) (hlam0 : ∀ ω, 0 ≤ lam ω)
    (U V : ℝ → Ω → ℂ) (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) (hUV : OMA.S_mo_222534.IsACWithDeriv μ U V) :
    OMA.S_mo_222534.traceNormSq μ lam s (U 0) ≤
      ENNReal.ofReal (8 / (1 - 2 * s)) * OMA.S_mo_222534.energyW μ lam s U V := by
  have hs2 : 0 < 1 - 2 * s := by linarith
  set F : Ω → ℝ → ENNReal := fun ω t =>
    ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2)) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have hU' : Measurable (fun p : Ω × ℝ => U p.2 p.1) := hU.comp measurable_swap
    have hV' : Measurable (fun p : Ω × ℝ => V p.2 p.1) := hV.comp measurable_swap
    have hl' : Measurable (fun p : Ω × ℝ => lam p.1) := hlam.comp measurable_fst
    exact ((measurable_snd.pow_const _).mul (((measurable_const.add (hl'.pow_const 2)).mul
      (hU'.norm.pow_const 2)).add (hV'.norm.pow_const 2))).ennreal_ofReal
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal ((1 + lam ω ^ (1 - 2 * s)) * ‖U 0 ω‖ ^ 2) ≤
      ENNReal.ofReal (8 / (1 - 2 * s)) * ∫⁻ t in Ioi (0:ℝ), F ω t := by
    filter_upwards [hUV] with ω hω
    set M := Real.sqrt (1 + lam ω ^ 2) with hMdef
    have hM2 : M ^ 2 = 1 + lam ω ^ 2 := Real.sq_sqrt (by positivity)
    have hM1 : 1 ≤ M := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (lam ω)])
    have hMl : lam ω ≤ M := Real.le_sqrt_of_sq_le (by linarith)
    have hM : 0 < M := by linarith
    have hv : Measurable (fun t => U t ω) := hU.comp (measurable_id.prodMk measurable_const)
    have hv' : Measurable (fun t => V t ω) := hV.comp (measurable_id.prodMk measurable_const)
    have h1 := trace_1d hs0 hs1 hM hv hv' hω
    have hb : (1 + lam ω ^ (1 - 2 * s)) * ‖U 0 ω‖ ^ 2 ≤
        2 * (M ^ (1 - 2 * s) * ‖U 0 ω‖ ^ 2) := by
      have e1 : 1 ≤ M ^ (1 - 2 * s) := Real.one_le_rpow hM1 hs2.le
      have e2 : lam ω ^ (1 - 2 * s) ≤ M ^ (1 - 2 * s) :=
        Real.rpow_le_rpow (hlam0 ω) hMl hs2.le
      have hx : 0 ≤ ‖U 0 ω‖ ^ 2 := sq_nonneg _
      have e3 : (1 + lam ω ^ (1 - 2 * s)) ≤ 2 * M ^ (1 - 2 * s) := by linarith
      have := mul_le_mul_of_nonneg_right e3 hx
      linarith
    calc ENNReal.ofReal ((1 + lam ω ^ (1 - 2 * s)) * ‖U 0 ω‖ ^ 2)
        ≤ ENNReal.ofReal (2 * (M ^ (1 - 2 * s) * ‖U 0 ω‖ ^ 2)) := ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (M ^ (1 - 2 * s) * ‖U 0 ω‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (4 / (1 - 2 * s)) * ∫⁻ t in Ioi (0:ℝ),
            ENNReal.ofReal (t ^ (2 * s) * (M ^ 2 * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2))) := by
          gcongr
      _ = ENNReal.ofReal (8 / (1 - 2 * s)) * ∫⁻ t in Ioi (0:ℝ), F ω t := by
          rw [hM2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 2
          ring
  calc OMA.S_mo_222534.traceNormSq μ lam s (U 0)
      ≤ ∫⁻ ω, ENNReal.ofReal (8 / (1 - 2 * s)) * (∫⁻ t in Ioi (0:ℝ), F ω t) ∂μ :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (8 / (1 - 2 * s)) * ∫⁻ ω, (∫⁻ t in Ioi (0:ℝ), F ω t) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
        rfl

/-- The Gamma integral, as a lintegral. -/
private lemma gamma_lint {s r : ℝ} (hs0 : -(1/2:ℝ) < s) (hr : 0 < r) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ (2 * s + 1) * Real.Gamma (2 * s + 1)) := by
  have ha : 0 < 2 * s + 1 := by linarith
  have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  rw [show 2 * s + 1 - 1 = 2 * s by ring] at hI
  have hpos : 0 < (1 / r) ^ (2 * s + 1) * Real.Gamma (2 * s + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)
  have hint : IntegrableOn (fun t : ℝ => t ^ (2 * s) * Real.exp (-(r * t))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hI]; exact hpos.ne')
  rw [← hI]
  refine (ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))).symm
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

private lemma pow_ident {s M : ℝ} (hM : 0 < M) :
    2 * M ^ 2 * (1 / (2 * M)) ^ (2 * s + 1) = 2 ^ (-(2 * s)) * M ^ (1 - 2 * s) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have e1 : -(2 * s) = 1 - (2 * s + 1) := by ring
  have e2 : 1 - 2 * s = 2 - (2 * s + 1) := by ring
  rw [e1, e2, Real.rpow_sub h2, Real.rpow_sub hM, Real.rpow_one, Real.rpow_two, one_div,
    Real.inv_rpow (by positivity), Real.mul_rpow h2.le hM.le]
  have : 0 < (2:ℝ) ^ (2 * s + 1) := Real.rpow_pos_of_pos h2 _
  have : 0 < M ^ (2 * s + 1) := Real.rpow_pos_of_pos hM _
  field_simp

private lemma sqrt_rpow_le {p l : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hl : 0 ≤ l) :
    Real.sqrt (1 + l ^ 2) ^ p ≤ 1 + l ^ p := by
  have hq0 : 0 ≤ p / 2 := by linarith
  have hq1 : p / 2 ≤ 1 := by linarith
  have e : ∀ x : ℝ, 0 ≤ x → x ^ p = (x ^ 2) ^ (p / 2) := by
    intro x hx
    rw [← Real.rpow_two, ← Real.rpow_mul hx]
    congr 1
    ring
  rw [e _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), e l hl]
  calc (1 + l ^ 2) ^ (p / 2) ≤ 1 ^ (p / 2) + (l ^ 2) ^ (p / 2) :=
        Real.rpow_add_le_add_rpow zero_le_one (sq_nonneg _) hq0 hq1
    _ = 1 + (l ^ 2) ^ (p / 2) := by rw [Real.one_rpow]

/-- Part 2: every measurable `f` is a trace, via `U t ω = e^{-t M(ω)} f(ω)`. -/
private lemma part2 {s : ℝ} (hs0 : -(1/2:ℝ) < s) (hs1 : s < 1/2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (lam : Ω → ℝ)
    (hlam : Measurable lam) (hlam0 : ∀ ω, 0 ≤ lam ω) (f : Ω → ℂ) (hf : Measurable f) :
    ∃ U V : ℝ → Ω → ℂ,
      Measurable (Function.uncurry U) ∧ Measurable (Function.uncurry V) ∧
      OMA.S_mo_222534.IsACWithDeriv μ U V ∧ U 0 = f ∧
      OMA.S_mo_222534.energyW μ lam s U V ≤
        ENNReal.ofReal (2 ^ (-(2 * s)) * Real.Gamma (2 * s + 1)) *
          OMA.S_mo_222534.traceNormSq μ lam s f := by
  have hs2 : 0 < 1 - 2 * s := by linarith
  set M : Ω → ℝ := fun ω => Real.sqrt (1 + lam ω ^ 2) with hMdef
  have hMm : Measurable M := (measurable_const.add (hlam.pow_const 2)).sqrt
  have hM2 : ∀ ω, M ω ^ 2 = 1 + lam ω ^ 2 := fun ω => Real.sq_sqrt (by positivity)
  have hM1 : ∀ ω, 1 ≤ M ω := fun ω => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (lam ω)])
  have hM : ∀ ω, 0 < M ω := fun ω => by linarith [hM1 ω]
  refine ⟨fun t ω => ((Real.exp (-(t * M ω)) : ℝ) : ℂ) * f ω,
    fun t ω => ((Real.exp (-(t * M ω)) * -M ω : ℝ) : ℂ) * f ω, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Complex.measurable_ofReal.comp
      ((measurable_fst.mul (hMm.comp measurable_snd)).neg.exp)).mul (hf.comp measurable_snd)
  · exact (Complex.measurable_ofReal.comp
      (((measurable_fst.mul (hMm.comp measurable_snd)).neg.exp).mul
        (hMm.comp measurable_snd).neg)).mul (hf.comp measurable_snd)
  · refine Filter.Eventually.of_forall (fun ω b _ => ?_)
    have hd : ∀ x, HasDerivAt (fun t : ℝ => ((Real.exp (-(t * M ω)) : ℝ) : ℂ) * f ω)
        (((Real.exp (-(x * M ω)) * -M ω : ℝ) : ℂ) * f ω) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => -(t * M ω)) (-(1 * M ω)) x :=
        ((hasDerivAt_id x).mul_const (M ω)).neg
      have h2 := (h1.exp.ofReal_comp).mul_const (f ω)
      rw [one_mul] at h2
      exact h2
    have hc : Continuous (fun t : ℝ => ((Real.exp (-(t * M ω)) * -M ω : ℝ) : ℂ) * f ω) := by
      fun_prop
    refine ⟨hc.intervalIntegrable _ _, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]
    ring
  · funext ω; simp
  · have hG : 0 ≤ Real.Gamma (2 * s + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
    have h2s : 0 ≤ (2:ℝ) ^ (-(2 * s)) := by positivity
    have hK0 : 0 ≤ 2 ^ (-(2 * s)) * Real.Gamma (2 * s + 1) := mul_nonneg h2s hG
    have hpt : ∀ t ω, ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) *
        ‖((Real.exp (-(t * M ω)) : ℝ) : ℂ) * f ω‖ ^ 2 +
        ‖((Real.exp (-(t * M ω)) * -M ω : ℝ) : ℂ) * f ω‖ ^ 2)) =
        ENNReal.ofReal (2 * M ω ^ 2 * ‖f ω‖ ^ 2) *
          ENNReal.ofReal (t ^ (2 * s) * Real.exp (-((2 * M ω) * t))) := by
      intro t ω
      have hn1 : ‖((Real.exp (-(t * M ω)) : ℝ) : ℂ) * f ω‖ = Real.exp (-(t * M ω)) * ‖f ω‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hn2 : ‖((Real.exp (-(t * M ω)) * -M ω : ℝ) : ℂ) * f ω‖ =
          Real.exp (-(t * M ω)) * M ω * ‖f ω‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (Real.exp_pos _), abs_of_pos (hM ω)]
      have he : Real.exp (-(t * M ω)) ^ 2 = Real.exp (-((2 * M ω) * t)) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [hn1, hn2, ← ENNReal.ofReal_mul (by positivity), ← he, ← hM2]
      congr 1
      ring
    have hgm : Measurable (Function.uncurry (fun (t : ℝ) (ω : Ω) =>
        ENNReal.ofReal (2 * M ω ^ 2 * ‖f ω‖ ^ 2) *
          ENNReal.ofReal (t ^ (2 * s) * Real.exp (-((2 * M ω) * t))))) := by
      have hM' : Measurable (fun p : ℝ × Ω => M p.2) := hMm.comp measurable_snd
      have hf' : Measurable (fun p : ℝ × Ω => f p.2) := hf.comp measurable_snd
      exact (((measurable_const.mul (hM'.pow_const 2)).mul
        (hf'.norm.pow_const 2)).ennreal_ofReal).mul
        (((measurable_fst.pow_const _).mul
          ((measurable_const.mul hM').mul measurable_fst).neg.exp).ennreal_ofReal)
    calc OMA.S_mo_222534.energyW μ lam s _ _
        = ∫⁻ t in Ioi (0:ℝ), ∫⁻ ω, ENNReal.ofReal (2 * M ω ^ 2 * ‖f ω‖ ^ 2) *
            ENNReal.ofReal (t ^ (2 * s) * Real.exp (-((2 * M ω) * t))) ∂μ := by
          unfold OMA.S_mo_222534.energyW
          refine lintegral_congr (fun t => lintegral_congr (fun ω => ?_))
          exact hpt t ω
      _ = ∫⁻ ω, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2 * M ω ^ 2 * ‖f ω‖ ^ 2) *
            ENNReal.ofReal (t ^ (2 * s) * Real.exp (-((2 * M ω) * t)))) ∂μ :=
          lintegral_lintegral_swap hgm.aemeasurable
      _ = ∫⁻ ω, ENNReal.ofReal (2 * M ω ^ 2 * ‖f ω‖ ^ 2) *
            ENNReal.ofReal ((1 / (2 * M ω)) ^ (2 * s + 1) * Real.Gamma (2 * s + 1)) ∂μ := by
          refine lintegral_congr (fun ω => ?_)
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            gamma_lint hs0 (by linarith [hM ω])]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ (-(2 * s)) * Real.Gamma (2 * s + 1)) *
            ENNReal.ofReal ((1 + lam ω ^ (1 - 2 * s)) * ‖f ω‖ ^ 2) ∂μ := by
          refine lintegral_mono (fun ω => ?_)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
          apply ENNReal.ofReal_le_ofReal
          have hid := pow_ident (s := s) (hM ω)
          have hle : M ω ^ (1 - 2 * s) ≤ 1 + lam ω ^ (1 - 2 * s) :=
            sqrt_rpow_le hs2.le (by linarith) (hlam0 ω)
          have hf2 : 0 ≤ ‖f ω‖ ^ 2 := sq_nonneg _
          calc 2 * M ω ^ 2 * ‖f ω‖ ^ 2 *
                ((1 / (2 * M ω)) ^ (2 * s + 1) * Real.Gamma (2 * s + 1))
              = (2 * M ω ^ 2 * (1 / (2 * M ω)) ^ (2 * s + 1)) * Real.Gamma (2 * s + 1) *
                  ‖f ω‖ ^ 2 := by ring
            _ = 2 ^ (-(2 * s)) * Real.Gamma (2 * s + 1) * (M ω ^ (1 - 2 * s) * ‖f ω‖ ^ 2) := by
                rw [hid]; ring
            _ ≤ 2 ^ (-(2 * s)) * Real.Gamma (2 * s + 1) *
                  ((1 + lam ω ^ (1 - 2 * s)) * ‖f ω‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hf2) hK0
      _ = ENNReal.ofReal (2 ^ (-(2 * s)) * Real.Gamma (2 * s + 1)) *
            OMA.S_mo_222534.traceNormSq μ lam s f :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem OMA.solution : type_of% @OMA.S_mo_222534.main := by
  intro s hs0 hs1
  have hs2 : 0 < 1 - 2 * s := by linarith
  have hG : 0 < Real.Gamma (2 * s + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hK : 0 < (2:ℝ) ^ (-(2 * s)) * Real.Gamma (2 * s + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hG
  have h8 : 0 < 8 / (1 - 2 * s) := div_pos (by norm_num) hs2
  refine ⟨8 / (1 - 2 * s) + 2 ^ (-(2 * s)) * Real.Gamma (2 * s + 1), add_pos h8 hK, ?_⟩
  intro Ω _ μ _ lam hlam hlam0
  refine ⟨fun U V hU hV hUV => ?_, fun f hf => ?_⟩
  · refine (part1 hs0 hs1 μ lam hlam hlam0 U V hU hV hUV).trans ?_
    gcongr
    linarith
  · obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := part2 hs0 hs1 μ lam hlam hlam0 f hf
    refine ⟨U, V, h1, h2, h3, h4, h5.trans ?_⟩
    gcongr
    linarith
