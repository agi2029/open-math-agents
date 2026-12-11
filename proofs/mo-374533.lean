import OMAStatements.S_mo_374533

open MeasureTheory Set Metric Function OMA.S_mo_374533

open scoped ContDiff

noncomputable section

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private lemma bumpAtZero : bump 0 = 1 :=
  bump.one_of_mem_closedBall (by simp [bump])

private lemma bumpZero {x : ℝ} (hx : 2 ≤ |x|) : bump x = 0 :=
  bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using hx)

private def tube (t : ℝ) (x : Space) : ℝ :=
  bump (t * x.1) * (bump x.2.1 * bump x.2.2)

private lemma tube_smooth (t : ℝ) : ContDiff ℝ ∞ (tube t) := by
  unfold tube
  exact (bump.contDiff.comp ((contDiff_const (c := t)).mul contDiff_fst)).mul
    ((bump.contDiff.comp contDiff_snd.fst).mul (bump.contDiff.comp contDiff_snd.snd))

private def coreBox : Set Space :=
  Icc (-2 : ℝ) 2 ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)

private lemma tubeSupport {t : ℝ} (ht : 1 ≤ t) :
    tsupport (tube t) ⊆ coreBox := by
  apply closure_minimal _ (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))
  intro x hx
  have hn : tube t x ≠ 0 := hx
  have hFirst : |t * x.1| < 2 := by
    by_contra! h
    exact hn (by simp [tube, bumpZero h])
  have hy : |x.2.1| < 2 := by
    by_contra! h
    exact hn (by simp [tube, bumpZero h])
  have hz : |x.2.2| < 2 := by
    by_contra! h
    exact hn (by simp [tube, bumpZero h])
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)] at hFirst
  have hx' : |x.1| < 2 := lt_of_le_of_lt (by nlinarith [abs_nonneg x.1]) hFirst
  exact ⟨abs_le.mp hx'.le, abs_le.mp hy.le, abs_le.mp hz.le⟩

private lemma tubeTest {t : ℝ} (ht : 1 ≤ t) : TestFunction (tube t) := by
  refine ⟨tube_smooth t, ?_, ?_⟩
  · exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      isClosed_closure (tubeSupport ht)
  · intro x hx
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := tubeSupport ht hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma tubeFirst (t : ℝ) (x : Space) :
    fderiv ℝ (tube t) x (1, 0, 0) = t * deriv bump (t * x.1) * (bump x.2.1 * bump x.2.2) := by
  have hd (z : ℝ) : HasDerivAt bump (deriv bump z) z :=
    ((bump.contDiff : ContDiff ℝ ∞ bump).differentiable (by simp) z).hasDerivAt
  have hx := (hd (t * x.1)).comp_hasFDerivAt x
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.const_mul t)
  have hy := (hd x.2.1).comp_hasFDerivAt x
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hz := (hd x.2.2).comp_hasFDerivAt x
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  calc
    _ = _ := congrArg (fun L : Space →L[ℝ] ℝ => L (1, 0, 0)) (hx.mul (hy.mul hz)).fderiv
    _ = _ := by simp [mul_comm, mul_left_comm]

private lemma compactIntegralPos {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hn : ∃ x, f x ≠ 0) {p : ℕ} (hp : Even p) (hp₀ : p ≠ 0) : 0 < ∫ x, f x ^ p := by
  obtain ⟨x, hx⟩ := hn
  have hp' : Continuous (fun x => f x ^ p) := hc.pow _
  have hi : Integrable (fun x => f x ^ p) := hp'.integrable_of_hasCompactSupport
    (hs.comp_left (g := fun y : ℝ => y ^ p) (zero_pow hp₀))
  exact integral_pos_of_integrable_nonneg_nonzero hp' hi (fun x => hp.pow_nonneg _)
    (pow_ne_zero _ hx)

private def bumpPower (p : ℕ) : ℝ := ∫ x : ℝ, bump x ^ p

private def derivativePower : ℝ := ∫ x : ℝ, deriv bump x ^ 2

private lemma bumpMassPos (p : ℕ) (hp : Even p) (hp₀ : p ≠ 0) : 0 < bumpPower p := by
  exact compactIntegralPos (bump.contDiff : ContDiff ℝ ∞ bump).continuous bump.hasCompactSupport
    ⟨0, bumpAtZero.trans_ne one_ne_zero⟩ hp hp₀

private lemma derivativeMassPos : 0 < derivativePower := by
  have smooth : ContDiff ℝ ∞ bump := bump.contDiff
  apply compactIntegralPos (smooth.continuous_deriv (by simp)) bump.hasCompactSupport.deriv _
    (by decide) (by decide)
  by_contra! h
  have he := bump.hasCompactSupport.integral_Ioi_deriv_eq
    (smooth.of_le (by simp)) (0 : ℝ)
  simp [h, bumpAtZero] at he

private lemma tubeMass {t : ℝ} (ht : 0 < t) : massSix (tube t) = t⁻¹ * bumpPower 6 ^ 3 := by
  simp only [massSix, tube, abs_of_nonneg (mul_nonneg bump.nonneg (mul_nonneg bump.nonneg bump.nonneg)),
    mul_pow, Measure.volume_eq_prod]
  rw [integral_prod_mul (fun x : ℝ => bump (t * x) ^ 6)
    (fun y : ℝ × ℝ => bump y.1 ^ 6 * bump y.2 ^ 6),
    integral_prod_mul (fun x : ℝ => bump x ^ 6) (fun x : ℝ => bump x ^ 6)]
  rw [Measure.integral_comp_mul_left (fun x => bump x ^ 6) t, abs_of_pos (inv_pos.mpr ht)]
  change (t⁻¹ * bumpPower 6) * (bumpPower 6 * bumpPower 6) = _
  ring

private lemma tubeFirstEnergy {t : ℝ} (ht : 0 < t) :
    ∫ x, (fderiv ℝ (tube t) x (1, 0, 0)) ^ 2 = t * (derivativePower * bumpPower 2 ^ 2) := by
  simp only [tubeFirst, mul_pow, mul_assoc]
  rw [integral_const_mul]
  simp only [Measure.volume_eq_prod]
  rw [integral_prod_mul (fun x : ℝ => deriv bump (t * x) ^ 2)
    (fun y : ℝ × ℝ => bump y.1 ^ 2 * bump y.2 ^ 2),
    integral_prod_mul (fun x : ℝ => bump x ^ 2) (fun x : ℝ => bump x ^ 2)]
  rw [Measure.integral_comp_mul_left (fun x => deriv bump x ^ 2) t, abs_of_pos (inv_pos.mpr ht)]
  change t ^ 2 * (t⁻¹ * derivativePower * (bumpPower 2 * bumpPower 2)) = _
  field_simp

private lemma partialContinuous {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) (v : Space) :
    Continuous (fun x => fderiv ℝ u x v) :=
  (hu.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))

private lemma partialCompact {u : Space → ℝ} (hu : HasCompactSupport u) (v : Space) :
    HasCompactSupport (fun x => fderiv ℝ u x v) := hu.fderiv_apply ℝ v

private lemma squareIntegrable {f : Space → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) := by
  have h : Integrable (fun x => f x * f x) :=
    (hc.mul hc).integrable_of_hasCompactSupport (hs.mul_left (f := f))
  simpa only [pow_two] using h

private lemma partialIntegrable {u : Space → ℝ} (hu : TestFunction u) (v : Space) :
    Integrable (fun x => (fderiv ℝ u x v) ^ 2) :=
  squareIntegrable (partialContinuous hu.1 v) (partialCompact hu.2.1 v)

private lemma energyIntegrable {u : Space → ℝ} (hu : TestFunction u) : Integrable (gradientSq u) :=
  ((partialIntegrable hu (1, 0, 0)).add (partialIntegrable hu (0, 1, 0))).add
    (partialIntegrable hu (0, 0, 1))

theorem OMA.solution : type_of% @OMA.S_mo_374533.main := by
  intro C
  let d := derivativePower * bumpPower 2 ^ 2
  let m := bumpPower 6 ^ 3
  have hd : 0 < d := mul_pos derivativeMassPos (pow_pos (bumpMassPos 2 (by decide) (by decide)) _)
  have hm : 0 < m := pow_pos (bumpMassPos 6 (by decide) (by decide)) _
  let t := 1 + (|C| * m + 1) / d
  have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (by positivity) hd.le)
  have ht₀ : 0 < t := by linarith
  have htd : |C| * m + 1 < t * d := by
    dsimp [t]
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  have hu := tubeTest ht
  have hE := energyIntegrable hu
  refine ⟨tube t, hu, hE, ?_, ?_⟩
  · have hc : Continuous (fun x => |tube t x| ^ 6) := (hu.1.continuous.abs.pow 6)
    exact hc.integrable_of_hasCompactSupport
      (hu.2.1.comp_left (g := fun r : ℝ => |r| ^ 6) (by simp))
  · have hg : t * d ≤ energy (tube t) := by
      rw [← tubeFirstEnergy ht₀]
      apply integral_mono (partialIntegrable hu (1, 0, 0)) hE
      intro x
      unfold gradientSq
      exact le_add_of_nonneg_right (sq_nonneg _) |>.trans
        (le_add_of_nonneg_right (sq_nonneg _))
    have hM : C * massSix (tube t) ≤ |C| * m := by
      rw [tubeMass ht₀]
      calc
        _ ≤ |C| * (t⁻¹ * m) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * m := by
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm.le (inv_le_one_of_one_le₀ ht))
            (abs_nonneg _)
    have hge : 1 ≤ energy (tube t) := by linarith [mul_nonneg (abs_nonneg C) hm.le]
    have hcube : energy (tube t) ≤ energy (tube t) ^ 3 := by
      calc
        _ = energy (tube t) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hge (by decide)
    linarith
