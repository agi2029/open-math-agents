import OMAStatements.S_mo_395060

open SchwartzMap Filter Topology Set MeasureTheory
open scoped ENNReal
open scoped ContDiff

namespace Mo395060

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma sm (f : 𝓢(E, F)) (n : ℕ) : ContDiff ℝ n f :=
  (f.smooth ⊤).of_le (by exact_mod_cast le_top)

lemma iFD_sub (f g : 𝓢(E, F)) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (⇑(f - g)) x = iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x := by
  have : (⇑(f - g) : E → F) = ⇑f - ⇑g := rfl
  rw [this]
  exact iteratedFDeriv_sub_apply (sm f n).contDiffAt (sm g n).contDiffAt

lemma iFD_smul (c : ℝ) (f : 𝓢(E, F)) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (⇑(c • f)) x = c • iteratedFDeriv ℝ n f x := by
  have : (⇑(c • f) : E → F) = c • ⇑f := rfl
  rw [this]
  exact iteratedFDeriv_const_smul_apply (sm f n).contDiffAt

/-- A Cauchy sequence is Cauchy in every Schwartz seminorm. -/
lemma cauchy_seminorm {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, SchwartzMap.seminorm ℝ k n (u i - u j) < ε := by
  have h1 := cauchySeq_iff_tendsto.mp hu
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at h1
  have h2 := ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ 0).mp h1 (k, n) ε hε
  rw [eventually_atTop_prod_self'] at h2
  obtain ⟨N, hN⟩ := h2
  exact ⟨N, fun i hi j hj => by simpa using hN j hj i hi⟩

lemma cauchy_pt {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x‖ < ε := by
  obtain ⟨N, hN⟩ := cauchy_seminorm hu k n hε
  refine ⟨N, fun i hi j hj x => ?_⟩
  rw [← iFD_sub]
  exact lt_of_le_of_lt (le_seminorm ℝ k n (u i - u j) x) (hN i hi j hj)

variable [CompleteSpace F]

/-- The pointwise limit of the `n`-th derivatives. -/
noncomputable def G (u : ℕ → 𝓢(E, F)) (n : ℕ) (x : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F :=
  limUnder atTop fun i => iteratedFDeriv ℝ n (u i) x

lemma tendsto_G {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (n : ℕ) (x : E) :
    Tendsto (fun i => iteratedFDeriv ℝ n (u i) x) atTop (𝓝 (G u n x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := cauchy_pt hu 0 n hε
  refine ⟨N, fun i hi => ?_⟩
  have := hN i hi N le_rfl x
  rw [dist_eq_norm]; simpa using this

lemma lim_bound {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ x : E, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - G u n x‖ ≤ ε := by
  obtain ⟨N, hN⟩ := cauchy_pt hu k n hε
  refine ⟨N, fun i hi x => ?_⟩
  have ht : Tendsto (fun j => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x‖)
      atTop (𝓝 (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - G u n x‖)) :=
    ((tendsto_const_nhds.sub (tendsto_G hu n x)).norm).const_mul _
  exact le_of_tendsto ht (eventually_atTop.2 ⟨N, fun j hj => (hN i hi j hj x).le⟩)

lemma hasFDerivAt_G {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (n : ℕ) (x : E) :
    HasFDerivAt (G u n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (G u (n + 1) x)) x := by
  set L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
  refine hasFDerivAt_of_tendstoUniformly (f := fun i => iteratedFDeriv ℝ n (u i))
    (f' := fun i y => L (iteratedFDeriv ℝ (n + 1) (u i) y)) (g' := fun y => L (G u (n + 1) y))
    ?_ ?_ (fun y => tendsto_G hu n y) x
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := lim_bound hu 0 (n + 1) (half_pos hε)
    refine eventually_atTop.2 ⟨N, fun i hi y => ?_⟩
    rw [LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm]
    have := hN i hi y
    simp only [pow_zero, one_mul] at this
    linarith
  · intro i y
    have hd : Differentiable ℝ (iteratedFDeriv ℝ n (u i)) :=
      (sm (u i) (n + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    have := (hd y).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at this

/-- The limit function. -/
noncomputable def g (u : ℕ → 𝓢(E, F)) (x : E) : F :=
  continuousMultilinearCurryFin0 ℝ E F (G u 0 x)

lemma iFD_g {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (n : ℕ) :
    iteratedFDeriv ℝ n (g u) = G u n := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    funext x
    simp [g]
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext x
    simp [(hasFDerivAt_G hu n x).fderiv]

lemma g_smooth {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) : ContDiff ℝ ∞ (g u) := by
  apply contDiff_of_differentiable_iteratedFDeriv
  intro m _
  rw [iFD_g hu m]
  exact fun x => (hasFDerivAt_G hu m x).differentiableAt

lemma g_decay {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (k n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (g u) x‖ ≤ C := by
  obtain ⟨N, hN⟩ := lim_bound hu k n one_pos
  refine ⟨SchwartzMap.seminorm ℝ k n (u N) + 1, fun x => ?_⟩
  rw [iFD_g hu n]
  have h1 := le_seminorm ℝ k n (u N) x
  have h2 := hN N le_rfl x
  have h3 := norm_le_insert' (G u n x) (iteratedFDeriv ℝ n (u N) x)
  rw [norm_sub_rev] at h3
  have h4 : 0 ≤ ‖x‖ ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- The limit as a Schwartz map. -/
noncomputable def limit (u : ℕ → 𝓢(E, F)) (hu : CauchySeq u) : 𝓢(E, F) :=
  ⟨g u, g_smooth hu, g_decay hu⟩

lemma tendsto_limit {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) :
    Tendsto u atTop (𝓝 (limit u hu)) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨N, hN⟩ := lim_bound hu k n (half_pos hε)
  refine eventually_atTop.2 ⟨N, fun i hi => ?_⟩
  rw [schwartzSeminormFamily_apply]
  refine lt_of_le_of_lt (seminorm_le_bound ℝ k n _ (half_pos hε).le fun x => ?_) (half_lt_self hε)
  rw [iFD_sub]
  have : iteratedFDeriv ℝ n (⇑(limit u hu)) x = G u n x := by
    show iteratedFDeriv ℝ n (g u) x = G u n x
    rw [iFD_g hu n]
  rw [this]
  exact hN i hi x

instance instCountablyGenerated : (uniformity 𝓢(E, F)).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

instance instCompleteSpace : CompleteSpace 𝓢(E, F) :=
  UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ⟨limit u hu, tendsto_limit hu⟩

example : BaireSpace 𝓢(E, F) := inferInstance

end Mo395060

namespace Mo395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma baire_bound {T : ℝ} (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ))
    (hf : ∀ φ : 𝓢(E, ℂ), IntegrableOn (fun t => f t φ) (Icc 0 T)) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓢(E, ℂ),
      ∫ t in Icc 0 T, ‖f t φ‖ ≤ C * s.sup (schwartzSeminormFamily ℝ E ℂ) φ := by
  set Fn : 𝓢(E, ℂ) → ℝ≥0∞ := fun φ => ∫⁻ t in Icc 0 T, ‖f t φ‖ₑ with hFn
  set Fr : 𝓢(E, ℂ) → ℝ := fun φ => ∫ t in Icc 0 T, ‖f t φ‖ with hFr
  have hFrn : ∀ φ, ENNReal.ofReal (Fr φ) = Fn φ := fun φ =>
    ofReal_integral_norm_eq_lintegral_enorm (hf φ)
  have hFr0 : ∀ φ, 0 ≤ Fr φ := fun φ => integral_nonneg fun t => norm_nonneg _
  set U : ℕ → Set 𝓢(E, ℂ) := fun M => {φ | Fn φ ≤ M}
  have hclosed : ∀ M, IsClosed (U M) := by
    intro M
    apply IsSeqClosed.isClosed
    intro φs φ hφs hlim
    show Fn φ ≤ M
    have hpt : ∀ t, Tendsto (fun j => ‖f t (φs j)‖ₑ) atTop (𝓝 ‖f t φ‖ₑ) :=
      fun t => (((f t).continuous.tendsto φ).comp hlim).enorm
    calc Fn φ = ∫⁻ t in Icc 0 T, liminf (fun j => ‖f t (φs j)‖ₑ) atTop := by
          simp only [hFn]; congr 1; funext t; exact ((hpt t).liminf_eq).symm
      _ ≤ liminf (fun j => Fn (φs j)) atTop :=
          lintegral_liminf_le' fun j => (hf (φs j)).aestronglyMeasurable.enorm
      _ ≤ M := liminf_le_of_frequently_le' (Frequently.of_forall hφs)
  have hcover : ⋃ M, U M = univ := by
    refine eq_univ_of_forall fun φ => mem_iUnion.2 ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (Fr φ)
    refine ⟨M, ?_⟩
    show Fn φ ≤ M
    rw [← hFrn]
    simpa using ENNReal.ofReal_le_ofReal hM
  obtain ⟨M, φ0, hφ0⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨s, r, hr, hball⟩ := ((schwartz_withSeminorms ℝ E ℂ).mem_nhds_iff φ0 _).1
    (mem_interior_iff_mem_nhds.1 hφ0)
  set q := s.sup (schwartzSeminormFamily ℝ E ℂ) with hq
  have hUreal : ∀ φ ∈ U M, Fr φ ≤ M := by
    intro φ hφ
    have : ENNReal.ofReal (Fr φ) ≤ ENNReal.ofReal M := by
      rw [hFrn]
      have h' : Fn φ ≤ (M : ℝ≥0∞) := hφ
      simpa using h'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hU0 : Fr φ0 ≤ M := hUreal _ (interior_subset hφ0)
  have hsmall : ∀ ψ, q ψ < r → Fr ψ ≤ 2 * M := by
    intro ψ hψ
    have h1 : Fr (φ0 + ψ) ≤ M := hUreal _ (hball (by
      rw [Seminorm.mem_ball]; simpa using hψ))
    have h2 : Fr ψ ≤ Fr (φ0 + ψ) + Fr φ0 := by
      simp only [hFr]
      rw [← integral_add (hf _).norm (hf _).norm]
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
        ((hf _).norm.add (hf _).norm) (Eventually.of_forall fun t => ?_)
      have : f t ψ = f t (φ0 + ψ) - f t φ0 := by rw [map_add]; ring
      simp only [this]
      exact norm_sub_le _ _
    linarith
  have hscale : ∀ (c : ℝ) (φ : 𝓢(E, ℂ)), Fr (c • φ) = |c| * Fr φ := by
    intro c φ
    simp only [hFr, ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs]
    exact integral_const_mul _ _
  set M' : ℝ := (M : ℝ) + 1
  have hM' : 0 < M' := by positivity
  refine ⟨s, 4 * M' / r, by positivity, fun φ => ?_⟩
  show Fr φ ≤ 4 * M' / r * q φ
  have hq0 : 0 ≤ q φ := apply_nonneg _ _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε * r / (4 * M')
  have hδ : 0 < δ := by positivity
  set c := r / (2 * (q φ + δ))
  have hc : 0 < c := by positivity
  have hcq : q (c • φ) < r := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc]
    rw [show c * q φ = r * (q φ / (2 * (q φ + δ))) by simp only [c]; ring]
    have : q φ / (2 * (q φ + δ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have h := hsmall _ hcq
  rw [hscale, abs_of_pos hc] at h
  have h3 : Fr φ ≤ 2 * M / c := by rw [le_div_iff₀ hc]; linarith
  calc Fr φ ≤ 2 * M / c := h3
    _ ≤ 2 * M' / c := by gcongr; simp [M']
    _ = 4 * M' / r * q φ + ε := by
        simp only [c, δ]; field_simp; ring

end Mo395060


namespace Mo395060

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma hasDerivAt_H (Φ : 𝓢(ℝ × E, ℂ)) (m : ℕ) (x : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m (⇑Φ) (s, x))
      (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) (iteratedFDeriv ℝ (m + 1) (⇑Φ) (s, x))) ((1 : ℝ), (0 : E))) s := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m (⇑Φ)) (s, x) :=
    ((sm Φ (m + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)) _
  have h1 := hd.hasFDerivAt
  rw [fderiv_iteratedFDeriv] at h1
  have h2 : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  exact h1.comp_hasDerivAt s h2

lemma norm_Lc_apply (m : ℕ) (y : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) :
    ‖((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) y) ((1 : ℝ), (0 : E))‖ ≤ ‖y‖ := by
  calc ‖((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) y) ((1 : ℝ), (0 : E))‖ ≤ ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) y‖ * ‖((1 : ℝ), (0 : E))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖y‖ := by
      have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ).norm_map y
      simp [h]

omit [NormedSpace ℝ E] in
lemma weight_le (k : ℕ) (s : ℝ) (x : E) : ‖x‖ ^ k ≤ ‖((s, x) : ℝ × E)‖ ^ k :=
  pow_le_pow_left₀ (norm_nonneg x) (norm_snd_le ((s, x) : ℝ × E)) k

/-- First difference in time. -/
lemma fd (Φ : 𝓢(ℝ × E, ℂ)) (k m : ℕ) (x : E) (a b : ℝ) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑Φ) (a, x) - iteratedFDeriv ℝ m (⇑Φ) (b, x)‖ ≤
      |a - b| * SchwartzMap.seminorm ℝ k (m + 1) Φ := by
  set w : ℝ := ‖x‖ ^ k
  have hw : 0 ≤ w := by positivity
  have key := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => w • iteratedFDeriv ℝ m (⇑Φ) (s, x))
    (f' := fun s => w • (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) (iteratedFDeriv ℝ (m + 1) (⇑Φ) (s, x))) ((1 : ℝ), (0 : E))))
    (C := SchwartzMap.seminorm ℝ k (m + 1) Φ)
    (fun s _ => ((hasDerivAt_H Φ m x s).const_smul w).hasDerivWithinAt)
    (fun s _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      calc w * ‖((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) (iteratedFDeriv ℝ (m + 1) (⇑Φ) (s, x))) ((1 : ℝ), (0 : E))‖
          ≤ w * ‖iteratedFDeriv ℝ (m + 1) (⇑Φ) (s, x)‖ :=
            mul_le_mul_of_nonneg_left (norm_Lc_apply m _) hw
        _ ≤ ‖((s, x) : ℝ × E)‖ ^ k * ‖iteratedFDeriv ℝ (m + 1) (⇑Φ) (s, x)‖ :=
            mul_le_mul_of_nonneg_right (weight_le k s x) (norm_nonneg _)
        _ ≤ _ := le_seminorm ℝ k (m + 1) Φ (s, x))
    (mem_univ b) (mem_univ a)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, Real.norm_eq_abs] at key
  rw [mul_comm |a - b|]
  exact key

/-- Second difference in time. -/
lemma sd (Φ : 𝓢(ℝ × E, ℂ)) (k m : ℕ) (x : E) (M δ : ℝ) (hδ : 0 ≤ δ) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑Φ) (M + δ, x) + iteratedFDeriv ℝ m (⇑Φ) (M - δ, x) -
        (2 : ℝ) • iteratedFDeriv ℝ m (⇑Φ) (M, x)‖ ≤
      δ * δ * SchwartzMap.seminorm ℝ k (m + 2) Φ := by
  set w : ℝ := ‖x‖ ^ k
  have hw : 0 ≤ w := by positivity
  set H := iteratedFDeriv ℝ m (⇑Φ)
  set H1 := iteratedFDeriv ℝ (m + 1) (⇑Φ)
  have key := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => w • (H (s + δ, x) - H (s, x)))
    (f' := fun s => w • (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) (H1 (s + δ, x))) ((1 : ℝ), (0 : E)) -
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) (H1 (s, x))) ((1 : ℝ), (0 : E))))
    (C := δ * SchwartzMap.seminorm ℝ k (m + 2) Φ)
    (fun s _ => ((((hasDerivAt_H Φ m x (s + δ)).comp_add_const s δ).sub
      (hasDerivAt_H Φ m x s)).const_smul w).hasDerivWithinAt)
    (fun s _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, ← ContinuousLinearMap.sub_apply,
        ← LinearIsometryEquiv.map_sub]
      calc w * ‖((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) ℂ) (H1 (s + δ, x) - H1 (s, x))) ((1 : ℝ), (0 : E))‖
          ≤ w * ‖H1 (s + δ, x) - H1 (s, x)‖ := mul_le_mul_of_nonneg_left (norm_Lc_apply m _) hw
        _ ≤ |s + δ - s| * SchwartzMap.seminorm ℝ k (m + 1 + 1) Φ := fd Φ k (m + 1) x _ _
        _ = δ * SchwartzMap.seminorm ℝ k (m + 2) Φ := by
            rw [add_sub_cancel_left, abs_of_nonneg hδ])
    (mem_univ (M - δ)) (mem_univ M)
  simp only [sub_add_cancel] at key
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, Real.norm_eq_abs,
    sub_sub_cancel, abs_of_nonneg hδ] at key
  have : H (M + δ, x) + H (M - δ, x) - (2 : ℝ) • H (M, x) =
      H (M + δ, x) - H (M, x) - (H (M, x) - H (M - δ, x)) := by
    rw [two_smul]; abel
  rw [this]
  linarith

lemma slice_tg (t : ℝ) : Function.HasTemperateGrowth (fun x : E => ((t, x) : ℝ × E)) := by
  have : (fun x : E => ((t, x) : ℝ × E)) =
      (fun _ : E => ((t, 0) : ℝ × E)) + fun x => ContinuousLinearMap.inr ℝ ℝ E x := by
    funext x; simp
  rw [this]
  exact (Function.HasTemperateGrowth.const _).add
    (ContinuousLinearMap.inr ℝ ℝ E).hasTemperateGrowth

omit [NormedSpace ℝ E] in
lemma slice_upper (t : ℝ) :
    ∃ (k : ℕ) (C : ℝ), ∀ x : E, ‖x‖ ≤ C * (1 + ‖((t, x) : ℝ × E)‖) ^ k :=
  ⟨1, 1, fun x => by
    have := norm_snd_le ((t, x) : ℝ × E)
    simp only [pow_one, one_mul]; linarith [norm_nonneg ((t, x) : ℝ × E)]⟩

/-- The time slice of a Schwartz function. -/
noncomputable def slice (t : ℝ) : 𝓢(ℝ × E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.compCLM ℂ (slice_tg t) (slice_upper t)

@[simp] lemma slice_apply (t : ℝ) (Φ : 𝓢(ℝ × E, ℂ)) (x : E) : slice t Φ x = Φ (t, x) := by
  simp [slice]

noncomputable def Ainr (m : ℕ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
    (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E)

lemma norm_Ainr (m : ℕ) (z : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × E) ℂ) :
    ‖Ainr m z‖ ≤ ‖z‖ := by
  calc ‖Ainr m z‖ ≤ ‖Ainr (E := E) m‖ * ‖z‖ := (Ainr m).le_opNorm z
    _ ≤ 1 * ‖z‖ := by
      gcongr
      refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le (G := ℂ)
        (f := fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E)) ?_
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun _ _ => ContinuousLinearMap.norm_inr_le_one _ _ _)
    _ = ‖z‖ := one_mul _

lemma iFD_slice (t : ℝ) (Φ : 𝓢(ℝ × E, ℂ)) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (⇑(slice t Φ)) x = Ainr m (iteratedFDeriv ℝ m (⇑Φ) (t, x)) := by
  have h : (⇑(slice t Φ) : E → ℂ) =
      (fun z => (⇑Φ) (((t : ℝ), (0 : E)) + z)) ∘ (ContinuousLinearMap.inr ℝ ℝ E) := by
    funext y; simp
  have hc : ContDiff ℝ m (fun z : ℝ × E => Φ (((t : ℝ), (0 : E)) + z)) :=
    (sm Φ m).comp (contDiff_const.add contDiff_id)
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc x le_rfl,
    iteratedFDeriv_comp_add_left]
  simp [Ainr]

lemma p_slice (t : ℝ) (Φ : 𝓢(ℝ × E, ℂ)) (k m : ℕ) :
    SchwartzMap.seminorm ℝ k m (slice t Φ) ≤ SchwartzMap.seminorm ℝ k m Φ := by
  refine seminorm_le_bound ℝ k m _ (apply_nonneg _ _) fun x => ?_
  rw [iFD_slice]
  calc ‖x‖ ^ k * ‖Ainr m (iteratedFDeriv ℝ m (⇑Φ) (t, x))‖
      ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑Φ) (t, x)‖ :=
        mul_le_mul_of_nonneg_left (norm_Ainr _ _) (by positivity)
    _ ≤ ‖((t, x) : ℝ × E)‖ ^ k * ‖iteratedFDeriv ℝ m (⇑Φ) (t, x)‖ :=
        mul_le_mul_of_nonneg_right (weight_le k t x) (norm_nonneg _)
    _ ≤ _ := le_seminorm ℝ k m Φ (t, x)

lemma p_slice_sub (a b : ℝ) (Φ : 𝓢(ℝ × E, ℂ)) (k m : ℕ) :
    SchwartzMap.seminorm ℝ k m (slice a Φ - slice b Φ) ≤
      |a - b| * SchwartzMap.seminorm ℝ k (m + 1) Φ := by
  refine seminorm_le_bound ℝ k m _ (by positivity) fun x => ?_
  rw [iFD_sub, iFD_slice, iFD_slice, ← map_sub]
  exact (mul_le_mul_of_nonneg_left (norm_Ainr _ _) (by positivity)).trans (fd Φ k m x a b)

/-- The second-difference combination of three slices. -/
noncomputable def sdiff2 (Φ : 𝓢(ℝ × E, ℂ)) (M δ : ℝ) : 𝓢(E, ℂ) :=
  slice M Φ - (1 / 2 : ℝ) • slice (M - δ) Φ - (1 / 2 : ℝ) • slice (M + δ) Φ

lemma p_sdiff2 (Φ : 𝓢(ℝ × E, ℂ)) (M δ : ℝ) (hδ : 0 ≤ δ) (k m : ℕ) :
    SchwartzMap.seminorm ℝ k m (sdiff2 Φ M δ) ≤ δ * δ / 2 * SchwartzMap.seminorm ℝ k (m + 2) Φ := by
  refine seminorm_le_bound ℝ k m _ (by positivity) fun x => ?_
  simp only [sdiff2]
  rw [iFD_sub, iFD_sub, iFD_smul, iFD_smul, iFD_slice, iFD_slice, iFD_slice, ← map_smul,
    ← map_smul, ← map_sub, ← map_sub]
  set H := iteratedFDeriv ℝ m (⇑Φ)
  have e : H (M, x) - (1 / 2 : ℝ) • H (M - δ, x) - (1 / 2 : ℝ) • H (M + δ, x) =
      (-(1 / 2) : ℝ) • (H (M + δ, x) + H (M - δ, x) - (2 : ℝ) • H (M, x)) := by
    simp only [smul_sub, smul_add, smul_smul]; norm_num; abel
  rw [e]
  have h2 := sd Φ k m x M δ hδ
  calc ‖x‖ ^ k * ‖Ainr m ((-(1 / 2) : ℝ) • (H (M + δ, x) + H (M - δ, x) - (2 : ℝ) • H (M, x)))‖
      ≤ ‖x‖ ^ k * ‖(-(1 / 2) : ℝ) • (H (M + δ, x) + H (M - δ, x) - (2 : ℝ) • H (M, x))‖ :=
        mul_le_mul_of_nonneg_left (norm_Ainr _ _) (by positivity)
    _ = (1 / 2) * (‖x‖ ^ k * ‖H (M + δ, x) + H (M - δ, x) - (2 : ℝ) • H (M, x)‖) := by
        rw [norm_smul]; norm_num; ring
    _ ≤ _ := by nlinarith

end Slice

end Mo395060

namespace Mo395060

section Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mesh size at level `J`. -/
noncomputable def hh (T : ℝ) (J : ℕ) : ℝ := T / 2 ^ J
/-- Cell index at level `J`. -/
noncomputable def cc (T : ℝ) (J : ℕ) (t : ℝ) : ℕ := ⌊t / hh T J⌋₊
/-- Position inside the cell. -/
noncomputable def ll (T : ℝ) (J : ℕ) (t : ℝ) : ℝ := t / hh T J - cc T J t

/-- Piecewise-linear interpolation of the slices at level `J`. -/
noncomputable def II (T : ℝ) (Φ : 𝓢(ℝ × E, ℂ)) (J : ℕ) (t : ℝ) : 𝓢(E, ℂ) :=
  (1 - ll T J t) • slice (cc T J t * hh T J) Φ + ll T J t • slice ((cc T J t + 1) * hh T J) Φ

lemma hh_pos {T : ℝ} (hT : 0 < T) (J : ℕ) : 0 < hh T J := by unfold hh; positivity

lemma hh_succ (T : ℝ) (J : ℕ) : hh T (J + 1) = hh T J / 2 := by
  unfold hh; rw [pow_succ]; field_simp

lemma ll_nonneg {T : ℝ} (hT : 0 < T) (J : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ll T J t := by
  unfold ll cc
  have : 0 ≤ t / hh T J := div_nonneg ht (hh_pos hT J).le
  linarith [Nat.floor_le this]

lemma ll_lt_one (T : ℝ) (J : ℕ) (t : ℝ) : ll T J t < 1 := by
  unfold ll cc
  linarith [Nat.lt_floor_add_one (t / hh T J)]

lemma cc_le {T : ℝ} (hT : 0 < T) (J : ℕ) {t : ℝ} (ht : t ≤ T) : cc T J t ≤ 2 ^ J := by
  unfold cc
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (hh_pos hT J)]
  unfold hh
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]
  exact ht

lemma t_eq {T : ℝ} (hT : 0 < T) (J : ℕ) (t : ℝ) :
    t = (cc T J t + ll T J t) * hh T J := by
  unfold ll
  rw [add_sub_cancel, div_mul_cancel₀ _ (hh_pos hT J).ne']

/-- One refinement step changes the interpolant by a multiple (in `[0,1]`) of a second difference. -/
lemma step {T : ℝ} (hT : 0 < T) (Φ : 𝓢(ℝ × E, ℂ)) (J : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ II T Φ (J + 1) t - II T Φ J t =
      μ • sdiff2 Φ ((cc T J t + 1 / 2) * hh T J) (hh T J / 2) := by
  set h := hh T J with hh_def
  have hpos : 0 < h := hh_pos hT J
  set u := t / h with hu
  have hu0 : 0 ≤ u := div_nonneg ht hpos.le
  set c := cc T J t with hc
  have hcu : (c : ℝ) ≤ u := Nat.floor_le hu0
  have huc : u < c + 1 := Nat.lt_floor_add_one u
  have hl : ll T J t = u - c := rfl
  have hu2 : t / hh T (J + 1) = 2 * u := by
    rw [hh_succ, ← hh_def, hu]; field_simp
  have hM1 : (c + 1 / 2 : ℝ) * h - h / 2 = c * h := by ring
  have hM2 : (c + 1 / 2 : ℝ) * h + h / 2 = (c + 1) * h := by ring
  simp only [sdiff2, hM1, hM2]
  by_cases hlam : u - c < 1 / 2
  · have hc2 : cc T (J + 1) t = 2 * c := by
      unfold cc; rw [hu2, Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
    have hl2 : ll T (J + 1) t = 2 * (u - c) := by
      unfold ll; rw [hc2, hu2]; push_cast; ring
    refine ⟨2 * (u - c), by linarith, by linarith, ?_⟩
    simp only [II, hc2, hl2, hh_succ, ← hc, ← hh_def, hl]
    have e1 : ((2 * c : ℕ) : ℝ) * (h / 2) = c * h := by push_cast; ring
    have e2 : (((2 * c : ℕ) : ℝ) + 1) * (h / 2) = (c + 1 / 2) * h := by push_cast; ring
    rw [e1, e2]
    module
  · have hc2 : cc T (J + 1) t = 2 * c + 1 := by
      unfold cc; rw [hu2, Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
    have hl2 : ll T (J + 1) t = 2 * (u - c) - 1 := by
      unfold ll; rw [hc2, hu2]; push_cast; ring
    refine ⟨2 - 2 * (u - c), by linarith, by linarith, ?_⟩
    simp only [II, hc2, hl2, hh_succ, ← hc, ← hh_def, hl]
    have e1 : ((2 * c + 1 : ℕ) : ℝ) * (h / 2) = (c + 1 / 2) * h := by push_cast; ring
    have e2 : (((2 * c + 1 : ℕ) : ℝ) + 1) * (h / 2) = (c + 1) * h := by push_cast; ring
    rw [e1, e2]
    module

lemma p_add_smul (p : Seminorm ℝ 𝓢(E, ℂ)) (a b : ℝ) (x y : 𝓢(E, ℂ)) :
    p (a • x + b • y) ≤ |a| * p x + |b| * p y := by
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The interpolant is close to the true slice. -/
lemma p_II_sub {T : ℝ} (hT : 0 < T) (Φ : 𝓢(ℝ × E, ℂ)) (J : ℕ) {t : ℝ} (ht : 0 ≤ t) (k m : ℕ) :
    SchwartzMap.seminorm ℝ k m (II T Φ J t - slice t Φ) ≤
      hh T J * SchwartzMap.seminorm ℝ k (m + 1) Φ := by
  set h := hh T J
  set c := cc T J t
  set l := ll T J t
  have hl0 := ll_nonneg hT J ht
  have hl1 := ll_lt_one T J t
  have hpos := hh_pos hT J
  have htc := t_eq hT J t
  have e : II T Φ J t - slice t Φ =
      (1 - l) • (slice (c * h) Φ - slice t Φ) + l • (slice ((c + 1) * h) Φ - slice t Φ) := by
    simp only [II]; module
  rw [e]
  refine (p_add_smul _ _ _ _ _).trans ?_
  have h1 := p_slice_sub (c * h) t Φ k m
  have h2 := p_slice_sub ((c + 1) * h) t Φ k m
  have a1 : |(c : ℝ) * h - t| ≤ h := by
    rw [abs_le]; constructor <;> nlinarith
  have a2 : |((c : ℝ) + 1) * h - t| ≤ h := by
    rw [abs_le]; constructor <;> nlinarith
  set P := SchwartzMap.seminorm ℝ k (m + 1) Φ
  have hP : 0 ≤ P := apply_nonneg _ _
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l), abs_of_nonneg hl0]
  calc (1 - l) * SchwartzMap.seminorm ℝ k m (slice (c * h) Φ - slice t Φ) +
        l * SchwartzMap.seminorm ℝ k m (slice ((c + 1) * h) Φ - slice t Φ)
      ≤ (1 - l) * (h * P) + l * (h * P) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right a1 hP)) (by linarith))
          (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right a2 hP)) hl0)
    _ = h * P := by ring

/-- The piecewise-constant approximation is close to the true slice. -/
lemma p_PC_sub {T : ℝ} (hT : 0 < T) (Φ : 𝓢(ℝ × E, ℂ)) (J : ℕ) {t : ℝ} (ht : 0 ≤ t) (k m : ℕ) :
    SchwartzMap.seminorm ℝ k m (slice (cc T J t * hh T J) Φ - slice t Φ) ≤
      hh T J * SchwartzMap.seminorm ℝ k (m + 1) Φ := by
  have hl0 := ll_nonneg hT J ht
  have hl1 := ll_lt_one T J t
  have hpos := hh_pos hT J
  have htc := t_eq hT J t
  refine (p_slice_sub _ _ Φ k m).trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
  rw [abs_le]; constructor <;> nlinarith

lemma tendsto_hh {T : ℝ} : Tendsto (fun J => hh T J) atTop (𝓝 0) := by
  have : (fun J => hh T J) = fun J : ℕ => T * (1 / 2 : ℝ) ^ J := by
    funext J; unfold hh; rw [one_div, inv_pow]; ring
  rw [this, ← mul_zero T]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul T

lemma tendsto_of_p_bound {a : ℕ → 𝓢(E, ℂ)} {b : 𝓢(E, ℂ)} {T : ℝ} (Φ : 𝓢(ℝ × E, ℂ))
    (hb : ∀ J k m, SchwartzMap.seminorm ℝ k m (a J - b) ≤
      hh T J * SchwartzMap.seminorm ℝ k (m + 1) Φ) :
    Tendsto a atTop (𝓝 b) := by
  rw [(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]
  rintro ⟨k, m⟩ ε hε
  have ht := (tendsto_hh (T := T)).mul_const (SchwartzMap.seminorm ℝ k (m + 1) Φ)
  rw [zero_mul] at ht
  filter_upwards [ht (Iio_mem_nhds hε)] with J hJ
  exact lt_of_le_of_lt (hb J k m) hJ

end Interp

end Mo395060

namespace Mo395060

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sums of Schwartz seminorms with a derivative shift `j`. -/
noncomputable def Q (s : Finset (ℕ × ℕ)) (j : ℕ) (Φ : 𝓢(ℝ × E, ℂ)) : ℝ :=
  ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 (i.2 + j) Φ

lemma Q_nonneg (s : Finset (ℕ × ℕ)) (j : ℕ) (Φ : 𝓢(ℝ × E, ℂ)) : 0 ≤ Q s j Φ :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

lemma q_le_sum (s : Finset (ℕ × ℕ)) (φ : 𝓢(E, ℂ)) :
    s.sup (schwartzSeminormFamily ℝ E ℂ) φ ≤ ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ := by
  have h := Seminorm.le_def.1 (Seminorm.finset_sup_le_sum (schwartzSeminormFamily ℝ E ℂ) s) φ
  simp at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ => rfl)

lemma q_slice (s : Finset (ℕ × ℕ)) (t : ℝ) (Φ : 𝓢(ℝ × E, ℂ)) :
    s.sup (schwartzSeminormFamily ℝ E ℂ) (slice t Φ) ≤ Q s 0 Φ :=
  (q_le_sum s _).trans (Finset.sum_le_sum fun i _ => p_slice t Φ i.1 i.2)

lemma q_sdiff2 (s : Finset (ℕ × ℕ)) (Φ : 𝓢(ℝ × E, ℂ)) (M δ : ℝ) (hδ : 0 ≤ δ) :
    s.sup (schwartzSeminormFamily ℝ E ℂ) (sdiff2 Φ M δ) ≤ δ * δ / 2 * Q s 2 Φ := by
  refine (q_le_sum s _).trans ?_
  rw [Q, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => p_sdiff2 Φ M δ hδ i.1 i.2

lemma enorm_rsmul_le {r : ℝ} (hr : |r| ≤ 1) (z : ℂ) : ‖r • z‖ₑ ≤ ‖z‖ₑ := by
  rw [enorm_smul]
  calc ‖r‖ₑ * ‖z‖ₑ ≤ 1 * ‖z‖ₑ := by
        gcongr; rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.2 hr
    _ = ‖z‖ₑ := one_mul _

/-- The dominating function. -/
noncomputable def Dom (T : ℝ) (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ)) (Φ : 𝓢(ℝ × E, ℂ)) (t : ℝ) : ℝ≥0∞ :=
  (∑ i ∈ Finset.range 3, ‖f t (slice ((i : ℝ) * T) Φ)‖ₑ) +
    ∑' j : ℕ, ∑ c ∈ Finset.range (2 ^ j + 1),
      ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ

lemma II_bound {T : ℝ} (hT : 0 < T) (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ)) (Φ : 𝓢(ℝ × E, ℂ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (J : ℕ) :
    ‖f t (II T Φ J t)‖ₑ ≤ (∑ i ∈ Finset.range 3, ‖f t (slice ((i : ℝ) * T) Φ)‖ₑ) +
      ∑ j ∈ Finset.range J, ∑ c ∈ Finset.range (2 ^ j + 1),
        ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    have hc := cc_le hT 0 ht.2
    simp only [pow_zero] at hc
    have hl0 := ll_nonneg hT 0 ht.1
    have hl1 := ll_lt_one T 0 t
    have hh0 : hh T 0 = T := by simp [hh]
    set c := cc T 0 t
    set l := ll T 0 t
    simp only [II, hh0, map_add, ContinuousLinearMap.map_smul_of_tower]
    refine (enorm_add_le _ _).trans ?_
    refine (add_le_add (enorm_rsmul_le (by rw [abs_le]; constructor <;> linarith) _)
      (enorm_rsmul_le (by rw [abs_le]; constructor <;> linarith) _)).trans ?_
    have e : ((c : ℝ) + 1) * T = ((c + 1 : ℕ) : ℝ) * T := by push_cast; ring
    rw [e]
    have hne : c ≠ c + 1 := by omega
    rw [← Finset.sum_pair (f := fun i : ℕ => ‖f t (slice ((i : ℝ) * T) Φ)‖ₑ) hne]
    exact Finset.sum_le_sum_of_subset (by intro i; simp; omega)
  | succ J ih =>
    rw [Finset.sum_range_succ (fun j => ∑ c ∈ Finset.range (2 ^ j + 1),
      ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ) J, ← add_assoc]
    have h1 : ‖f t (II T Φ (J + 1) t)‖ₑ ≤
        ‖f t (II T Φ J t)‖ₑ + ‖f t (II T Φ (J + 1) t - II T Φ J t)‖ₑ := by
      rw [map_sub]
      calc ‖f t (II T Φ (J + 1) t)‖ₑ
          = ‖f t (II T Φ J t) + (f t (II T Φ (J + 1) t) - f t (II T Φ J t))‖ₑ := by
            rw [add_sub_cancel]
        _ ≤ _ := enorm_add_le _ _
    refine h1.trans (add_le_add ih ?_)
    obtain ⟨μ, hμ0, hμ1, hμ⟩ := step hT Φ J ht.1
    rw [hμ, ContinuousLinearMap.map_smul_of_tower]
    refine (enorm_rsmul_le (by rw [abs_le]; constructor <;> linarith) _).trans ?_
    exact Finset.single_le_sum (f := fun c : ℕ =>
        ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T J) (hh T J / 2))‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le (cc_le hT J ht.2)))

lemma slice_le_Dom {T : ℝ} (hT : 0 < T) (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ)) (Φ : 𝓢(ℝ × E, ℂ))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖f t (slice t Φ)‖ₑ ≤ Dom T f Φ t := by
  have hlim : Tendsto (fun J => II T Φ J t) atTop (𝓝 (slice t Φ)) :=
    tendsto_of_p_bound Φ fun J k m => p_II_sub hT Φ J ht.1 k m
  have h2 : Tendsto (fun J => ‖f t (II T Φ J t)‖ₑ) atTop (𝓝 ‖f t (slice t Φ)‖ₑ) :=
    (((f t).continuous.tendsto _).comp hlim).enorm
  refine le_of_tendsto' h2 fun J => (II_bound hT f Φ ht J).trans ?_
  exact add_le_add le_rfl (ENNReal.sum_le_tsum _)

lemma meas_slice {T : ℝ} (hT : 0 < T) (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ))
    (hf : ∀ φ : 𝓢(E, ℂ), IntegrableOn (fun t => f t φ) (Icc 0 T)) (Φ : 𝓢(ℝ × E, ℂ)) :
    AEStronglyMeasurable (fun t => f t (slice t Φ)) (volume.restrict (Icc 0 T)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun J t => f t (slice (cc T J t * hh T J) Φ)) (fun J => ?_) ?_
  · have hm : Measurable (cc T J) := Nat.measurable_floor.comp (measurable_id.div_const _)
    have hsum : AEStronglyMeasurable (fun t => ∑ i ∈ Finset.range (2 ^ J + 1),
        (({t | cc T J t = i} : Set ℝ).indicator
          (fun t => f t (slice ((i : ℝ) * hh T J) Φ)) t)) (volume.restrict (Icc 0 T)) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hf _).aestronglyMeasurable.indicator (hm (measurableSet_singleton i))
    refine hsum.congr ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (cc_le hT J ht.2)))]
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    exact ((f t).continuous.tendsto _).comp
      (tendsto_of_p_bound Φ fun J k m => p_PC_sub hT Φ J ht.1 k m)

lemma lint_bound {T : ℝ} (hT : 0 < T) (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ))
    (hf : ∀ φ : 𝓢(E, ℂ), IntegrableOn (fun t => f t φ) (Icc 0 T))
    {s : Finset (ℕ × ℕ)} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : 𝓢(E, ℂ), ∫ t in Icc 0 T, ‖f t φ‖ ≤ C * s.sup (schwartzSeminormFamily ℝ E ℂ) φ)
    (Φ : 𝓢(ℝ × E, ℂ)) :
    ∫⁻ t in Icc 0 T, Dom T f Φ t ≤
      ENNReal.ofReal (3 * C * Q s 0 Φ + C * T ^ 2 / 2 * Q s 2 Φ) := by
  have hL : ∀ φ, ∫⁻ t in Icc 0 T, ‖f t φ‖ₑ ≤
      ENNReal.ofReal (C * s.sup (schwartzSeminormFamily ℝ E ℂ) φ) := fun φ => by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hf φ)]
    exact ENNReal.ofReal_le_ofReal (hb φ)
  have hm : ∀ φ, AEMeasurable (fun t => ‖f t φ‖ₑ) (volume.restrict (Icc 0 T)) :=
    fun φ => (hf φ).aestronglyMeasurable.enorm
  have hQ0 := Q_nonneg s 0 Φ
  have hQ2 := Q_nonneg s 2 Φ
  set K : ℝ := C * T ^ 2 / 4 * Q s 2 Φ with hK
  have hK0 : 0 ≤ K := by positivity
  unfold Dom
  rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun i _ => hm _),
    lintegral_finsetSum' _ fun i _ => hm _,
    lintegral_tsum fun j => Finset.aemeasurable_fun_sum _ fun c _ => hm _]
  have hin : ∀ j : ℕ, ∫⁻ t in Icc 0 T, ∑ c ∈ Finset.range (2 ^ j + 1),
      ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ =
      ∑ c ∈ Finset.range (2 ^ j + 1),
        ∫⁻ t in Icc 0 T, ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ :=
    fun j => lintegral_finsetSum' _ fun c _ => hm _
  simp_rw [hin]
  have hA : ∑ i ∈ Finset.range 3, ∫⁻ t in Icc 0 T, ‖f t (slice ((i : ℝ) * T) Φ)‖ₑ ≤
      ENNReal.ofReal (3 * C * Q s 0 Φ) := by
    calc ∑ i ∈ Finset.range 3, ∫⁻ t in Icc 0 T, ‖f t (slice ((i : ℝ) * T) Φ)‖ₑ
        ≤ ∑ i ∈ Finset.range 3, ENNReal.ofReal (C * Q s 0 Φ) :=
          Finset.sum_le_sum fun i _ => (hL _).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (q_slice s _ Φ) hC))
      _ = ENNReal.ofReal (3 * C * Q s 0 Φ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; push_cast; ring
  have hB : ∀ j : ℕ, ∑ c ∈ Finset.range (2 ^ j + 1),
      ∫⁻ t in Icc 0 T, ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ ≤
      ENNReal.ofReal (K * (1 / 2) ^ j) := by
    intro j
    have hδ : 0 ≤ hh T j / 2 := by have := hh_pos hT j; positivity
    calc ∑ c ∈ Finset.range (2 ^ j + 1),
          ∫⁻ t in Icc 0 T, ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ
        ≤ ∑ c ∈ Finset.range (2 ^ j + 1),
            ENNReal.ofReal (C * (hh T j / 2 * (hh T j / 2) / 2 * Q s 2 Φ)) :=
          Finset.sum_le_sum fun c _ => (hL _).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (q_sdiff2 s Φ _ _ hδ) hC))
      _ = ENNReal.ofReal ((2 ^ j + 1 : ℕ) * (C * (hh T j / 2 * (hh T j / 2) / 2 * Q s 2 Φ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (K * (1 / 2) ^ j) := by
          apply ENNReal.ofReal_le_ofReal
          have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
          have e : ((2 ^ j + 1 : ℕ) : ℝ) * (C * (hh T j / 2 * (hh T j / 2) / 2 * Q s 2 Φ)) =
              (C * T ^ 2 * Q s 2 Φ) * ((2 ^ j + 1) / (8 * (2 ^ j) ^ 2)) := by
            unfold hh; push_cast; field_simp; ring
          have e2 : K * (1 / 2) ^ j = (C * T ^ 2 * Q s 2 Φ) * (2 * 2 ^ j / (8 * (2 ^ j) ^ 2)) := by
            rw [hK, div_pow, one_pow]; field_simp; ring
          rw [e, e2]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
  have hsum : ∑' j : ℕ, ENNReal.ofReal (K * (1 / 2) ^ j) = ENNReal.ofReal (2 * K) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((summable_geometric_two).mul_left K), tsum_mul_left, tsum_geometric_two]
    ring_nf
  calc (∑ i ∈ Finset.range 3, ∫⁻ t in Icc 0 T, ‖f t (slice ((i : ℝ) * T) Φ)‖ₑ) +
        ∑' j : ℕ, ∑ c ∈ Finset.range (2 ^ j + 1),
          ∫⁻ t in Icc 0 T, ‖f t (sdiff2 Φ (((c : ℝ) + 1 / 2) * hh T j) (hh T j / 2))‖ₑ
      ≤ ENNReal.ofReal (3 * C * Q s 0 Φ) + ENNReal.ofReal (2 * K) :=
        add_le_add hA ((ENNReal.tsum_le_tsum hB).trans hsum.le)
    _ = ENNReal.ofReal (3 * C * Q s 0 Φ + C * T ^ 2 / 2 * Q s 2 Φ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [hK]; ring

lemma key {T : ℝ} (hT : 0 < T) (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ))
    (hf : ∀ φ : 𝓢(E, ℂ), IntegrableOn (fun t => f t φ) (Icc 0 T))
    {s : Finset (ℕ × ℕ)} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : 𝓢(E, ℂ), ∫ t in Icc 0 T, ‖f t φ‖ ≤ C * s.sup (schwartzSeminormFamily ℝ E ℂ) φ)
    (Φ : 𝓢(ℝ × E, ℂ)) :
    IntegrableOn (fun t => f t (slice t Φ)) (Icc 0 T) ∧
      ‖∫ t in Icc 0 T, f t (slice t Φ)‖ ≤ 3 * C * Q s 0 Φ + C * T ^ 2 / 2 * Q s 2 Φ := by
  have hle : ∫⁻ t in Icc 0 T, ‖f t (slice t Φ)‖ₑ ≤
      ENNReal.ofReal (3 * C * Q s 0 Φ + C * T ^ 2 / 2 * Q s 2 Φ) :=
    (setLIntegral_mono' measurableSet_Icc fun t ht => slice_le_Dom hT f Φ ht).trans
      (lint_bound hT f hf hC hb Φ)
  refine ⟨⟨meas_slice hT f hf Φ, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩, ?_⟩
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp_rw [ofReal_norm_eq_enorm]
  have hQ0 := Q_nonneg s 0 Φ
  have hQ2 := Q_nonneg s 2 Φ
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma seminorm_RC (k m : ℕ) (Φ : 𝓢(ℝ × E, ℂ)) :
    SchwartzMap.seminorm ℝ k m Φ = SchwartzMap.seminorm ℂ k m Φ := by
  rw [SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]

theorem main_general (T : ℝ) (hT : 0 ≤ T) (f : ℝ → (𝓢(E, ℂ) →L[ℂ] ℂ))
    (hf : ∀ φ : 𝓢(E, ℂ), IntegrableOn (fun t => f t φ) (Icc 0 T)) :
    ∃ Λ : 𝓢(ℝ × E, ℂ) →L[ℂ] ℂ, ∀ Φ : 𝓢(ℝ × E, ℂ),
      ∃ sl : ℝ → 𝓢(E, ℂ), (∀ t x, sl t x = Φ (t, x)) ∧
        IntegrableOn (fun t => f t (sl t)) (Icc 0 T) ∧ Λ Φ = ∫ t in Icc 0 T, f t (sl t) := by
  rcases hT.eq_or_lt with h0 | hpos
  · subst h0
    have hz : volume (Icc (0 : ℝ) 0) = 0 := by simp
    refine ⟨0, fun Φ => ⟨fun t => slice t Φ, fun t x => slice_apply t Φ x, ?_, ?_⟩⟩
    · rw [IntegrableOn, Measure.restrict_eq_zero.2 hz]; exact integrable_zero_measure
    · rw [setIntegral_measure_zero _ hz]; rfl
  · obtain ⟨s, C, hC, hb⟩ := baire_bound f hf
    have K := fun Φ => key hpos f hf hC hb Φ
    set s' : Finset (ℕ × ℕ) := s ∪ s.image (fun i => (i.1, i.2 + 2))
    have hQ : ∀ j ∈ ({0, 2} : Finset ℕ), ∀ Φ : 𝓢(ℝ × E, ℂ),
        Q s j Φ ≤ s.card * s'.sup (schwartzSeminormFamily ℂ (ℝ × E) ℂ) Φ := by
      intro j hj Φ
      rw [Q, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
      rw [seminorm_RC]
      have hmem : (i.1, i.2 + j) ∈ s' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp [s', hi]
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
      have hle := Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ (ℝ × E) ℂ)
        (x := Φ) hmem
      rw [schwartzSeminormFamily_apply] at hle
      exact hle
    refine ⟨SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
      (fun Φ => ∫ t in Icc 0 T, f t (slice t Φ)) ?_ ?_ ?_,
      fun Φ => ⟨fun t => slice t Φ, fun t x => slice_apply t Φ x, (K Φ).1, rfl⟩⟩
    · intro Φ Ψ
      simp only [map_add]
      exact integral_add (K Φ).1 (K Ψ).1
    · intro a Φ
      simp only [map_smul, smul_eq_mul, RingHom.id_apply]
      exact integral_const_mul a _
    · refine ⟨s', (3 * C + C * T ^ 2 / 2) * s.card, by positivity, fun Φ => ?_⟩
      have h0 := hQ 0 (by simp) Φ
      have h2 := hQ 2 (by simp) Φ
      refine (K Φ).2.trans ?_
      have hC2 : 0 ≤ C * T ^ 2 / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 3 * C),
        mul_le_mul_of_nonneg_left h2 hC2]

end Main

end Mo395060

theorem OMA.solution : type_of% @OMA.S_mo_395060.main :=
  fun _ T hT f hf => Mo395060.main_general T hT f hf
