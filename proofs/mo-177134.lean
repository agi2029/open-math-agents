import OMAStatements.S_mo_177134

namespace OMA.S_mo_177134

open Filter Topology

private noncomputable def K (s u : ℝ) :=
  u^2 / (max 0 u + max 0 (1-u) * Real.exp s)

private theorem kc : Continuous (Function.uncurry K) := by
  unfold Function.uncurry K
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  rintro ⟨s,u⟩
  have he := Real.exp_pos s
  change max 0 u + max 0 (1-u)*Real.exp s ≠ 0
  by_cases hu : 0 < u
  · exact (add_pos_of_pos_of_nonneg (lt_max_of_lt_right hu)
      (mul_nonneg (le_max_left _ _) he.le)).ne'
  · have h : 0 < 1-u := by linarith
    exact (add_pos_of_nonneg_of_pos (le_max_left _ _)
      (mul_pos (lt_max_of_lt_right h) he)).ne'

private theorem pc : Continuous p := by
  unfold p
  exact (continuous_const.add (Real.continuous_exp.comp continuous_id.neg)).inv₀ (fun x => by dsimp; positivity)

private theorem pd (t : ℝ) : HasDerivAt p (p t*(1-p t)) t := by
  have h := ((((hasDerivAt_id' t).fun_neg.exp).const_add 1).inv (by dsimp; positivity))
  convert h using 1 <;> try rfl
  unfold p
  field_simp
  ring

private theorem ident (s t : ℝ) :
    shifted s t = (Real.exp s - 1) * (K s (p (t+s)) * (p (t+s)*(1-p (t+s)))) := by
  have h : 0 < p (t+s) := by unfold p; positivity
  have h' : p (t+s) ≤ 1 := by
    unfold p
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(t+s))])
  unfold shifted bracket K
  rw [max_eq_right h.le, max_eq_right (sub_nonneg.mpr h')]
  have et : Real.exp (-t) = Real.exp (-(t+s)) * Real.exp s := by
    rw [← Real.exp_add, show -(t+s)+s = -t by ring]
  have hp := Real.exp_pos (-(t+s))
  have hs := Real.exp_pos s
  have hn : 0 < p (t+s)+(1-p (t+s))*Real.exp s :=
    add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr h') hs.le)
  unfold p at hn ⊢
  rw [et]
  field_simp
  ring_nf
  field_simp
  ring

private noncomputable def I (s : ℝ) := ∫ u in (0:ℝ)..1, K s u

private theorem iz : I 0 = 1/3 := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => t^3/3) (x^2) x := by
    convert ((hasDerivAt_id' x).pow 3).div_const 3 using 1 <;> try rfl
    norm_num
  unfold I
  have eq : (∫ u in (0:ℝ)..1, K 0 u) = ∫ u in (0:ℝ)..1, u^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    unfold K
    rw [max_eq_right hx.1, max_eq_right (sub_nonneg.mpr hx.2), Real.exp_zero]
    ring_nf
  rw [eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d x) ((by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _)]
  norm_num

end OMA.S_mo_177134

open OMA.S_mo_177134 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_177134.main := by
  refine ⟨?_, pd, ?_, ?_, ?_, ?_, fun s => (Real.exp s - 1)*I s, by simp, ?_, ?_⟩
  · intro a b hab
    unfold p
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)])
  · intro e q z
    simp only [ham,mul_eq_zero,sub_eq_zero]
    tauto
  · intro e z hz
    apply strictMono_of_deriv_pos
    intro t
    obtain ⟨hl,hu,hd⟩ := hz t
    rw [hd.deriv]
    exact mul_pos hl (sub_pos.mpr hu)
  · intro e q z
    constructor
    · convert (((hasDerivAt_id' q).const_sub z).mul_const z).mul_const (1+e-z) using 1 <;> try rfl
      ring
    · have h := hasDerivAt_id' z
      convert (((h.sub_const q).fun_mul h).fun_mul (h.const_sub (1+e))) using 1 <;> try rfl
      ring
  · intro t
    rw [ident]
    simp
  · have hi : Continuous I :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' kc 0 1
    have d := hasDerivAt_iff_tendsto_slope_zero.mp ((Real.hasDerivAt_exp 0).sub_const 1)
    have h := d.mul (hi.continuousAt (x := 0)).continuousWithinAt
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa [smul_eq_mul, iz,mul_assoc] using h
  · intro s
    have hk : Continuous (K s) := kc.comp (continuous_const.prodMk continuous_id)
    let P := fun y : ℝ => ∫ u in (0:ℝ)..y, K s u
    have hp : Continuous P := intervalIntegral.continuous_primitive (fun _ _ => hk.intervalIntegrable _ _) 0
    have e (R : ℝ) : (∫ t in (-R-s)..(R-s), shifted s t) =
        (Real.exp s - 1)*(P (p R)-P (p (-R))) := by
      simp only [ident, intervalIntegral.integral_const_mul]
      have hd (x : ℝ) : HasDerivAt (fun t => p (t+s)) (p (x+s)*(1-p (x+s))) x := by
        simpa using! (pd (x+s)).comp x ((hasDerivAt_id' x).add_const s)
      have hh := intervalIntegral.integral_comp_mul_deriv (a := -R-s) (b := R-s)
        (f := fun t => p (t+s)) (f' := fun t => p (t+s)*(1-p (t+s)))
        (fun x _ => hd x) (by have := pc; fun_prop) hk
      unfold P
      rw [intervalIntegral.integral_interval_sub_left (hk.intervalIntegrable _ _)
        (hk.intervalIntegrable _ _)]
      simpa [Function.comp_def] using congrArg (fun z => (Real.exp s - 1)*z) hh
    have h1 : Tendsto p atTop (𝓝 1) := by
      simpa [p,Function.comp_def] using! (Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1).inv₀ (by norm_num)
    have h0 : Tendsto (fun x => p (-x)) atTop (𝓝 0) := by
      simpa [p,Function.comp_def] using! (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop (1:ℝ) Real.tendsto_exp_atTop))
    simp_rw [e]
    have h := ((hp.continuousAt.tendsto.comp h1).sub
      (hp.continuousAt.tendsto.comp h0)).const_mul (Real.exp s - 1)
    simpa [P,I,Function.comp_def] using h
