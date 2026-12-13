import OMAStatements.S_mo_156757

namespace OMA.S_mo_156757

end OMA.S_mo_156757

open OMA.S_mo_156757

theorem OMA.solution : type_of% @OMA.S_mo_156757.main := by
  intro X E _ _ _ f hf r hr Z
  constructor
  · rintro ⟨g,hg,hz,b,hb,hbr,he⟩
    let c := (r+b)/2
    have hc : b < c := by unfold c; linarith
    have hcb : 0 < c-b := sub_pos.mpr hc
    let w := fun x => max 0 (min 1 ((c - ‖f x‖)/(c-b)))
    have hw : Continuous w :=
      continuous_const.max (continuous_const.min ((continuous_const.sub hf.norm).div_const _))
    let h := fun x => f x + w x • (g x - f x)
    refine ⟨c, hb.trans_lt hc, by unfold c; linarith, h,
      hf.add (hw.smul (hg.sub hf)), ?_, ?_⟩
    · intro x
      rw [← hz x]
      by_cases hxb : ‖f x‖ ≤ b
      · have h1 : 1 ≤ (c - ‖f x‖)/(c-b) := (le_div_iff₀ hcb).mpr (by linarith)
        have we : w x = 1 := by simp [w,min_eq_left h1]
        simp [h,we]
      have hx := lt_of_not_ge hxb
      have small : ‖w x • (g x - f x)‖ ≤ b := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w x from le_max_left _ _)]
        have hle : w x ≤ 1 := max_le zero_le_one (min_le_left _ _)
        exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (he x)
      constructor
      · intro hh
        have eq : w x • (g x - f x) = -f x := eq_neg_of_add_eq_zero_left
          ((add_comm _ _).trans hh)
        rw [eq,norm_neg] at small
        exact (hx.not_ge small).elim
      · intro hh
        have hge := he x
        rw [hh,zero_sub,norm_neg] at hge
        exact (hx.not_ge hge).elim
    · intro x hx
      have he0 : (c - ‖f x‖)/(c-b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hcb.le
      have we : w x = 0 := max_eq_left ((min_le_right _ _).trans he0)
      simp [h,we]
  · rintro ⟨c,hc,hcr,h,hh,hz,ho⟩
    let s := (r-c)/2
    have hs : 0 < s := by unfold s; linarith
    let w := fun x => s / (s + ‖h x - f x‖)
    have den (x : X) : 0 < s + ‖h x - f x‖ := by positivity
    have hw : Continuous w := continuous_const.div
      (continuous_const.add (hh.sub hf).norm) (fun x => (den x).ne')
    refine ⟨fun x => w x • h x, hw.smul hh, ?_, s+c, by positivity, by unfold s; linarith, ?_⟩
    · intro x
      have hw0 : 0 < w x := div_pos hs (den x)
      simp [hw0.ne',hz]
    intro x
    by_cases hxc : c ≤ ‖f x‖
    · simp [w,ho x hxc,hs.ne',show 0 ≤ s+c by positivity]
    have hw0 : 0 < w x := div_pos hs (den x)
    have hw1 : w x ≤ 1 := (div_le_one (den x)).mpr (le_add_of_nonneg_right (norm_nonneg _))
    have he : w x * ‖h x - f x‖ ≤ s := by
      unfold w
      rw [div_mul_eq_mul_div, div_le_iff₀ (den x)]
      nlinarith [sq_nonneg s]
    rw [show w x • h x - f x = w x • (h x - f x) - (1 - w x) • f x by
      rw [smul_sub,sub_smul,one_smul]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hw0,
      abs_of_nonneg (sub_nonneg.mpr hw1)]
    exact add_le_add he ((mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-w x ≤ 1)).trans
      (le_of_not_ge hxc))
