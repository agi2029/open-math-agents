import OMAStatements.S_mo_480266

/-!
# Proof for MathOverflow 480266

Proof of `OMA.S_mo_480266.main`. The key step (clause 3) applies the connectedness of the
non-klt locus over the point `x` to its two closed pieces: the strict transform `S̃` and the union
`Z` of the other non-klt centres. Both pieces meet the fibre over `x` (because `π` maps `S̃` onto
`S'` and the centre of `v` on `Y` onto its centre on `X`), so they meet each other in that fibre.
-/

namespace OMA.P_mo_480266

open OMA.S_mo_480266

private lemma nklt_image_eq (X Y : LogModel) (m : CrepantBirMorphism X Y) :
    m.π '' nkltLocus Y = nkltLocus X := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [nkltLocus, Set.mem_iUnion] at hy ⊢
    rcases hy with ⟨v, hv, hmem⟩
    refine ⟨m.valEquiv v, ?_, ?_⟩
    · rw [← m.crepant v]; exact hv
    · rw [← m.center_image v]; exact ⟨y, hmem, rfl⟩
  · intro hx
    simp only [nkltLocus, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨v, hv, hmem⟩
    let w := m.valEquiv.symm v
    have hw_eq : m.valEquiv w = v := m.valEquiv.apply_symm_apply v
    have hmem' : x ∈ m.π '' Y.center w := by
      rw [m.center_image w, hw_eq]
      exact hmem
    rcases hmem' with ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    simp only [Set.mem_iUnion]
    exact ⟨w, by rw [m.crepant w, hw_eq]; exact hv, hy⟩

private lemma image_center_S (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals) :
    m.π '' Y.center (m.valEquiv.symm vS) = X.center vS := by
  rw [m.center_image, m.valEquiv.apply_symm_apply]

private lemma forward_plt (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hX : IsPLTAlong X vS) : IsPLTAlong Y (m.valEquiv.symm vS) := by
  intro w hw hne
  rcases hne with ⟨y, hyw, hyS⟩
  have hneX : (X.center (m.valEquiv w) ∩ X.center vS).Nonempty := by
    refine ⟨m.π y, ?_, ?_⟩
    · rw [← m.center_image w]; exact ⟨y, hyw, rfl⟩
    · rw [← image_center_S X Y m vS]; exact ⟨y, hyS, rfl⟩
  have hwX : m.valEquiv w ≠ vS := by
    intro heq
    exact hw (m.valEquiv.symm_apply_eq.mpr heq.symm).symm
  rw [m.crepant w]
  exact hX (m.valEquiv w) hwX hneX

private lemma nklt_union_eq (Y : LogModel) (vSt : Y.vals) (hdis : Y.ld vSt = 0) :
    nkltLocus Y = Y.center vSt ∪ otherNkltLocus Y vSt := by
  ext y
  constructor
  · intro hy
    simp only [nkltLocus, Set.mem_iUnion] at hy
    rcases hy with ⟨w, hw, hym⟩
    by_cases h : w = vSt
    · left; subst h; exact hym
    · right
      simp only [otherNkltLocus, Set.mem_iUnion]
      exact ⟨w, h, hw, hym⟩
  · intro hy
    simp only [nkltLocus, Set.mem_iUnion]
    rcases hy with hyS | hyZ
    · exact ⟨vSt, by linarith, hyS⟩
    · simp only [otherNkltLocus, Set.mem_iUnion] at hyZ
      rcases hyZ with ⟨w, _, hw, hym⟩
      exact ⟨w, hw, hym⟩

/-- Clause 3: Chen Jiang's claim, over the given point `x`. -/
private lemma meet_over_point (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hconn : NkltFiberConnected m) (hdisS : X.ld vS = 0)
    (hZclosed : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)))
    (v : X.vals) (x : X.pts) (hv_ne : v ≠ vS) (hv_le : X.ld v ≤ 0)
    (hxv : x ∈ X.center v) (hxS : x ∈ X.center vS) :
    ∃ w : Y.vals, w ≠ m.valEquiv.symm vS ∧ Y.ld w ≤ 0 ∧
      ∃ y : Y.pts, y ∈ Y.center w ∧ y ∈ Y.center (m.valEquiv.symm vS) ∧ m.π y = x := by
  let : TopologicalSpace Y.pts := Y.instTop
  set vSt := m.valEquiv.symm vS with hvSt
  have hdisSt : Y.ld vSt = 0 := by
    rw [m.crepant vSt, hvSt, m.valEquiv.apply_symm_apply, hdisS]
  have hunion : nkltLocus Y = Y.center vSt ∪ otherNkltLocus Y vSt :=
    nklt_union_eq Y vSt hdisSt
  -- the centre of `v` on `Y` meets the fibre over `x`
  set w0 := m.valEquiv.symm v with hw0
  have hw0_ne : w0 ≠ vSt := by
    intro h
    apply hv_ne
    have := congrArg m.valEquiv h
    simpa [hw0, hvSt] using this
  have hw0_le : Y.ld w0 ≤ 0 := by
    rw [m.crepant w0, hw0, m.valEquiv.apply_symm_apply]; exact hv_le
  have hx0 : x ∈ m.π '' Y.center w0 := by
    rw [m.center_image w0, hw0, m.valEquiv.apply_symm_apply]; exact hxv
  rcases hx0 with ⟨y0, hy0, hy0x⟩
  -- `S̃` meets the fibre over `x`
  have hx1 : x ∈ m.π '' Y.center vSt := by
    rw [hvSt, image_center_S X Y m vS]; exact hxS
  rcases hx1 with ⟨y1, hy1, hy1x⟩
  have hy0Z : y0 ∈ otherNkltLocus Y vSt := by
    simp only [otherNkltLocus, Set.mem_iUnion]
    exact ⟨w0, hw0_ne, hw0_le, hy0⟩
  have hsub : nkltLocus Y ∩ m.π ⁻¹' {x} ⊆ Y.center vSt ∪ otherNkltLocus Y vSt := by
    intro y hy; rw [← hunion]; exact hy.1
  have h1 : (nkltLocus Y ∩ m.π ⁻¹' {x} ∩ Y.center vSt).Nonempty :=
    ⟨y1, ⟨by rw [hunion]; exact Or.inl hy1, hy1x⟩, hy1⟩
  have h2 : (nkltLocus Y ∩ m.π ⁻¹' {x} ∩ otherNkltLocus Y vSt).Nonempty :=
    ⟨y0, ⟨by rw [hunion]; exact Or.inr hy0Z, hy0x⟩, hy0Z⟩
  obtain ⟨y, ⟨_, hyx⟩, hyS, hyZ⟩ :=
    isPreconnected_closed_iff.mp (hconn x) (Y.center vSt) (otherNkltLocus Y vSt)
      (Y.center_closed vSt) hZclosed hsub h1 h2
  simp only [otherNkltLocus, Set.mem_iUnion] at hyZ
  rcases hyZ with ⟨w, hw_ne, hw_le, hyw⟩
  exact ⟨w, hw_ne, hw_le, y, hyw, hyS, hyx⟩

private lemma backward_meet (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hY : HasNkltMeeting Y (m.valEquiv.symm vS)) : HasNkltMeeting X vS := by
  rcases hY with ⟨w, hw_ne, hw_le, ⟨y, hyw, hyS⟩⟩
  refine ⟨m.valEquiv w, ?_, ?_, ?_⟩
  · intro heq; exact hw_ne (m.valEquiv.symm_apply_eq.mpr heq.symm).symm
  · rw [← m.crepant w]; exact hw_le
  · refine ⟨m.π y, ?_, ?_⟩
    · rw [← m.center_image w]; exact ⟨y, hyw, rfl⟩
    · rw [← image_center_S X Y m vS]; exact ⟨y, hyS, rfl⟩

private lemma plt_iff_not_meet (X : LogModel) (vS : X.vals) :
    IsPLTAlong X vS ↔ ¬ HasNkltMeeting X vS := by
  constructor
  · intro h ⟨v, hv_ne, hv_le, hne⟩
    have := h v hv_ne hne
    linarith
  · intro h v hv_ne hne
    by_contra hnot
    push Not at hnot
    exact h ⟨v, hv_ne, hnot, hne⟩

private lemma meet_transfer (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hconn : NkltFiberConnected m) (hdisS : X.ld vS = 0)
    (hZclosed : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS))) :
    HasNkltMeeting X vS ↔ HasNkltMeeting Y (m.valEquiv.symm vS) := by
  refine ⟨fun h => ?_, backward_meet X Y m vS⟩
  rcases h with ⟨v, hv_ne, hv_le, x, hxv, hxS⟩
  obtain ⟨w, hw_ne, hw_le, y, hyw, hyS, _⟩ :=
    meet_over_point X Y m vS hconn hdisS hZclosed v x hv_ne hv_le hxv hxS
  exact ⟨w, hw_ne, hw_le, y, hyw, hyS⟩

/-- In the lc case, `0` is the least element of `ldMeeting` iff a non-klt centre meets. -/
private lemma isLeast_zero_iff (X : LogModel) (vS : X.vals) (hlc : ∀ v : X.vals, 0 ≤ X.ld v) :
    IsLeast (ldMeeting X vS) 0 ↔ HasNkltMeeting X vS := by
  constructor
  · rintro ⟨⟨v, hv_ne, hne, hv0⟩, _⟩
    exact ⟨v, hv_ne, le_of_eq hv0, hne⟩
  · rintro ⟨v, hv_ne, hv_le, hne⟩
    refine ⟨⟨v, hv_ne, hne, le_antisymm hv_le (hlc v)⟩, ?_⟩
    intro q hq
    obtain ⟨w, _, _, rfl⟩ := hq
    exact hlc w

private lemma disc_counterexample :
    discX.ld false = 0 ∧
      @IsClosed discY.pts discY.instTop (otherNkltLocus discY (discMor.valEquiv.symm false)) ∧
      ¬ NkltFiberConnected discMor ∧
      HasNkltMeeting discX false ∧
      ¬ IsPLTAlong discX false ∧
      ¬ HasNkltMeeting discY (discMor.valEquiv.symm false) ∧
      IsPLTAlong discY (discMor.valEquiv.symm false) := by
  have hsymm : discMor.valEquiv.symm false = false := rfl
  rw [hsymm]
  have hXmeet : HasNkltMeeting discX false :=
    ⟨true, Bool.noConfusion, le_rfl, ⟨(), Set.mem_univ (), Set.mem_univ ()⟩⟩
  have hXnotPLT : ¬ IsPLTAlong discX false :=
    (plt_iff_not_meet discX false).not.mpr (not_not.mpr hXmeet)
  have hclosed : @IsClosed discY.pts discY.instTop (otherNkltLocus discY false) :=
    isClosed_discrete (α := Bool) _
  have hYnotConn : ¬ NkltFiberConnected discMor := by
    intro hc
    let : TopologicalSpace discY.pts := discY.instTop
    have hpc : IsPreconnected (nkltLocus discY ∩ discMor.π ⁻¹' {()}) := hc ()
    have hUopen : IsOpen ({false} : Set Bool) := isOpen_discrete _
    have hVopen : IsOpen ({true} : Set Bool) := isOpen_discrete _
    have hcov : nkltLocus discY ∩ discMor.π ⁻¹' {()} ⊆ ({false} : Set Bool) ∪ ({true} : Set Bool) := by
      intro b _
      cases b
      · left; rfl
      · right; rfl
    have hmemN : ∀ b : Bool, b ∈ nkltLocus discY ∩ discMor.π ⁻¹' {()} := by
      intro b
      refine ⟨Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨by simp [discY], rfl⟩⟩, rfl⟩
    have hm1 : (nkltLocus discY ∩ discMor.π ⁻¹' {()} ∩ {false}).Nonempty :=
      ⟨false, hmemN false, rfl⟩
    have hm2 : (nkltLocus discY ∩ discMor.π ⁻¹' {()} ∩ {true}).Nonempty :=
      ⟨true, hmemN true, rfl⟩
    rcases hpc {false} {true} hUopen hVopen hcov hm1 hm2 with ⟨b, _, hf, ht⟩
    cases b
    · cases ht
    · cases hf
  have hYnotMeet : ¬ HasNkltMeeting discY false := by
    rintro ⟨w, hw_ne, _, ⟨b, hbw, hbf⟩⟩
    cases w
    · exact hw_ne rfl
    · have hb1 : b = true := hbw
      have hb0 : b = false := hbf
      rw [hb1] at hb0
      cases hb0
  have hYPLT : IsPLTAlong discY false :=
    (plt_iff_not_meet discY false).mpr hYnotMeet
  exact ⟨rfl, hclosed, hYnotConn, hXmeet, hXnotPLT, hYnotMeet, hYPLT⟩

end OMA.P_mo_480266

open OMA.S_mo_480266 in
theorem OMA.solution : type_of% @OMA.S_mo_480266.main := by
  refine ⟨OMA.P_mo_480266.nklt_image_eq,
    OMA.P_mo_480266.forward_plt,
    OMA.P_mo_480266.meet_over_point,
    fun X Y m vS hconn hdisS hZclosed => ?_,
    fun X Y m vS hconn hdisS hZclosed hlc => ?_,
    OMA.P_mo_480266.disc_counterexample⟩
  · have hmeet := OMA.P_mo_480266.meet_transfer X Y m vS hconn hdisS hZclosed
    refine ⟨hmeet, ?_⟩
    rw [OMA.P_mo_480266.plt_iff_not_meet, OMA.P_mo_480266.plt_iff_not_meet, hmeet]
  · have hlcY : ∀ w : Y.vals, 0 ≤ Y.ld w := fun w => by rw [m.crepant w]; exact hlc _
    rw [OMA.P_mo_480266.isLeast_zero_iff X vS hlc,
      OMA.P_mo_480266.isLeast_zero_iff Y _ hlcY]
    exact OMA.P_mo_480266.meet_transfer X Y m vS hconn hdisS hZclosed
