import OMAStatements.S_mo_434190

/-!
# Proof for MathOverflow 434190

If `b` is a nonzero graded-central element of degree `1` with `d b + b² = 0`, then `(id, b)` is an
endomorphism of `B` other than the identity. Composing the map from an initial object with it
would give a second map, so no initial object exists, and a model category needs one.
-/

namespace OMA.P_mo_434190

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra OMA.S_mo_434190

/-- The endomorphism `(id, b)`. -/
def shiftEnd {R : Type} [CommRing R] (B : CurvedDGA R) (b : B.A) (hb1 : b ∈ B.comp 1)
    (hc : ∀ a : B.A, b * a = B.parity a * b) (hmc : B.d b + b * b = 0) : B.Hom B where
  f := AlgHom.id R B.A
  map_mem ha := ha
  map_parity _ := rfl
  α := b
  α_mem := hb1
  map_d a := by
    change B.d a = B.d a + b * a - B.parity a * b
    rw [hc a, add_sub_cancel_right]
  map_h := by
    change B.h = B.h + B.d b + b * b
    rw [add_assoc, hmc, add_zero]

/-- Any `u : I → B` differs from `(id, b) ∘ u`. -/
private lemma comp_shift_ne {R : Type} [CommRing R] {I B : CurvedDGA R} (u : I.Hom B) (b : B.A)
    (hb1 : b ∈ B.comp 1) (hb0 : b ≠ 0)
    (hc : ∀ a : B.A, b * a = B.parity a * b) (hmc : B.d b + b * b = 0) :
    (shiftEnd B b hb1 hc hmc).comp u ≠ u := by
  intro h
  have hα := congrArg CurvedDGA.Hom.α h
  change b + u.α = u.α at hα
  exact hb0 (by simpa using hα)

private lemma no_initial_sub {R : Type} [CommRing R] (P : ObjectProperty (CurvedDGA R))
    (B : CurvedDGA R) (hB : P B) (hflat : HasCentralFlatElement B) :
    ¬ HasInitial P.FullSubcategory := by
  intro hI
  obtain ⟨b, hb1, hb0, hc, hmc⟩ := hflat
  let X : P.FullSubcategory := ⟨B, hB⟩
  let e : X ⟶ X := InducedCategory.homMk (shiftEnd B b hb1 hc hmc)
  have h := initial.hom_ext (initial.to X ≫ e) (initial.to X)
  have h' := congrArg InducedCategory.Hom.hom h
  exact comp_shift_ne (initial.to X).hom b hb1 hb0 hc hmc h'

private lemma no_initial_full {R : Type} [CommRing R] (B : CurvedDGA R)
    (hflat : HasCentralFlatElement B) : ¬ HasInitial (CurvedDGA R) := by
  intro hI
  obtain ⟨b, hb1, hb0, hc, hmc⟩ := hflat
  let e : B ⟶ B := shiftEnd B b hb1 hc hmc
  have h := initial.hom_ext (initial.to B ≫ e) (initial.to B)
  exact comp_shift_ne (initial.to B) b hb1 hb0 hc hmc h

private lemma no_model {C : Type*} [Category C] (h : ¬ HasInitial C) : IsEmpty (ModelCategory C) :=
  ⟨fun M => h (by have := M.cm1b; infer_instance)⟩

private lemma pf_b_mem (R : Type) [CommRing R] : (TrivSqZeroExt.inr 1 : PF R) ∈ pfComp R 1 := by
  simp only [pfComp, one_ne_zero, if_true, if_false]
  change (TrivSqZeroExt.inr 1 : PF R).fst = 0
  simp

private lemma pf_b_ne (R : Type) [CommRing R] [Nontrivial R] : (TrivSqZeroExt.inr 1 : PF R) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at this
  exact one_ne_zero this

private lemma pf_b_central (R : Type) [CommRing R] (a : PF R) :
    (TrivSqZeroExt.inr 1 : PF R) * a = pfParity R a * TrivSqZeroExt.inr 1 := by
  ext
  · simp
  · simp [pfParity, TrivSqZeroExt.snd_mul]

private lemma pf_b_mc (R : Type) [CommRing R] :
    pfD R (TrivSqZeroExt.inr 1 : PF R) + TrivSqZeroExt.inr 1 * TrivSqZeroExt.inr 1 = 0 := by
  change (TrivSqZeroExt.inr (Polynomial.derivative (TrivSqZeroExt.inr 1 : PF R).fst) : PF R) +
      TrivSqZeroExt.inr 1 * TrivSqZeroExt.inr 1 = 0
  rw [TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.fst_inr, Polynomial.derivative_zero,
    TrivSqZeroExt.inr_zero, add_zero]

private lemma polyForms_flat (R : Type) [CommRing R] [Nontrivial R] :
    HasCentralFlatElement (polyForms R) :=
  ⟨(TrivSqZeroExt.inr 1 : PF R), pf_b_mem R, pf_b_ne R, pf_b_central R, pf_b_mc R⟩

end OMA.P_mo_434190

open OMA.S_mo_434190 in
theorem OMA.solution : type_of% @OMA.S_mo_434190.main := by
  refine ⟨fun R _ P B hB hflat => ?_, fun R _ _ => ?_, fun R _ _ => ?_⟩
  · have h := OMA.P_mo_434190.no_initial_sub P B hB hflat
    exact ⟨h, OMA.P_mo_434190.no_model h⟩
  · have h := OMA.P_mo_434190.no_initial_full (polyForms R) (OMA.P_mo_434190.polyForms_flat R)
    exact ⟨h, OMA.P_mo_434190.no_model h⟩
  · refine ⟨rfl, OMA.P_mo_434190.polyForms_flat R, fun P hP => ?_⟩
    have h := OMA.P_mo_434190.no_initial_sub P (polyForms R) hP (OMA.P_mo_434190.polyForms_flat R)
    exact ⟨h, OMA.P_mo_434190.no_model h⟩
