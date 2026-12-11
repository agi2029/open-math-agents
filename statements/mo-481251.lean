import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.S_mo_481251

noncomputable section

abbrev Point := ℂ × ℂ × ℂ

def equation (p : Point) : Prop :=
  p.1 * p.2.1 = p.2.2 ^ 2 * (p.2.2 - 1)

abbrev Surface := {p : Point // equation p}

def jacobianVanishes (p : Point) : Prop :=
  p.2.1 = 0 ∧ p.1 = 0 ∧ 3 * p.2.2 ^ 2 - 2 * p.2.2 = 0

abbrev SmoothPart := {p : Surface // p.1 ≠ (0, 0, 0)}

abbrev EtalePullback :=
  {p : Surface × ℂ // p.2 ≠ 0 ∧ p.2 ^ 2 = p.1.1.2.2 - 1}

abbrev NodePullback :=
  {p : ℂ × ℂ × ℂ × ℂ //
    p.1 * p.2.1 = p.2.2.1 ^ 2 ∧ p.2.2.2 ≠ 0 ∧ p.2.2.2 ^ 2 = p.2.2.1 - 1}

abbrev SmoothCover := {p : Point // p.2.2 ≠ 0 ∧ p.2.2 ^ 2 = p.1 * p.2.1 - 1}

def negatePair (p : SmoothCover) : SmoothCover :=
  ⟨(-p.1.1, -p.1.2.1, p.1.2.2), p.2.1, by simpa using p.2.2⟩

def quotientOnPoints (p : SmoothCover) : NodePullback :=
  ⟨(p.1.1 ^ 2, p.1.2.1 ^ 2, p.1.1 * p.1.2.1, p.1.2.2),
    by ring, p.2.1, p.2.2⟩

section

open Polynomial

abbrev ZPoly := Polynomial ℂ

abbrev XZPoly := Polynomial ZPoly

def zPolynomial : ZPoly := X ^ 2 * (X - 1)

def hypersurfaceRel (p : ZPoly) : Polynomial XZPoly :=
  C X * X - C (C p)

abbrev SurfaceRing (p : ZPoly) := AdjoinRoot (hypersurfaceRel p)

abbrev AffineRing := SurfaceRing zPolynomial

def xCoord (p : ZPoly) : SurfaceRing p := AdjoinRoot.of (hypersurfaceRel p) X

def yCoord (p : ZPoly) : SurfaceRing p := AdjoinRoot.root (hypersurfaceRel p)

def zCoord (p : ZPoly) : SurfaceRing p := AdjoinRoot.of (hypersurfaceRel p) (C X)

def zEval (z : ℂ) : ZPoly →+* ℂ := evalRingHom z

def xzEval (x z : ℂ) : XZPoly →+* ℂ := eval₂RingHom (zEval z) x

def affineEval (p : Surface) : AffineRing →+* ℂ :=
  AdjoinRoot.lift (xzEval p.1.1 p.1.2.2) p.1.2.1 (by
    have hz : zEval p.1.2.2 zPolynomial = p.1.2.2 ^ 2 * (p.1.2.2 - 1) := by
      simp [zEval, zPolynomial]
    simpa [hypersurfaceRel, xzEval, hz, sub_eq_zero] using
      (show p.1.1 * p.1.2.1 = p.1.2.2 ^ 2 * (p.1.2.2 - 1) from p.2))

noncomputable def standardEtalePatch : StandardEtalePair AffineRing where
  f := X ^ 2 - C (zCoord zPolynomial - 1)
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := derivative (X ^ 2 - C (zCoord zPolynomial - 1))
  cond := ⟨1, 0, 1, by simp⟩

end

section

open MvPolynomial

def coverCoordinates (p : SmoothCover) : Fin 4 → ℂ :=
  ![p.1.1, p.1.2.1, p.1.2.2, p.1.2.2⁻¹]

def nodeCoordinates (p : NodePullback) : Fin 5 → ℂ :=
  ![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.1.2.2.2⁻¹]

def coverRegular (f : SmoothCover → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 4) ℂ, ∀ p, f p = eval (coverCoordinates p) P

def nodeRegular (f : NodePullback → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 5) ℂ, ∀ p, f p = eval (nodeCoordinates p) P

def etaleCoordinates (p : EtalePullback) : Fin 5 → ℂ :=
  ![p.1.1.1.1, p.1.1.1.2.1, p.1.1.1.2.2, p.1.2, p.1.2⁻¹]

def IsRegularEtaleEquiv (e : EtalePullback ≃ NodePullback) : Prop :=
  ∃ (F G : Fin 5 → MvPolynomial (Fin 5) ℂ),
    (∀ p k, nodeCoordinates (e p) k = eval (etaleCoordinates p) (F k)) ∧
    (∀ p k, etaleCoordinates (e.symm p) k = eval (nodeCoordinates p) (G k))

def WEquation : MvPolynomial (Fin 4) ℂ := X 2 ^ 2 - X 0 * X 1 + 1

def XEquation : MvPolynomial (Fin 3) ℂ := X 0 * X 1 - X 2 ^ 2 * (X 2 - 1)

def ambientCoordinates (p : Point) : Fin 3 → ℂ := ![p.1, p.2.1, p.2.2]

end

/-- An affine complex counterexample, expressed using the complex topology on its
smooth locus and the algebraic data of its isolated quotient singularity. -/
theorem main :
    (∀ p : Point, equation p ↔ MvPolynomial.eval (ambientCoordinates p) XEquation = 0) ∧
    IsDomain AffineRing ∧ IsIntegrallyClosed AffineRing ∧
    (∀ p : Point,
      equation p ∧ (∀ i : Fin 3,
        MvPolynomial.eval (ambientCoordinates p) (MvPolynomial.pderiv i XEquation) = 0) ↔
      p = (0, 0, 0)) ∧
    Algebra.Etale AffineRing standardEtalePatch.Ring ∧
    (∀ (p : Surface) (t : ℂ),
      letI : Algebra AffineRing ℂ := (affineEval p).toAlgebra
      standardEtalePatch.HasMap t ↔ t ^ 2 = p.1.2.2 - 1 ∧ t ≠ 0) ∧
    (∃ (s : standardEtalePatch.Ring →+* ℂ),
      s.comp (algebraMap AffineRing standardEtalePatch.Ring) =
        affineEval ⟨(0, 0, 0), by simp [equation]⟩) ∧
    (∃ e : EtalePullback ≃ NodePullback, IsRegularEtaleEquiv e) ∧
    (∀ p : SmoothCover,
      MvPolynomial.eval (coverCoordinates p) (MvPolynomial.pderiv 2 WEquation) ≠ 0) ∧
    Function.Surjective quotientOnPoints ∧
    (∀ p q : SmoothCover,
      quotientOnPoints p = quotientOnPoints q ↔ p = q ∨ negatePair p = q) ∧
    (∀ f : SmoothCover → ℂ,
      (coverRegular f ∧ ∀ p, f (negatePair p) = f p) ↔
        ∃ g : NodePullback → ℂ, nodeRegular g ∧ f = g ∘ quotientOnPoints) ∧
    SimplyConnectedSpace SmoothPart := by sorry

end

end OMA.S_mo_481251
