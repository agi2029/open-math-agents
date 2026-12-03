import Mathlib

/-!
# Infinite W^{1,1}-covering number of the open W^{1,1}-ball on (0, 1)

Source: https://mathoverflow.net/questions/408780
Credit: @agi2029

Disproves the existence of any finite upper bound on the W^{1,1}-covering number
N_M = N(epsilon, {f in W^{1,1}(E) : ||f||_{W^{1,1}(E)} < M}, d_{W^{1,1}})
for every 0 < epsilon < M, even in dimension n = 1 on the unit interval E = (0, 1)
of diameter D(E) = 1. For any finite collection of K centers (h_j, h'_j) in
L^1(0, 1) x L^1(0, 1) (strictly containing W^{1,1}(0, 1)), there exists a classical
C^1(R) function g supported in (0, 1) with ||g||_{W^{1,1}(0, 1)} < M whose
W^{1,1}-distance to every center (h_j, h'_j) is at least epsilon.
-/

open MeasureTheory

namespace OMA.S_mo_408780

noncomputable def w11Norm (f f' : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, |f x|) + (∫ x in (0 : ℝ)..1, |f' x|)

noncomputable def w11Dist (f f' h h' : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, |f x - h x|) + (∫ x in (0 : ℝ)..1, |f' x - h' x|)

theorem main :
    ∀ M : ℝ, 0 < M →
    ∀ ε : ℝ, 0 < ε → ε < M →
    ∀ (K : ℕ) (h h' : Fin K → ℝ → ℝ),
      (∀ j : Fin K,
        IntervalIntegrable (h j) volume 0 1 ∧
        IntervalIntegrable (h' j) volume 0 1) →
      ∃ g g' : ℝ → ℝ,
        Continuous g' ∧
        (∀ x : ℝ, HasDerivAt g (g' x) x) ∧
        (∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → g x = 0) ∧
        w11Norm g g' < M ∧
        ∀ j : Fin K, ε < w11Dist g g' (h j) (h' j) := by
  sorry

end OMA.S_mo_408780
