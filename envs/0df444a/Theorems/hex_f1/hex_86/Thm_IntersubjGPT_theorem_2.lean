-- Prove2me | Theorems.hex_f1.hex_86.Thm_IntersubjGPT_theorem_2
-- name    : IntersubjGPT.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:02.640076+00:00
-- url     : https://prove2.me/theorems/f186d453-37c7-5c3a-a456-f2c41004b969
-- title:
--   Theorem 2 — a POVM is intersubjective iff supp(a_x) ∩ supp(a_x') = {0} for x ≠ x'
-- statement:
--   Let $H$ be a finite-dimensional complex Hilbert space and $A=(a_x)_{x\in X}$ a POVM. Then $A$ is intersubjective if and only if
--   $$\mathrm{supp}(a_x)\cap\mathrm{supp}(a_{x'})=\{0\}\qquad\text{for all }x\ne x'\in X,$$
--   where $\mathrm{supp}(a)=\mathrm{ran}(a)$.
--
--   This answers which POVMs are intersubjective; it shows that intersubjective POVMs need not be PVMs.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source:
--   - reading: the Hilbert space of Theorem 2 (dimension not fixed in the main text) → a finite-dimensional complex Hilbert space, supp(a) = range of a; reason: the parenthesis after Theorem 2 and the title of Theorem S.1 ('Infinite-dimensional version of Theorem 2') identify Theorem 2 as the finite-dimensional statement; the general case is the separate item theorem_S_1
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Theorem 2, p. 3

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- Theorem 2 (p. 3). On a finite-dimensional complex Hilbert space, a POVM `A = (a_x)` is
intersubjective if and only if `supp(a_x) ∩ supp(a_{x'}) = {0}` for all `x ≠ x'` (in finite
dimension `supp(a)` is the range of `a`). -/
theorem theorem_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) (hA : IsPOVM A) :
    IsIntersubjective (qEffects H) 1 A ↔
      ∀ x x', x ≠ x' →
        LinearMap.range (A x : H →ₗ[ℂ] H) ⊓ LinearMap.range (A x' : H →ₗ[ℂ] H) = ⊥ := by sorry

end IntersubjGPT
