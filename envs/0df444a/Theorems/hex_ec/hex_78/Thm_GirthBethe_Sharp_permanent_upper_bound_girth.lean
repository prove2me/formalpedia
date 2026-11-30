-- Prove2me | Theorems.hex_ec.hex_78.Thm_GirthBethe_Sharp_permanent_upper_bound_girth
-- name    : GirthBethe.Sharp.permanent_upper_bound_girth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:45.089456+00:00
-- url     : https://prove2.me/theorems/ec789ef7-866f-52be-9525-a25c72a9a53c
-- title:
--   Upper bound of Theorem 1.3: $\mathrm{per}(A)\le 2^{2n/g}\,\mathrm{Bethe}(A)$
-- statement:
--   Let $n\ge 1$, let $g\ge 4$ be an even integer, and let $A\in\mathbb R_{\ge 0}^{n\times n}$ be a nonnegative matrix whose bipartite support graph $G_A$ has girth at least $g$ (forests have girth $+\infty$). Then
--
--   $$\mathrm{per}(A)\le 2^{2n/g}\,\mathrm{Bethe}(A).$$
--
--   This is the upper half of Theorem 1.3. It follows from the entropy inequality of Theorem 3.1 applied to the Gibbs law $\mu_A(M)\propto\prod_{e\in M}A_e$, the variational formula for $\log\mathrm{Bethe}(A)$ (Proposition 2.4), and the Anari–Rezaei bound $F\le(\log 2)/2$ (Proposition 2.10) at the $2n$ vertices.
--
--   **Formalization Note** The exponent $2n/g$ is a real number (`Real.rpow`), and $\mathrm{Bethe}(A)$ is the platform definition `bethe` (zero when the fractional perfect matching polytope is empty).
-- source:
--   Dong–Jain, Optimal girth-dependent bounds for the Bethe approximation of the permanent, STOC 2027 submission #705, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/705.pdf, p. 9, proof of the upper bound in Theorem 1.3 (assuming Theorem 3.1)

import Mathlib
import Definitions.hex_1e.hex_39.Def_GirthBethe_Sharp_BethePermanent

open Finset
namespace GirthBethe.Sharp

/-- Upper bound of Theorem 1.3 (proof on p. 9): for even `g ≥ 4` and nonnegative `A` whose support graph has girth at least `g`, `per(A) ≤ 2^{2n/g} Bethe(A)`. -/
theorem permanent_upper_bound_girth (n : ℕ) (hn : 0 < n) (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hgirth : (g : ℕ∞) ≤ (supportGraph A).egirth) :
    A.permanent ≤ (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A := by sorry

end GirthBethe.Sharp
