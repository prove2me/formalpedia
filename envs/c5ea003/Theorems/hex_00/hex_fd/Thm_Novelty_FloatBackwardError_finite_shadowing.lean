-- Prove2me | Theorems.hex_00.hex_fd.Thm_Novelty_FloatBackwardError_finite_shadowing
-- name    : Novelty.FloatBackwardError.finite_shadowing
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T16:13:54.197201+00:00
-- url     : https://prove2.me/theorems/00fd498f-dbfd-4133-a6e5-55c2a7f75f6e
-- title:
--   Finite-time shadowing.
-- statement:
--   **Finite-time shadowing.**  A `δ`-pseudo-orbit that remains in a region where
--   `f` is `L`-Lipschitz is tracked by the true orbit through the same initial point,
--   with error at most `δ · (1 + L + ⋯ + L^{n-1})`.
--
--   ```lean
--   theorem Novelty.FloatBackwardError.finite_shadowing{f : ℝ → ℝ} {L δ : ℝ} {S : Set ℝ} (hL : 0 ≤ L)
--       (hLip : ∀ a ∈ S, ∀ b ∈ S, |f a - f b| ≤ L * |a - b|)
--       {x : ℕ → ℝ} {N : ℕ}
--       (hx : ∀ n ≤ N, x n ∈ S)
--       (hy : ∀ n ≤ N, trueOrbit f (x 0) n ∈ S)
--       (hpo : IsPseudoOrbit f δ x N) :
--       ∀ n ≤ N, |x n - trueOrbit f (x 0) n| ≤ δ * ∑ k ∈ Finset.range n, L ^ k := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/FloatPseudoOrbitShadowing.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/FloatPseudoOrbitShadowing.lean#L117

-- Thm stub generated from Novelty/FloatPseudoOrbitShadowing.lean
import Mathlib
import Definitions.hex_ca.hex_b9.Def_Novelty_FloatBackwardErrorHorner
import Definitions.hex_de.hex_4c.Def_Novelty_FloatPseudoOrbitShadowing

/-!
# From floating-point executions to certified pseudo-orbits, and shadowing

This file completes the programme begun in `Novelty.FloatBackwardErrorHorner`:

1. **Semantics layer.**  A finite floating-point execution of a polynomial
   iteration (Horner evaluation at each step, in an execution free of overflow,
   underflow and exceptional values) *is* an exact real pseudo-orbit of the exact
   polynomial map, with a local defect bounded by
   `γ_{2n}(u) · Σ |aᵢ| Bⁱ`, a compositional expression in the unit roundoff `u`
   and the intermediate magnitude bound `B` (`flOrbit_isPseudoOrbit`).
   Moreover each step is *exactly* a step of a perturbed polynomial map whose
   coefficients are relatively within `γ_{2n}(u)` of the nominal ones
   (`flOrbit_nonautonomous_exact`): backward-error semantics.

2. **Dynamics layer.**  An abstract finite-time shadowing theorem
   (`finite_shadowing`) consumes exactly such a defect certificate and produces a
   true orbit tracking the execution; `contraction_shadowing` gives a
   time-uniform bound when the map is a contraction on the region visited.

3. **Instantiation.**  For the logistic map `f x = 4x(1-x)` implemented in IEEE
   binary64 (`u = 2⁻⁵³`) the two layers compose into a fully explicit
   a-posteriori error bound (`logistic_binary64_shadowing`): any execution
   observed to stay in `[0,1]` is shadowed, for `n ≤ N` steps, by the *exact*
   real logistic orbit started at the same point, to within `2⁻⁴⁷ (4ⁿ - 1)/3`.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): the "chaos destroys floating-point simulation"
folklore conflates two separable statements: a *semantic* one (each step is
exact for a nearby polynomial) and a *dynamical* one (nearby pseudo-orbits are
shadowed).  Only the second involves the Lyapunov exponent.
Experiment (Experimenter): formalizing the split.  The semantic layer is
unconditional (no hypothesis on the dynamics at all) once the execution is
observed to avoid overflow; the dynamical layer needs only a Lipschitz constant
on the visited region, which is an a-posteriori computable quantity.
Analysis (Analyst): the composed logistic bound `2⁻⁴⁷ (4ⁿ-1)/3` becomes vacuous
around n ≈ 23 steps, matching the standard heuristic "one decimal digit lost per
0.6 steps at λ = log 4"; the exponential factor comes *only* from the dynamics
layer, confirming the separation hypothesis.
Critique (Critic): the Lipschitz constant `4` used for the logistic map is the
global one on `[0,1]`; using the observed local constant `|4 - 8xₙ|` would give a
sharper (nonautonomous) product bound.  This is recorded as a future direction.
The hypothesis "the execution stays in [0,1]" is not vacuous: it is exactly the
runtime check that no overflow/exceptional value occurred, and it is satisfiable
(the exact orbit of any `x₀ ∈ [0,1]` stays in `[0,1]`, `logistic_maps_unitInterval`).
-- !-- End Lab Notes -- !--
-/

open Novelty.FloatBackwardError

open scoped BigOperators

/-! ### Pseudo-orbits -/




/-! ### The magnitude functional is monotone -/


/-! ### Semantics layer: a floating-point execution is a certified pseudo-orbit -/



/-! ### Dynamics layer: finite-time shadowing -/

theorem Novelty.FloatBackwardError.finite_shadowing{f : ℝ → ℝ} {L δ : ℝ} {S : Set ℝ} (hL : 0 ≤ L)
    (hLip : ∀ a ∈ S, ∀ b ∈ S, |f a - f b| ≤ L * |a - b|)
    {x : ℕ → ℝ} {N : ℕ}
    (hx : ∀ n ≤ N, x n ∈ S)
    (hy : ∀ n ≤ N, trueOrbit f (x 0) n ∈ S)
    (hpo : IsPseudoOrbit f δ x N) :
    ∀ n ≤ N, |x n - trueOrbit f (x 0) n| ≤ δ * ∑ k ∈ Finset.range n, L ^ k := by sorry
