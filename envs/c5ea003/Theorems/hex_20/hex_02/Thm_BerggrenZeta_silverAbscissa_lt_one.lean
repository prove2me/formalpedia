-- Prove2me | Theorems.hex_20.hex_02.Thm_BerggrenZeta_silverAbscissa_lt_one
-- name    : BerggrenZeta.silverAbscissa_lt_one
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-14T01:24:11.563682+00:00
-- url     : https://prove2.me/theorems/20025c5d-cc27-4c18-87c4-1bc7e6696e0e
-- title:
--   `σ₀ = log 3 / (2 log(1+√2)) < 1`: the silver model of the tree predicts an abscissa of
-- statement:
--   `σ₀ = log 3 / (2 log(1+√2)) < 1`: the silver model of the tree predicts an abscissa of
--   convergence strictly smaller than the true one (`= 1`).  Equivalently `3 < ε² = 3 + 2√2`:
--   the branching number of the tree is smaller than its silver growth rate, so a purely
--   exponential model of the tree's hypotenuses misses the polynomial branches which actually
--   dominate the counting function.
--
--   ```lean
--   theorem BerggrenZeta.silverAbscissa_lt_one: silverAbscissa < 1 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/BerggrenTreeCriticalLine.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/BerggrenTreeCriticalLine.lean#L213

-- Thm stub generated from Novelty/BerggrenTreeCriticalLine.lean
import Mathlib
import Definitions.hex_f0.hex_24.Def_Novelty_BerggrenTreeCriticalLine
import Definitions.hex_86.hex_08.Def_Novelty_BerggrenTreeSilverGrowth

/-!
# A provable critical line: the silver Ihara zeta of the Berggren tree

The Berggren tree is a regular ternary tree whose extremal (Pell) branch grows at the rate
`ε² = 3 + 2√2`, where `ε = 1 + √2` is the fundamental unit of `ℤ[√2]` and the eigenvalue of
the hyperbolic Berggren generator (`Novelty.BerggrenTreeSilverGrowth`).  Weighting each of
the `3^k` nodes at depth `k` by the *silver length* `ε^{2k}` instead of by its actual
hypotenuse gives the **silver Ihara-type zeta function** of the tree,

`Z_ε(s) = ∑_{k ≥ 0} 3^k ε^{-2ks} = (1 - 3 ε^{-2s})⁻¹`.

Unlike the true tree zeta (whose abscissa is `1`, see `Novelty.BerggrenTreeZetaAbscissa`),
this object is *exactly solvable*: it is a rational function of `ε^{-2s}`, hence
meromorphic on all of `ℂ`, and its poles can be computed in closed form.  The result is a
rigorous analogue of the Riemann Hypothesis for the Berggren tree:

> **All poles of `Z_ε` lie on the single vertical line `Re s = σ₀`, where
> `σ₀ = log 3 / (2 log(1+√2))`, and on that line they form the arithmetic progression
> `s = σ₀ + i k π / log(1+√2)`, `k ∈ ℤ`.**

The "critical line" is therefore determined by exactly two pieces of tree geometry: the
branching number `3` and the silver growth exponent `2 log ε`; the spacing of the poles is
the reciprocal silver length `π / log ε`, the analogue of the Ihara/Selberg spectral gap.

## Main results

* `silverZeta_eq_tsum` — the Dirichlet series `∑ 3^k ε^{-2ks}` converges exactly on the
  half-plane `Re s > σ₀` and sums to `Z_ε`;
* `silver_denom_eq_zero_iff` — **the critical line theorem**: the pole set of `Z_ε` is
  `{s : Re s = σ₀, Im s ∈ (π / log ε) ℤ}`;
* `silverZeta_analyticAt` and `silverZeta_meromorphicOn` — meromorphic continuation to `ℂ`;
* `silverAbscissa_lt_one` — the silver critical abscissa is strictly smaller than the true
  abscissa `1` of the tree zeta function: the silver model *underestimates* the density of
  small hypotenuses, which is the precise reason the moonshot conjecture fails.
-/

open BerggrenZeta

open Real Complex








/-! ## Part A. The half-plane of convergence -/




/-! ## Part B. The critical line -/





/-! ## Part C. Meromorphic continuation -/




/-! ## Part D. The silver abscissa is strictly below the true abscissa -/

theorem BerggrenZeta.silverAbscissa_lt_one: silverAbscissa < 1 := by sorry
