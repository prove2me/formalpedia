-- Prove2me | Theorems.hex_fe.hex_20.Thm_WaterFillingMinimax_observation_1
-- name    : WaterFillingMinimax.observation_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:26.490687+00:00
-- url     : https://prove2.me/theorems/fe20ba00-980f-5283-8e14-0caf68c3cb23
-- title:
--   Observation 1 — water-filling is the unique majorization-minimal update, equalizes loads on its support, and solves Definition 4's program
-- statement:
--   Let $N\subseteq[n]$ be non-empty, $q>0$ and $\ell\in\mathbb R^n_{\ge0}$, and let $x^*=\mathrm{WF}(N,q,\ell)$ be the water-filling allocation. Then:
--   1. $x^*\in\Delta(N,q)$;
--   2. (Uniqueness) $x^*+\ell\preceq x+\ell$ for every $x\in\Delta(N,q)$, and $x^*$ is the only $x\in\Delta(N,q)$ for which $x+\ell$ is majorization minimal in $\{y+\ell: y\in\Delta(N,q)\}$;
--   3. (Equalized loads) $x^*(i)+\ell(i)=x^*(j)+\ell(j)$ for all $i,j$ in the support $\hat N=\{i\in N: x^*(i)>0\}$;
--   4. (Definition 4) $x^*$ is the unique maximizer of $\min_{i\in N}(x(i)+\ell(i))$ over $x\in\Delta(N,q)$: every other $x\in\Delta(N,q)$ has a strictly smaller minimum.
--
--   Differences from the source:
--   - generalization: Uniqueness and Equalized Loads → adds clause 1 (x* ∈ Δ(N, q)) and clause 4 (x* is the unique maximizer of Definition 4's program); reason: links the water-level formula used as the definition of WF to Definition 4 (the paper's 'allocation selected by water-filling'); the source's two clauses are clauses 2 and 3
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Observation 1, p. 8

import Mathlib
import Definitions.hex_33.hex_7b.Def_WaterFillingMinimax_Policy

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Observation 1** (Properties of water-filling; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Observation 1, p. 8).
For a non-empty neighbour set `N ⊆ [n]`, a quantity `q > 0` and a load vector `ℓ ∈ ℝⁿ_{≥0}`,
the water-filling allocation `x* = WF(N, q, ℓ)` satisfies:
* (feasibility) `x* ∈ Δ(N, q)`;
* (uniqueness) `x* + ℓ` is majorization minimal in `{x + ℓ | x ∈ Δ(N, q)}`, and it is the only
  such vector;
* (equalized loads) `x*(i) + ℓ(i) = x*(j) + ℓ(j)` for all `i, j` in the support
  `N̂ = {i ∈ N | x*(i) > 0}`;
* (Definition 4) `x*` is the unique maximizer of `min_{i ∈ N} (x(i) + ℓ(i))` over `Δ(N, q)`.

Formalization Note: `wfStep` is the water-level formula of the mission's definitions; the last
clause states that it is the solution of Definition 4's program (an added conclusion linking the
formula to Definition 4). Feasibility is the implicit "allocation selected by water-filling". -/
theorem observation_1 {n : ℕ} (N : Finset (Fin n)) (hN : N.Nonempty) (q : ℝ) (hq : 0 < q)
    (ℓ : Fin n → ℝ) (hℓ : Nonneg ℓ) :
    wfStep N q ℓ ∈ feasibleSet N q ∧
    (∀ y ∈ feasibleSet N q, Majorized (wfStep N q ℓ + ℓ) (y + ℓ)) ∧
    (∀ y ∈ feasibleSet N q, (∀ z ∈ feasibleSet N q, Majorized (y + ℓ) (z + ℓ)) →
      y = wfStep N q ℓ) ∧
    (∀ i ∈ N, ∀ j ∈ N, 0 < wfStep N q ℓ i → 0 < wfStep N q ℓ j →
      wfStep N q ℓ i + ℓ i = wfStep N q ℓ j + ℓ j) ∧
    (∀ y ∈ feasibleSet N q, y ≠ wfStep N q ℓ →
      N.inf' hN (fun i => y i + ℓ i) < N.inf' hN (fun i => wfStep N q ℓ i + ℓ i)) := by sorry

end WaterFillingMinimax
