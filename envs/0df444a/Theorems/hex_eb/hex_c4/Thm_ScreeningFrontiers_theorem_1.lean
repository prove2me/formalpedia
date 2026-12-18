-- Prove2me | Theorems.hex_eb.hex_c4.Thm_ScreeningFrontiers_theorem_1
-- name    : ScreeningFrontiers.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:51.566258+00:00
-- url     : https://prove2.me/theorems/ebc4ed4c-07da-5452-891f-23d08aa2189d
-- title:
--   Theorem 1 — any surplus-elasticity frontier is an optimal menu
-- statement:
--   In the main model, let $X^\star$ be a surplus-elasticity frontier. For every admissible type distribution and every redistributive welfare weight, some IC and IR mechanism with allocations in $X^\star\cup\{\emptyset\}$ maximizes the objective over all IC and IR mechanisms into $X$.
--
--   Differences from the source:
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: surplus and elasticity orders defined on demand curves P(x,q) = v(x,F⁻¹(1−q)), strict for q ∈ (0,1) → type-space forms (1), (2) of p. 12 on [t̲,t̄], strict on (t̲,t̄), with d/dt log v = v_t / v; reason: equivalent because F is a strictly increasing bijection [t̲,t̄] → [0,1] (p. 12, footnote 13)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 1, p. 12

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Theorem 1** (Frank Yang, *Screening Frontiers*, arXiv:2602.20087v2, Theorem 1, p. 12).
Any surplus-elasticity frontier is an optimal menu.

In the main model (compact metrizable allocation space `X` containing the outside option `o`,
types `T = [t̲, t̄]`, value `v` satisfying the standing assumptions of p. 10), let `Xs` be a
surplus-elasticity frontier. Then for every admissible type distribution (continuous positive
density `f` on `T`) and every redistributive welfare weight `λ`, some IC and IR mechanism with
allocations in `Xs ∪ {o}` maximizes the objective over all IC and IR mechanisms into `X`. -/
theorem theorem_1 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (Xs : Set X) (hXs : IsSEFrontier v vt o tl th Xs)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    OptimalMenu v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs) := by sorry

end ScreeningFrontiers
