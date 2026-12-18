-- Prove2me | Theorems.hex_e1.hex_b8.Thm_ScreeningFrontiers_lemma_8
-- name    : ScreeningFrontiers.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:51.569324+00:00
-- url     : https://prove2.me/theorems/e1b8c033-86bf-54ed-a449-53ec758b8ff0
-- title:
--   Lemma 8 (Stochastic Finite Approximation) — V(∆(X(n))) → V(∆(X)) for finite X(n)
-- statement:
--   In the main model, for every admissible type distribution and redistributive welfare weight, there are finite sets $X(n)\subseteq X$ with $V(\Delta(X(n)))\to V(\Delta(X))$, where $V(\Delta(Y))$ is the supremum over IC and IR stochastic mechanisms with lotteries in $\Delta(Y)$.
--
--   Differences from the source:
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: V(∆(Y)) a real supremum → the supremum in EReal and convergence in EReal; reason: V is finite here (p. 62)
--   - reading: "for any compact metric X" → for every X, value v, type distribution and weight satisfying the main model's standing assumptions; reason: Lemma 8 is stated and used within the main model (p. 62)
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 8, p. 63

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set Filter Topology

namespace ScreeningFrontiers

/-- **Lemma 8 (Stochastic Finite Approximation)** (arXiv:2602.20087v2, Lemma 8, p. 63). For any
compact metric `X`, there exists a sequence `X(n) ⊆ X` where each `X(n)` is finite such that
`lim_{n→∞} V(∆(X(n))) = V(∆(X))`, where `V(∆(Y))` is the supremum of the objective over IC and
IR stochastic mechanisms with lotteries in `∆(Y)` (p. 62).

Stated in the main model, for every admissible type distribution and redistributive welfare
weight. -/
theorem lemma_8 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    ∃ Xn : ℕ → Set X, (∀ n, (Xn n).Finite) ∧
      Tendsto (fun n => stochMenuValue v (Icc tl th) (densityMeasure tl th f) lam (Xn n)) atTop
        (𝓝 (stochMenuValue v (Icc tl th) (densityMeasure tl th f) lam univ)) := by sorry

end ScreeningFrontiers
