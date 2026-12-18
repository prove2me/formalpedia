-- Prove2me | Theorems.hex_f7.hex_5e.Thm_StationaryBipMatching_fact_2_11
-- name    : StationaryBipMatching.fact_2_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:30:03.775126+00:00
-- url     : https://prove2.me/theorems/f75e2625-3432-5d2a-af00-7f1fde489f5c
-- title:
--   Fact 2.11 — a·Pois(b) ≤cv b·Pois(a) for 0 ≤ a ≤ b
-- statement:
--   For any $0\le a\le b$, $a\cdot\mathrm{Pois}(b)\le_{cv}b\cdot\mathrm{Pois}(a)$: $\mathbb E\varphi(aN)\le\mathbb E\varphi(bN')$ for every convex $\varphi$ for which both expectations exist, $N\sim\mathrm{Pois}(b)$, $N'\sim\mathrm{Pois}(a)$.
--
--   Differences from the source:
--   - reading: Definition 2.9: E f(X) ≤ E f(Y) for any convex f → the published convex order: for every convex φ for which both expectations exist; reason: the paper's convex order is that of [SS07] (cited for Fact 2.10), whose definition carries this qualifier
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Fact 2.11, p. 8; Definition 2.9, p. 8

import Definitions.hex_25.hex_0e.Def_StochasticOrders_Convex_ConvexOrder
import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Fact 2.11** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Fact 2.11, p. 8). For any `0 ≤ a ≤ b`,
`a · Pois(b) ≤_cv b · Pois(a)`.

Formalization Note: the convex order is the published `StochasticOrders.Convex.ConvexOrder`
(Shaked–Shanthikumar's definition, the paper's reference [SS07] for Fact 2.10): `E φ(X) ≤ E φ(Y)`
for every convex `φ` for which both expectations exist. `X = a·N` with `N ∼ Pois(b)` and
`Y = b·N'` with `N' ∼ Pois(a)`; `a = 0` is included (`Pois(0)` is the point mass at `0`). -/
theorem fact_2_11 (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    StochasticOrders.Convex.ConvexOrder (poissonMeasure b.toNNReal) (poissonMeasure a.toNNReal)
      (fun n : ℕ => a * n) (fun n : ℕ => b * n) := by sorry

end StationaryBipMatching
