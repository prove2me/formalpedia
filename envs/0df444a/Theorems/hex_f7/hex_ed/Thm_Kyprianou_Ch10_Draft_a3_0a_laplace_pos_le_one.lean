-- Prove2me | Theorems.hex_f7.hex_ed.Thm_Kyprianou_Ch10_Draft_a3_0a_laplace_pos_le_one
-- name    : Kyprianou.Ch10.Draft.a3_0a_laplace_pos_le_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:26:11.159485+00:00
-- url     : https://prove2.me/theorems/f7ed2665-eb4f-52fe-9401-9663d5e7f991
-- title:
--   Laplace transform bounds for a conservative branching population
-- statement:
--   For a continuous-state branching process $Y$ with the branching property, the Markov property, cadlag paths, and a conservative population, the Laplace functional $L(x,t,\theta) = \int e^{-\theta Y_t} \, d\mathbb{P}_x$ satisfies $0 < L(x,t,\theta) \le 1$ for all initial masses $x$, times $t$, and parameters $\theta$, and $L(x,t,0) = 1$. Positivity is the content of the proved donor population_positive_laplace_all_times; the upper bound follows because the integrand $e^{-\theta m}$ is at most $1$ and the law is a probability measure; the value at $\theta = 0$ follows from conservativity, since the integrand is then almost surely $1$.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-0a (Build 9, Phase 1, leaf A3-0): Laplace bounds for a conservative
branching population. Positivity is the Proved donor
`Grey.population_positive_laplace_all_times` (afd28ebb); the `≤ 1` bound is
`expNegMass ≤ 1` pointwise over a probability measure; the `θ = 0` value uses
`ConservativePopulation` (the integrand is a.e. `1`). -/

theorem Kyprianou.Ch10.Draft.a3_0a_laplace_pos_le_one {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) :
    (∀ (x t θ : Time), 0 < laplace Y x t θ ∧ laplace Y x t θ ≤ 1) ∧
    (∀ (x t : Time), laplace Y x t 0 = 1) := by
  sorry
