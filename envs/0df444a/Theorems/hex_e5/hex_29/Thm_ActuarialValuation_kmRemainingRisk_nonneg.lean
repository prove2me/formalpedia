-- Prove2me | Theorems.hex_e5.hex_29.Thm_ActuarialValuation_kmRemainingRisk_nonneg
-- name    : ActuarialValuation.kmRemainingRisk_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T07:28:30.935544+00:00
-- url     : https://prove2.me/theorems/e5295190-3960-46d1-930e-4956e35a5049
-- title:
--   Observed risk sets and interval exits: kmRemainingRisk_nonneg
-- statement:
--   The observed cohort cannot have negative members remaining if total exits do not exceed the risk set. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   d+c\le r\Rightarrow r'\ge0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 267. Society of Actuaries, Mortality Differences by Handedness, Transactions of the Society of Actuaries 45 (1993), p. 267, https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf; Kaplan and Meier, Nonparametric Estimation from Incomplete Observations (1958), Journal of the American Statistical Association 53, pp. 457-481. Parent topic: At-risk exposure and deaths with administrative censoring, product-limit survival estimator and Greenwood variance correction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_0c.hex_f9.Def_actuarial_kmRemainingRisk
import Definitions.hex_96.hex_53.Def_actuarial_kmExitCount

namespace ActuarialValuation

theorem kmRemainingRisk_nonneg (r d c : ℝ) (h : kmExitCount d c ≤ r) : 0 ≤ kmRemainingRisk r d c := by sorry

end ActuarialValuation
