-- Prove2me | Theorems.hex_fb.hex_c6.Thm_ActuarialValuation_kmCensorHazard_zero
-- name    : ActuarialValuation.kmCensorHazard_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T07:29:37.90945+00:00
-- url     : https://prove2.me/theorems/fbc6f089-87a9-4f3e-be7e-8f3f20c8eddc
-- title:
--   Observed risk sets and interval exits: kmCensorHazard_zero
-- statement:
--   A zero censor count yields zero censoring fraction. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   c=0\Rightarrow c/r=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 267. Society of Actuaries, Mortality Differences by Handedness, Transactions of the Society of Actuaries 45 (1993), p. 267, https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf; Kaplan and Meier, Nonparametric Estimation from Incomplete Observations (1958), Journal of the American Statistical Association 53, pp. 457-481. Parent topic: At-risk exposure and deaths with administrative censoring, product-limit survival estimator and Greenwood variance correction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e7.hex_6b.Def_actuarial_kmCensorHazard

namespace ActuarialValuation

theorem kmCensorHazard_zero (r : ℝ) : kmCensorHazard 0 r = 0 := by sorry

end ActuarialValuation
