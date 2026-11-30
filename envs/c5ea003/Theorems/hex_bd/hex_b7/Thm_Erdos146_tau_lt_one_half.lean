-- Prove2me | Theorems.hex_bd.hex_b7.Thm_Erdos146_tau_lt_one_half
-- name    : Erdos146.tau_lt_one_half
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-04T04:42:26.630283+00:00
-- url     : https://prove2.me/theorems/bdb75cc0-aca3-43d6-9799-b97873e90fac
-- title:
--   The Hamming radius lies below one half
-- statement:
--   Verification that the parameters of Section 6 exist. The construction needs a Hamming radius $\tau \in (0, 1/2)$ and a sampling exponent $\beta$ with $A(\tau) < \beta < C(\tau)$, where $A(\tau) = \kappa + \tau\log_2 3$ and $C(\tau) = 2h(\tau) - 1$; the source verifies at the end of Section 6 that such parameters exist. The chosen radius satisfies $\tau < 1/2$.
-- source:
--   https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11374-L11379

import Definitions.hex_6d.hex_17.Def_erdos146_core2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.StarOrdered

open Erdos146
open Filter Finset SimpleGraph
open scoped Topology

theorem Erdos146.tau_lt_one_half : tau < (1 : ℝ) / 2 := by sorry
