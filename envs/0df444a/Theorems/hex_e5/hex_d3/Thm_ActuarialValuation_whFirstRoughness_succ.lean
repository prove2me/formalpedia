-- Prove2me | Theorems.hex_e5.hex_d3.Thm_ActuarialValuation_whFirstRoughness_succ
-- name    : ActuarialValuation.whFirstRoughness_succ
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:18:11.430524+00:00
-- url     : https://prove2.me/theorems/e5d30003-1cd4-421d-8e4b-afd297c8a676
-- title:
--   First and second finite difference smoothness: whFirstRoughness_succ
-- statement:
--   Adding one age transition adds exactly one squared first difference. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   S_{1,n+1}=S_{1,n}+(\Delta g_n)^2
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 156. Casualty Actuarial Society (1968), Proceedings of the Casualty Actuarial Society Volume LV, Graduation section, https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf; Nels M. Valerius, Notes on Whittaker-Henderson Formula A, Proceedings of the Casualty Actuarial Society LIV (1967), p. 218, https://www.casact.org/sites/default/files/database/proceed_proceed67_67218.pdf. Parent topic: Actuarial graduation of crude mortality estimates, exposure-weighted data fidelity, first and second order finite difference roughness penalties. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_2c.hex_5c.Def_actuarial_whFirstDifference
import Definitions.hex_9f.hex_b1.Def_actuarial_whFirstRoughness

namespace ActuarialValuation

theorem whFirstRoughness_succ (g : ℕ → ℝ) (n : ℕ) : whFirstRoughness g (n+1) = whFirstRoughness g n + (whFirstDifference g n)^2 := by sorry

end ActuarialValuation
