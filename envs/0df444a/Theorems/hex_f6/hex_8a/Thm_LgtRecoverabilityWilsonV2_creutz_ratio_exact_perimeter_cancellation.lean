-- Prove2me | Theorems.hex_f6.hex_8a.Thm_LgtRecoverabilityWilsonV2_creutz_ratio_exact_perimeter_cancellation
-- name    : LgtRecoverabilityWilsonV2.creutz_ratio_exact_perimeter_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:52:15.977398+00:00
-- url     : https://prove2.me/theorems/f68a42c5-91b9-5804-98d8-eb408c6855c3
-- title:
--   Creutz ratio exact perimeter cancellation: T6: Exact Universal 2D Creutz Ratio Perimeter & Constant Cancellation:
-- statement:
--   T6: Exact Universal 2D Creutz Ratio Perimeter & Constant Cancellation:
--       chi(R, T) = (-ln W(R,T)) + (-ln W(R-1,T-1)) - (-ln W(R,T-1)) - (-ln W(R-1,T)) = sigma
--       identically for ALL c0, mu, sigma, R, T in Z!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.creutz_ratio_exact_perimeter_cancellation` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L72-L108

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.creutz_ratio_exact_perimeter_cancellation (c0 mu sigma R T : Int) :
    negLogWilson c0 mu sigma R T + negLogWilson c0 mu sigma (R - 1) (T - 1)
    - negLogWilson c0 mu sigma R (T - 1) - negLogWilson c0 mu sigma (R - 1) T = sigma := by sorry
