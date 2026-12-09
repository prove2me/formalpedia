-- Prove2me | Theorems.hex_dc.hex_1e.Thm_BesselWronskianParity_cancellation_exponent_bounds
-- name    : BesselWronskianParity.cancellation_exponent_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:56:32.269325+00:00
-- url     : https://prove2.me/theorems/dc1e60dc-c718-5e10-a576-6fc13eb1b060
-- title:
--   Cancellation exponent bounds: Exact decimal bracket for the endpoint cancellation exponent 8 - 4*sqrt(2):
-- statement:
--   Exact decimal bracket for the endpoint cancellation exponent 8 - 4*sqrt(2):
--       2.343145 < 8 - 4*sqrt(2) < 2.343146,
--       equivalently (8 - 2.343146)^2 < 32 < (8 - 2.343145)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.cancellation_exponent_bounds` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L260-L266

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.cancellation_exponent_bounds :
    (8000000 - 2343146 : Int) ^ 2 < 32 * (1000000 : Int) ^ 2
    ∧ 32 * (1000000 : Int) ^ 2 < (8000000 - 2343145 : Int) ^ 2 := by sorry
