-- Prove2me | Theorems.hex_dc.hex_d6.Thm_WoodallTropicalFarkas_sumChainMinAux_closed
-- name    : WoodallTropicalFarkas.sumChainMinAux_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:07.634053+00:00
-- url     : https://prove2.me/theorems/dcd6c4f3-59f6-56de-8cf8-3b2cc8e27143
-- title:
--   Sum Chain Min Aux closed: Theorem 19: Closed-form triangular sum identity:
-- statement:
--   Theorem 19: Closed-form triangular sum identity:
--       2 * sum_{c=0}^{n-1} (c + 1 - tau) = n * (n + 1 - 2 * tau).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.sumChainMinAux_closed` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L371-L394

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.sumChainMinAux_closed (tau : Int) (n : Nat) :
    2 * sumChainMinAux tau n = (n : Int) * ((n : Int) + 1 - 2 * tau) := by sorry
