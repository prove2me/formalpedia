-- Prove2me | Theorems.hex_ea.hex_aa.Thm_WoodallTropicalFarkas_universal_chain_slope
-- name    : WoodallTropicalFarkas.universal_chain_slope
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:55.671828+00:00
-- url     : https://prove2.me/theorems/eaaafe4c-c6d5-5553-bc04-4132cb7c3f1c
-- title:
--   Universal chain slope: Theorem 20 (Master Universal All-tau Chain Slope Law):
-- statement:
--   Theorem 20 (Master Universal All-tau Chain Slope Law):
--       2 * ((tau - 1) + sum_{c=0}^{tau-2} (c + 1 - tau)) = -(tau - 1) * (tau - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.universal_chain_slope` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L396-L410

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.universal_chain_slope (tau : Nat) (htau : tau >= 2) :
    2 * (((tau : Int) - 1) + sumChainMinAux (tau : Int) (tau - 1)) =
    -(((tau : Int) - 1) * ((tau : Int) - 2)) := by sorry
