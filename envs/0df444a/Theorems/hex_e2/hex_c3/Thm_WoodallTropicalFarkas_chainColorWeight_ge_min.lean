-- Prove2me | Theorems.hex_e2.hex_c3.Thm_WoodallTropicalFarkas_chainColorWeight_ge_min
-- name    : WoodallTropicalFarkas.chainColorWeight_ge_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:02.015346+00:00
-- url     : https://prove2.me/theorems/e2c32549-fed1-56eb-9739-13e71812b653
-- title:
--   Chain Color Weight ge min: Theorem 18: Universal lower bound w(tau, i, c) >= chainColorMin(tau, c)
-- statement:
--   Theorem 18: Universal lower bound w(tau, i, c) >= chainColorMin(tau, c)
--       for ALL 0 <= i <= tau - 1 and c <= tau - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.chainColorWeight_ge_min` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L358-L364

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.chainColorWeight_ge_min (tau i c : Int)
    (hi0 : 0 <= i) (hi1 : i <= tau - 1) (hc1 : c <= tau - 1) :
    chainColorWeight tau i c >= chainColorMin tau c := by sorry
