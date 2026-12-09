-- Prove2me | Theorems.hex_e7.hex_46.Thm_WoodallTropicalFarkas_one_corner_0_nonneg
-- name    : WoodallTropicalFarkas.one_corner_0_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:24.837191+00:00
-- url     : https://prove2.me/theorems/e7467f8a-f976-55d5-91e2-b395b139fc55
-- title:
--   One corner 0 nonneg: Theorem 15e (1-Corner Block {0} = {(0,0)} WITH ARBITRARY b0..b3 >= 0):
-- statement:
--   Theorem 15e (1-Corner Block {0} = {(0,0)} WITH ARBITRARY b0..b3 >= 0):
--       Phi = b1 + b2 + 2*b3 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.one_corner_0_nonneg` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L291-L295

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.one_corner_0_nonneg (b1 b2 b3 : Int) (h1 : b1 >= 0) (h2 : b2 >= 0) (h3 : b3 >= 0) :
    b1 + b2 + 2 * b3 >= 0 := by sorry
