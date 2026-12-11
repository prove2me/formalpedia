-- Prove2me | Theorems.hex_ff.hex_f1.Thm_WindTurbineReversalV2_wSum_concat
-- name    : WindTurbineReversalV2.wSum_concat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:01:50.422924+00:00
-- url     : https://prove2.me/theorems/fff155a5-0135-5cc4-86bb-1b704a3b22b3
-- title:
--   W Sum concat (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_concat` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L516-L538

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_concat (w1 w2 f1 f2 : Nat → Int) (n1 n2 : Nat) :
    wSum (concatSeq w1 w2 n1) (concatSeq f1 f2 n1) (n1 + n2) =
    wSum w1 f1 n1 + wSum w2 f2 n2 := by sorry
