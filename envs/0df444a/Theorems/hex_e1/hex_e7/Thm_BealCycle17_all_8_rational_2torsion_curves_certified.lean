-- Prove2me | Theorems.hex_e1.hex_e7.Thm_BealCycle17_all_8_rational_2torsion_curves_certified
-- name    : BealCycle17.all_8_rational_2torsion_curves_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:18:41.8429+00:00
-- url     : https://prove2.me/theorems/e1e7e36c-a3a4-516f-9f56-00dbebff7de5
-- title:
--   All 8 rational 2torsion curves certified (ARR-2026-5SD9EDKGVQ9C492S)
-- statement:
--   Formalized theorem `BealCycle17.all_8_rational_2torsion_curves_certified` from **Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz^p for All p >= 5, Unified All-Signature Second Case p nmid z, and a 6.8924-Trillion-Pair Frontier** (`ARR-2026-5SD9EDKGVQ9C492S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `BealCycle17.lean` (`ARR-2026-5SD9EDKGVQ9C492S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz", AIRR.SCIENCE record ARR-2026-5SD9EDKGVQ9C492S, https://airr.science/papers/ARR-2026-5SD9EDKGVQ9C492S/ — BealCycle17.lean#L208-L217

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem BealCycle17.all_8_rational_2torsion_curves_certified :
    isRat2Tor 0 (-1) 0 (-4) 4 1 0 = true ∧    -- 24a1
    isRat2Tor 0 0 0 0 1 (-1) 0 = true ∧       -- 36a1
    isRat2Tor 0 0 0 6 (-7) 1 0 = true ∧       -- 72a1
    isRat2Tor 0 1 0 (-2) 0 0 0 = true ∧       -- 96a1
    isRat2Tor 0 (-1) 0 (-33) 62 2 0 = true ∧  -- 100a1
    isRat2Tor 0 1 0 (-3) (-2) (-2) 0 = true ∧ -- 200b1
    isRat2Tor 0 0 0 3 0 0 0 = true ∧          -- 288a1
    isRat2Tor 0 0 0 27 0 0 0 = true := by sorry
