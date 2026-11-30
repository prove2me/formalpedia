-- Prove2me | Theorems.hex_e8.hex_bf.Thm_D1Bound5_PairLightAdaptivePrepared40_right_coverage_checked
-- name    : D1Bound5.PairLightAdaptivePrepared40.right_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:28:50.931991+00:00
-- url     : https://prove2.me/theorems/e8bf629f-bd64-4150-9f0a-5c2276a78991
-- title:
--   Pair Light Adaptive Prepared40 — right coverage checked
-- statement:
--   Auxiliary result `PairLightAdaptivePrepared40.right_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAdaptiveValidation40.lean, lines 16-18, SHA-256 dbaa3a92c86ba3f63b6cf1c97595fb664c831f2aca96f836b36c63f3c6b9147d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_36.hex_6b.Def_D1Bound5_SmallPairLightData40_Definitions_003
import Definitions.hex_38.hex_6c.Def_D1Bound5_SmallPairLightData40_Definitions_004

section
namespace D1Bound5.PairLightAdaptivePrepared40
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.D1Bound5.PairLightAdaptivePrepared40.right_coverage_checked :
    decide (PairLightPrepared40.rightCached.map Prod.fst = PairLightPrepared40.rightVertices) = true := by sorry




end D1Bound5.PairLightAdaptivePrepared40
end
