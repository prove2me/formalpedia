-- Prove2me | Theorems.hex_f6.hex_cb.Thm_D1Bound5_PairLightPrepared47_right_coverage_checked
-- name    : D1Bound5.PairLightPrepared47.right_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:04:28.354201+00:00
-- url     : https://prove2.me/theorems/f6cb9839-80b7-4b83-b9de-3e98c2354c72
-- title:
--   Pair Light Prepared47 — right coverage checked
-- statement:
--   Auxiliary result `PairLightPrepared47.right_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight47.lean, lines 7-9, SHA-256 355ed326016df7561798201e0e3affdfea19475d8fa22c49999126fab337ba69. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_bb.hex_7c.Def_D1Bound5_SmallPairLightData47_Definitions_003
import Definitions.hex_d4.hex_92.Def_D1Bound5_SmallPairLightData47_Definitions_004

section
namespace D1Bound5.PairLightPrepared47
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared47.right_coverage_checked :
    decide (rightCached.map Prod.fst = rightVertices) = true := by sorry







end D1Bound5.PairLightPrepared47
end
