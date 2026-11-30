-- Prove2me | Theorems.hex_ec.hex_1f.Thm_D1Bound5_PairLightPrepared43_left_coverage_checked
-- name    : D1Bound5.PairLightPrepared43.left_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:02:46.082633+00:00
-- url     : https://prove2.me/theorems/ec1f7146-5d4f-4c4c-8c00-8a35ea6ec469
-- title:
--   Pair Light Prepared43 — left coverage checked
-- statement:
--   Auxiliary result `PairLightPrepared43.left_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightLeft43.lean, lines 11-13, SHA-256 b4a47defd44bf5d1e37b6de966b05ddd88610a6691a509d4e24545811769fc00. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002

section
namespace D1Bound5.PairLightPrepared43
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared43.left_coverage_checked :
    decide (leftCached.map Prod.fst = leftVertices) = true := by sorry







end D1Bound5.PairLightPrepared43
end
