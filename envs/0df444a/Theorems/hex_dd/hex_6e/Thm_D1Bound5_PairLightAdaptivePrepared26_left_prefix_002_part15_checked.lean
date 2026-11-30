-- Prove2me | Theorems.hex_dd.hex_6e.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_002_part15_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.left_prefix_002_part15_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:54:59.962076+00:00
-- url     : https://prove2.me/theorems/dd6e7697-7f71-43d2-a38f-c6e37ac901f6
-- title:
--   Selected-floor prefix certificate for prepared pair 26, left list, part 15
-- statement:
--   For prepared pair 26, left list, part 15, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 158 through 160; all later vertices retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft26_002Part15.lean, lines 7-11, SHA-256 2bc1e5835a4c212459d3b61c483daf8b9a4344a9240242d824b6ecf1b62a583e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.left_prefix_002_part15_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (leftCached002.drop 45) (leftRows002.drop 45) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
