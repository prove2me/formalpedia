-- Prove2me | Theorems.hex_e6.hex_e5.Thm_D1Bound5_PairLightAdaptivePrepared19_left_pilot12_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared19.left_pilot12_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:05:31.084239+00:00
-- url     : https://prove2.me/theorems/e6e50ef7-bb83-42d5-b008-ba2610498533
-- title:
--   Selected-floor prefix certificate for prepared pair 19, left list, part 0
-- statement:
--   For prepared pair 19, left list, part 0, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared19.sieve`. Original heads 0 through 11, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft19_Pilot12Part00.lean, lines 11-16, SHA-256 24799646fdd1eb9948fcf108f4b889362d33ceff8f502b071b9f540e830edca0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
import Definitions.hex_c9.hex_d5.Def_D1Bound5_SmallPairLightData19LeftRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared19.left_pilot12_part00_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 12
      (PairLightPrepared19.leftCached.drop 0)
      (PairLightPrepared19.leftRows.drop 0) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared19
end
