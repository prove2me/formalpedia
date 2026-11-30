-- Prove2me | Theorems.hex_ed.hex_e9.Thm_D1Bound5_PairLightAdaptivePrepared6_left_prefix_004_part05_checked
-- name    : D1Bound5.PairLightAdaptivePrepared6.left_prefix_004_part05_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:26:48.510877+00:00
-- url     : https://prove2.me/theorems/ede9dc95-1c2f-4dec-9d68-c13425ea77c2
-- title:
--   Selected-floor prefix certificate for prepared pair 6, left list, part 5
-- statement:
--   For prepared pair 6, left list, part 5, the selected-floor certificate succeeds for at most `31` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared6.sieve`. Original heads 435 through 465, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft6_004Part05.lean, lines 11-16, SHA-256 013feefbc1c03f9cbf52660584d17f0166e35b6db78e55a119183b5d68b7e322. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_db.hex_67.Def_D1Bound5_SmallPairLightData6LeftRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared6.left_prefix_004_part05_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 31
      (PairLightPrepared6.leftCached.drop 435)
      (PairLightPrepared6.leftRows.drop 435) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared6
end
