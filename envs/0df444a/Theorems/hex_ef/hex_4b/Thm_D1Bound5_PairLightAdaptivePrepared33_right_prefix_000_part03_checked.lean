-- Prove2me | Theorems.hex_ef.hex_4b.Thm_D1Bound5_PairLightAdaptivePrepared33_right_prefix_000_part03_checked
-- name    : D1Bound5.PairLightAdaptivePrepared33.right_prefix_000_part03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:16:59.67663+00:00
-- url     : https://prove2.me/theorems/ef4b6432-5ab0-44c4-a5e9-291843f6cca3
-- title:
--   Selected-floor prefix certificate for prepared pair 33, right list, part 3
-- statement:
--   For prepared pair 33, right list, part 3, the selected-floor certificate succeeds for at most `41` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared33.sieve`. Original heads 96 through 136; each retains its entire original tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight33_000Part03.lean, lines 7-11, SHA-256 f09c22dcd7fb734877ecf8e491b7bce1f0dd674b118d106c1eb0b89195be11d9. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d8.hex_85.Def_D1Bound5_SmallPairLightAdaptiveData33_Definitions
import Definitions.hex_3f.hex_c7.Def_D1Bound5_SmallPairLightData33_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared33
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared33.right_prefix_000_part03_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared33.sieve 41
      (rightCached000.drop 96) (rightRows000.drop 96) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared33
end
