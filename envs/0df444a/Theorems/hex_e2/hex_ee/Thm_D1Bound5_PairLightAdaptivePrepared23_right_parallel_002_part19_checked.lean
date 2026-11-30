-- Prove2me | Theorems.hex_e2.hex_ee.Thm_D1Bound5_PairLightAdaptivePrepared23_right_parallel_002_part19_checked
-- name    : D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part19_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:06:17.597265+00:00
-- url     : https://prove2.me/theorems/e2ee28be-75dc-4380-8f56-213c6d328db7
-- title:
--   Selected-floor prefix certificate for prepared pair 23, right list, part 19
-- statement:
--   For prepared pair 23, right list, part 19, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared23.sieve`. Original heads 442 through 453, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight23_002Part19.lean, lines 10-14, SHA-256 506d16d87227f07f5f6d2975a18058cb6daf230af301ff14f7f2f5984f79401a. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_bf.hex_e8.Def_D1Bound5_SmallPairLightData23RightRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part19_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.rightCached.drop 442) (PairLightPrepared23.rightRows.drop 442) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared23
end
