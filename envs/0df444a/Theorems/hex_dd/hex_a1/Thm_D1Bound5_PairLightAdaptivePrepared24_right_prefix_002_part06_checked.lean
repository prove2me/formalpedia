-- Prove2me | Theorems.hex_dd.hex_a1.Thm_D1Bound5_PairLightAdaptivePrepared24_right_prefix_002_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared24.right_prefix_002_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:19:42.795985+00:00
-- url     : https://prove2.me/theorems/dda1de58-b23c-4e6c-b674-b2f0aecda0c4
-- title:
--   Selected-floor prefix certificate for prepared pair 24, right list, part 6
-- statement:
--   For prepared pair 24, right list, part 6, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared24.sieve`. Original heads 392 through 415, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight24_002Part06.lean, lines 11-16, SHA-256 f24ee41b75c2a98ff3d4bad1b8f0ed55d4dbb7411dbec88453b855dfec57f8f9. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_55.hex_2d.Def_D1Bound5_SmallPairLightData24RightCached_Definitions
import Definitions.hex_c9.hex_51.Def_D1Bound5_SmallPairLightData24RightRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared24.right_prefix_002_part06_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 24
      (PairLightPrepared24.rightCached.drop 392)
      (PairLightPrepared24.rightRows.drop 392) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared24
end
