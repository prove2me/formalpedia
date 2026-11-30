-- Prove2me | Theorems.hex_ee.hex_09.Thm_D1Bound5_PairLightAdaptivePrepared5_left_prefix_000_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared5.left_prefix_000_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:05:33.795827+00:00
-- url     : https://prove2.me/theorems/ee098531-e92a-47d3-9535-5812d9a1f443
-- title:
--   Selected-floor prefix certificate for prepared pair 5, left list, part 6
-- statement:
--   For prepared pair 5, left list, part 6, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared5.sieve`. Original heads 72 through 83, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft5_000Part06.lean, lines 11-16, SHA-256 6630b4bfad738da7b81141f193a3b15ac96769967ec454c4bbb7c30d247fbc06. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_90.hex_c6.Def_D1Bound5_SmallPairLightData5LeftCached_Definitions
import Definitions.hex_93.hex_95.Def_D1Bound5_SmallPairLightData5LeftRows_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared5.left_prefix_000_part06_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 12
      (PairLightPrepared5.leftCached.drop 72)
      (PairLightPrepared5.leftRows.drop 72) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared5
end
