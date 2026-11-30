-- Prove2me | Theorems.hex_f9.hex_50.Thm_D1Bound5_PairLightAdaptivePrepared24_left_prefix_002_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared24.left_prefix_002_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:09:49.922971+00:00
-- url     : https://prove2.me/theorems/f9500a1e-cf42-44c5-86a7-3cd22b16c45e
-- title:
--   Selected-floor prefix certificate for prepared pair 24, left list, part 1
-- statement:
--   For prepared pair 24, left list, part 1, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared24.sieve`. Original heads 272 through 295, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft24_002Part01.lean, lines 11-16, SHA-256 88b5be29199fbe3af371c34b4a3a51b8333f24e112ae6e25bd67ea454cbd14ea. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
import Definitions.hex_f5.hex_d4.Def_D1Bound5_SmallPairLightData24LeftRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared24.left_prefix_002_part01_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 24
      (PairLightPrepared24.leftCached.drop 272)
      (PairLightPrepared24.leftRows.drop 272) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared24
end
