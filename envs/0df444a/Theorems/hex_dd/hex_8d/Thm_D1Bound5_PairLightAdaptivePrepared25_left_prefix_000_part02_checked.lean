-- Prove2me | Theorems.hex_dd.hex_8d.Thm_D1Bound5_PairLightAdaptivePrepared25_left_prefix_000_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared25.left_prefix_000_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:29:07.646169+00:00
-- url     : https://prove2.me/theorems/dd8d8b0e-dc9e-4844-b058-08f8f45c2f59
-- title:
--   Selected-floor prefix certificate for prepared pair 25, left list, part 2
-- statement:
--   For prepared pair 25, left list, part 2, the selected-floor certificate succeeds for at most `28` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared25.sieve`. Original heads 50 through 77, each compared with its entire remaining tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft25_000Part02.lean, lines 7-11, SHA-256 e497a4f96789a5149608340a1a5fee243352f6b7690d664432192ef432cedc41. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d3.hex_81.Def_D1Bound5_SmallPairLightAdaptiveData25_Definitions
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared25
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared25.left_prefix_000_part02_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared25.sieve 28
      (leftCached000.drop 50) (leftRows000.drop 50) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared25
end
