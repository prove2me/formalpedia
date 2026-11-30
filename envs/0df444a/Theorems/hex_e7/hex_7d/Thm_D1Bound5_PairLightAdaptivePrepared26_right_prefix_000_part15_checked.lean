-- Prove2me | Theorems.hex_e7.hex_7d.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_000_part15_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_000_part15_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:25:11.672801+00:00
-- url     : https://prove2.me/theorems/e77dca2f-a244-4b91-92b7-b906bfc6e163
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 15
-- statement:
--   For prepared pair 26, right list, part 15, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Heads 45 through 47 of the original first block; every full tail is retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_000Part15.lean, lines 7-11, SHA-256 99b94ee5555763629abed73d38709bc640bead02d9aafa0180aa7ec104436e98. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_000_part15_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached000.drop 45) (rightRows000.drop 45) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
