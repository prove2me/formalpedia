-- Prove2me | Theorems.hex_e0.hex_c8.Thm_D1Bound5_PairLightAdaptivePrepared35_left_prefix_000_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared35.left_prefix_000_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:03:13.233803+00:00
-- url     : https://prove2.me/theorems/e0c85cea-f4da-4e1d-9042-d8d1a8b12254
-- title:
--   Selected-floor prefix certificate for prepared pair 35, left list, part 1
-- statement:
--   For prepared pair 35, left list, part 1, the selected-floor certificate succeeds for at most `30` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared35.sieve`. Original heads 28 through 57; each retains its entire original tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft35_000Part01.lean, lines 7-11, SHA-256 4228fa6a360e3f753885ac7d7fe73460bdb36a96eec003ba8d2bacda8aeec98f. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_47.hex_e4.Def_D1Bound5_SmallPairLightAdaptiveData35_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared35
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared35.left_prefix_000_part01_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared35.sieve 30
      (leftCached000.drop 28) (leftRows000.drop 28) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared35
end
