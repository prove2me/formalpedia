-- Prove2me | Theorems.hex_f0.hex_bd.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_002_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared21.right_parallel_002_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:25:57.936685+00:00
-- url     : https://prove2.me/theorems/f0bd1c62-3009-4d2e-a4c1-a72fafe34647
-- title:
--   Selected-floor prefix certificate for prepared pair 21, right list, part 1
-- statement:
--   For prepared pair 21, right list, part 1, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared21.sieve`. Original heads 196 through 207, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight21_002Part01.lean, lines 10-14, SHA-256 8de113ca77fa228ed191e40a23a24e828c20ba0270c53dc55f8061341a24213c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3d.hex_c3.Def_D1Bound5_SmallPairLightData21RightCached_Definitions
import Definitions.hex_89.hex_07.Def_D1Bound5_SmallPairLightData21RightRows_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared21.right_parallel_002_part01_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 12
      (PairLightPrepared21.rightCached.drop 196) (PairLightPrepared21.rightRows.drop 196) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared21
end
