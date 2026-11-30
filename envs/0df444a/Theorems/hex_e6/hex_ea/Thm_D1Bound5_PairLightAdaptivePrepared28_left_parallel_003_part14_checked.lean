-- Prove2me | Theorems.hex_e6.hex_ea.Thm_D1Bound5_PairLightAdaptivePrepared28_left_parallel_003_part14_checked
-- name    : D1Bound5.PairLightAdaptivePrepared28.left_parallel_003_part14_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:05:32.465745+00:00
-- url     : https://prove2.me/theorems/e6ea61bd-5e4d-472b-9497-4cab8ce5c3a6
-- title:
--   Selected-floor prefix certificate for prepared pair 28, left list, part 14
-- statement:
--   For prepared pair 28, left list, part 14, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared28.sieve`. Original heads 503 through 514, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft28_003Part14.lean, lines 10-14, SHA-256 83b69a99fc30efcff01bd4fe765d2b39848d3309122eb143e74f56e3576faf85. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_62.hex_b9.Def_D1Bound5_SmallPairLightData28LeftCached_Definitions
import Definitions.hex_1f.hex_24.Def_D1Bound5_SmallPairLightData28LeftRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared28.left_parallel_003_part14_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 12
      (PairLightPrepared28.leftCached.drop 503) (PairLightPrepared28.leftRows.drop 503) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared28
end
