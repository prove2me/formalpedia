-- Prove2me | Theorems.hex_e1.hex_f4.Thm_D1Bound5_PairLightClosurePrepared36_chunk09_checked
-- name    : D1Bound5.PairLightClosurePrepared36.chunk09_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:14:09.429389+00:00
-- url     : https://prove2.me/theorems/e1f4e243-342a-4ac9-8117-50379f4d742c
-- title:
--   Indexed mutation-closure certificate for prepared pair 36
-- statement:
--   For prepared pair 36, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure36Chunk09.lean, lines 8-12, SHA-256 a4120b6e5bc18731f7b70adb8cf44dcd190c9cc3bc11cd96ee76beead32ed5c9. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_18.hex_32.Def_D1Bound5_SmallPairPureClosureData36Destinations_Definitions
import Definitions.hex_f7.hex_ce.Def_D1Bound5_SmallPairPureClosureData36Vertices_Definitions
import Definitions.hex_c2.hex_b4.Def_D1Bound5_SmallPairPureClosureData36_Definitions

section
namespace D1Bound5.PairLightClosurePrepared36
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared36.chunk09_checked :
    pairLightIndexedWitnessesPrefixBool 1 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 576) (destinations.drop 576) = true := by sorry

end D1Bound5.PairLightClosurePrepared36
end
