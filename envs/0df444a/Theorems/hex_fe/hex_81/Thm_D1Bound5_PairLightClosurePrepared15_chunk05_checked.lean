-- Prove2me | Theorems.hex_fe.hex_81.Thm_D1Bound5_PairLightClosurePrepared15_chunk05_checked
-- name    : D1Bound5.PairLightClosurePrepared15.chunk05_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:11:37.672342+00:00
-- url     : https://prove2.me/theorems/fe81bee3-ec2e-40a9-8d37-3dfa8b096dab
-- title:
--   Indexed mutation-closure certificate for prepared pair 15
-- statement:
--   For prepared pair 15, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure15Chunk05.lean, lines 8-12, SHA-256 5cc7df94c153636821b30086df91ee1cb967e572c69ae4def0d34b5ba3f66711. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_c2.hex_ff.Def_D1Bound5_SmallPairPureClosureData15Destinations_Definitions
import Definitions.hex_40.hex_4a.Def_D1Bound5_SmallPairPureClosureData15Vertices_Definitions
import Definitions.hex_8f.hex_18.Def_D1Bound5_SmallPairPureClosureData15_Definitions

section
namespace D1Bound5.PairLightClosurePrepared15
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared15.chunk05_checked :
    pairLightIndexedWitnessesPrefixBool 0 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 320) (destinations.drop 320) = true := by sorry

end D1Bound5.PairLightClosurePrepared15
end
