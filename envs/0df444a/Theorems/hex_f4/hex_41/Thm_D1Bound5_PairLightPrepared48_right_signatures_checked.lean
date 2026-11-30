-- Prove2me | Theorems.hex_f4.hex_41.Thm_D1Bound5_PairLightPrepared48_right_signatures_checked
-- name    : D1Bound5.PairLightPrepared48.right_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:53:27.466456+00:00
-- url     : https://prove2.me/theorems/f441bc84-c4cb-4aed-ad39-7f4d50cca970
-- title:
--   Pair Light Prepared48 — right signatures checked
-- statement:
--   Auxiliary result `PairLightPrepared48.right_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight48.lean, lines 14-16, SHA-256 56565e4beae9f0a378dcfb2ed3f4d9c8fb39097b816de06062e21fa72b9ae986. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_8e.hex_f6.Def_D1Bound5_SmallPairLightData48Right_Definitions_002

section
namespace D1Bound5.PairLightPrepared48
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared48.right_signatures_checked :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true := by sorry





end D1Bound5.PairLightPrepared48
end
