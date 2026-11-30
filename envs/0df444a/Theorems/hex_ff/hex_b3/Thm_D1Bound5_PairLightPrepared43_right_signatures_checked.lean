-- Prove2me | Theorems.hex_ff.hex_b3.Thm_D1Bound5_PairLightPrepared43_right_signatures_checked
-- name    : D1Bound5.PairLightPrepared43.right_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:10:39.484048+00:00
-- url     : https://prove2.me/theorems/ffb3eace-7c0b-41db-ace5-facfd145da2c
-- title:
--   Pair Light Prepared43 — right signatures checked
-- statement:
--   Auxiliary result `PairLightPrepared43.right_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight43.lean, lines 15-17, SHA-256 778ebaf7087baf2c2c52c6723d8d0407db4d514b6cbf9df3656965adc2fb2674. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_9f.hex_24.Def_D1Bound5_SmallPairLightData43Right_Definitions_002

section
namespace D1Bound5.PairLightPrepared43
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared43.right_signatures_checked :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true := by sorry





end D1Bound5.PairLightPrepared43
end
