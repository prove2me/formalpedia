-- Prove2me | Theorems.hex_e1.hex_25.Thm_D1Bound5_PairLightPrepared33_left_signatures_checked
-- name    : D1Bound5.PairLightPrepared33.left_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:45:04.145751+00:00
-- url     : https://prove2.me/theorems/e1258450-af84-4667-aee1-5e0cd29ec2d4
-- title:
--   Pair Light Prepared33 — left signatures checked
-- statement:
--   Auxiliary result `PairLightPrepared33.left_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightLeft33.lean, lines 14-16, SHA-256 fd562dab2fff66c7216517ad717809d692a7cc81d83ebb2f96a9da31ca910943. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3f.hex_c7.Def_D1Bound5_SmallPairLightData33_Definitions_001
import Definitions.hex_d9.hex_c6.Def_D1Bound5_SmallPairLightData33_Definitions_002

section
namespace D1Bound5.PairLightPrepared33
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared33.left_signatures_checked :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true := by sorry





end D1Bound5.PairLightPrepared33
end
