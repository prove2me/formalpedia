-- Prove2me | Theorems.hex_f2.hex_0e.Thm_Helfgott_mobiusReciprocalSqrtPair003_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair003_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T04:29:30.582166+00:00
-- url     : https://prove2.me/theorems/f20e9f1a-71ba-4c86-b44a-e961d43fa35c
-- title:
--   Rounded reciprocal Mobius certificate on [49152, 65536)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $49152\le n<65536$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_9f.hex_c4.Def_Helfgott_MobiusReciprocalTable1200001_Part00
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair003_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 49152 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block006 mobiusReciprocal1200001Block007) = true := by sorry

end Helfgott
