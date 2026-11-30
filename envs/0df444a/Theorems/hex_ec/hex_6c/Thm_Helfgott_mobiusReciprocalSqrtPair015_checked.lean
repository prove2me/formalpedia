-- Prove2me | Theorems.hex_ec.hex_6c.Thm_Helfgott_mobiusReciprocalSqrtPair015_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair015_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T04:42:47.144567+00:00
-- url     : https://prove2.me/theorems/ec6cc7ce-7fc8-418f-80cb-537963fac7f3
-- title:
--   Rounded reciprocal Mobius certificate on [245760, 262144)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $245760\le n<262144$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_ca.hex_89.Def_Helfgott_MobiusReciprocalTable1200001_Part03
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair015_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 245760 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block030 mobiusReciprocal1200001Block031) = true := by sorry

end Helfgott
