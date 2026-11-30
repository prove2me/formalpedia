-- Prove2me | Theorems.hex_ef.hex_15.Thm_Helfgott_mobiusReciprocalSqrtPair047_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair047_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T05:18:11.953665+00:00
-- url     : https://prove2.me/theorems/ef1500b8-efe8-4f91-8288-6e3d7ff3098b
-- title:
--   Rounded reciprocal Mobius certificate on [770048, 786432)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $770048\le n<786432$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_84.hex_d4.Def_Helfgott_MobiusReciprocalTable1200001_Part11
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair047_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 770048 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block094 mobiusReciprocal1200001Block095) = true := by sorry

end Helfgott
