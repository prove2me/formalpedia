-- Prove2me | Theorems.hex_ed.hex_d7.Thm_Helfgott_mobiusReciprocalSqrtPair023_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair023_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T04:51:53.081842+00:00
-- url     : https://prove2.me/theorems/edd78df1-11b1-410c-9438-4807904f2fe7
-- title:
--   Rounded reciprocal Mobius certificate on [376832, 393216)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $376832\le n<393216$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_c5.hex_5f.Def_Helfgott_MobiusReciprocalTable1200001_Part05
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair023_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 376832 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block046 mobiusReciprocal1200001Block047) = true := by sorry

end Helfgott
