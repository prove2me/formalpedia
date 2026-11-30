-- Prove2me | Theorems.hex_e0.hex_37.Thm_Helfgott_mobiusReciprocalPair057_checked
-- name    : Helfgott.mobiusReciprocalPair057_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:32:23.707249+00:00
-- url     : https://prove2.me/theorems/e037a368-e824-42e2-b1d1-32c6819ab2ce
-- title:
--   Rounded reciprocal Mobius certificate on [933888, 950272)
-- statement:
--   The fixed rounded reciprocal Möbius certificate passes every arithmetic check on $933888\le n<950272$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge11815$, it also has a certified logarithm tier $K$ and satisfies $10(|S_n|+n)K\le3Q$. The remaining intervals, the candidate Möbius equality, and the soundness theorem are needed to conclude the complete reciprocal decay bound.
-- source:
--   Original kernel-checked finite arithmetic certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_cc.hex_93.Def_Helfgott_MobiusReciprocalTable1200001_Part14
open Helfgott

namespace Helfgott

theorem mobiusReciprocalPair057_checked : mobiusReciprocalTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 11815 1200001 9 933888 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block114 mobiusReciprocal1200001Block115) = true := by sorry

end Helfgott
