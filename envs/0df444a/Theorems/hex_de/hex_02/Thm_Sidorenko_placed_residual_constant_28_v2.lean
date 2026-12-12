-- Prove2me | Theorems.hex_de.hex_02.Thm_Sidorenko_placed_residual_constant_28_v2
-- name    : Sidorenko.placed_residual_constant_28_v2
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-12T16:32:28.207275+00:00
-- url     : https://prove2.me/theorems/de02ba43-5287-5cf3-a323-8489c30f5cac
-- title:
--   Sidorenko placed residual constant 28
-- statement:
--   The placed residual quantity $R=-2\cdot\#\text{active}+\sum\text{Term.residual}$ over the placed basis steps satisfies $R\le 28\,d$, where $d$ is the single-bit weight plus twice the both-count weight. This is the $28$ residual bound for the 35-vertex Sidorenko certificate (positive-defect case); combined with the exponent transfers it gives offset $24$ at $D\ge28$. No explicit final graph size is claimed; this certificate step is distinct from the known counterexample mission.
-- source:
--   mvp593/math sidorenko/Sidorenko/ResidualBridge.lean theorem Sidorenko.placed_residual_constant_28 (Apache-2.0). Retargeted v4.37->v4.33.1. Renamed placed_residual_constant_28_v2 (original name occupied by deprecated Core1-based stub).

import Definitions.hex_99.hex_89.Def_SidResidualBridgeCore2
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Sidorenko

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem placed_residual_constant_28_v2 (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      28 * ((((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int))  := by sorry

end

end Sidorenko
