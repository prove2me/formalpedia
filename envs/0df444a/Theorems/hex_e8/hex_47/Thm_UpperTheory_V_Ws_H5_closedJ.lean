-- Prove2me | Theorems.hex_e8.hex_47.Thm_UpperTheory_V_Ws_H5_closedJ
-- name    : UpperTheory.V.Ws.H5.closedJ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:28:49.126609+00:00
-- url     : https://prove2.me/theorems/e847a7b2-69cd-5887-93ae-d1ceeb7edbeb
-- title:
--   H5: closed J
-- statement:
--   The H5 construction uses the closed J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/ClosedJ.lean#L5-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/ClosedJ.lean#L5-L22

import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Definitions.hex_65.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_ClosedJ
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Ws.H5

theorem UpperTheory.V.Ws.H5.closedJ :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R) (b : R), (∀ N : ℕ, b ∈ J ⊔ maximalIdeal R ^ (N + 1)) → b ∈ J := by sorry
