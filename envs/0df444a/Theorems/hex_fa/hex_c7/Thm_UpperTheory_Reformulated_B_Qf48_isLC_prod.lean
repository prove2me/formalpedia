-- Prove2me | Theorems.hex_fa.hex_c7.Thm_UpperTheory_Reformulated_B_Qf48_isLC_prod
-- name    : UpperTheory.Reformulated.B.Qf48.isLC_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:38.094861+00:00
-- url     : https://prove2.me/theorems/fac795de-5b2b-5b2e-8a54-e0953106b000
-- title:
--   Qf48: is LC prod
-- statement:
--   The Qf48 construction uses the is LC prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsLCProd.lean#L3-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsLCProd.lean#L3-L11

import Mathlib
import Definitions.hex_62.hex_af.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsLCProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qf48.isLC_prod {X : Type*} {ι : Type*} [TopologicalSpace X] (T : Finset ι) (f : ι → X → ℂ)
    (h : ∀ i ∈ T, IsLocallyConstant (f i)) : IsLocallyConstant fun x ↦ ∏ i ∈ T, f i x := by sorry
