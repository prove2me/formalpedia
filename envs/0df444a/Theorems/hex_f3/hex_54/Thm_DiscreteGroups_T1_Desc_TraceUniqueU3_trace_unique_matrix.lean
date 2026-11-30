-- Prove2me | Theorems.hex_f3.hex_54.Thm_DiscreteGroups_T1_Desc_TraceUniqueU3_trace_unique_matrix
-- name    : DiscreteGroups.T1.Desc.TraceUniqueU3.trace_unique_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:26.922859+00:00
-- url     : https://prove2.me/theorems/f35447b5-4c9d-53ff-be0d-8c3d8e145323
-- title:
--   Trace Unique U3: trace unique matrix
-- statement:
--   The Trace Unique U3 construction uses the trace unique matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TraceUniqueMatrix.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TraceUniqueMatrix.lean#L7-L46

import Mathlib
import Definitions.hex_7f.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUniqueMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc DiscreteGroups.T1.Desc.TraceUniqueU3
open Matrix

theorem DiscreteGroups.T1.Desc.TraceUniqueU3.trace_unique_matrix {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hg : ∀ A B, g (A * B) = g (B * A)) :
    ∃ c : ℂ, ∀ A, g A = c * A.trace := by sorry
