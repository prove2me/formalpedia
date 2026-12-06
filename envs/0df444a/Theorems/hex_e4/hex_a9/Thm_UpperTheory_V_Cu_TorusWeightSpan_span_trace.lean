-- Prove2me | Theorems.hex_e4.hex_a9.Thm_UpperTheory_V_Cu_TorusWeightSpan_span_trace
-- name    : UpperTheory.V.Cu.TorusWeightSpan.span_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:17.015097+00:00
-- url     : https://prove2.me/theorems/e4a9b921-2755-5323-b6d4-e7431ff79cc0
-- title:
--   Torus Weight Span: span trace
-- statement:
--   The Torus Weight Span construction uses the span trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L24-L30

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_76.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PTorusY
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.TorusWeightSpan

theorem UpperTheory.V.Cu.TorusWeightSpan.span_trace {Γ K : Type} [Group Γ] [Field K] (r : Γ →* M4 K) (E : Subfield K)
    (ht : ∀ g, (r g).trace ∈ E) {x : M4 K} (hx : x ∈ Submodule.span E (Set.range r)) : x.trace ∈ E := by sorry
