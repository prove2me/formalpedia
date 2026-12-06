-- Prove2me | Theorems.hex_f7.hex_7c.Thm_UpperTheory_V_Cu_TorusWeightSpan_span_mul
-- name    : UpperTheory.V.Cu.TorusWeightSpan.span_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:06:04.929488+00:00
-- url     : https://prove2.me/theorems/f77c041c-35eb-5ec1-854f-818388ae370a
-- title:
--   Torus Weight Span: span mul
-- statement:
--   The Torus Weight Span construction uses the span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L7-L22

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_76.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PTorusY
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem UpperTheory.V.Cu.TorusWeightSpan.span_mul {Γ K : Type} [Group Γ] [Field K] (r : Γ →* M4 K) (E : Subfield K) {x y : M4 K}
    (hx : x ∈ Submodule.span E (Set.range r)) (hy : y ∈ Submodule.span E (Set.range r)) :
    x * y ∈ Submodule.span E (Set.range r) := by sorry
