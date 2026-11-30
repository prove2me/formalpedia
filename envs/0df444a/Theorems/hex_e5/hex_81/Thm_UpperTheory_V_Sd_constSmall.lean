-- Prove2me | Theorems.hex_e5.hex_81.Thm_UpperTheory_V_Sd_constSmall
-- name    : UpperTheory.V.Sd.constSmall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:33:02.489446+00:00
-- url     : https://prove2.me/theorems/e5810690-5c04-47ea-8cf0-82bf75f72c83
-- title:
--   Sd: const Small
-- statement:
--   The Sd construction uses the const Small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/ConstSmall.lean#L168-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/ConstSmall.lean#L168-L224

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_09.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_LkDist
import Definitions.hex_70.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EulerianNumeratorThree
import Definitions.hex_01.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EPrim
import Definitions.hex_70.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ConstSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Finset UpperTheory.V.Sd

theorem UpperTheory.V.Sd.constSmall :
    UpperTheory.V.Sd.ConstSmall := by sorry
