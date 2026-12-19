-- Prove2me | Theorems.hex_f3.hex_f9.Thm_UpperTheory_V_Af_Rn_holTwo
-- name    : UpperTheory.V.Af.Rn.holTwo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T19:23:09.933218+00:00
-- url     : https://prove2.me/theorems/f3f9a35d-72b3-5644-abd4-9580e8f6ac7e
-- title:
--   Rn: hol Two
-- statement:
--   The Rn construction uses the hol Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/HolTwo.lean#L7-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/HolTwo.lean#L7-L77

import Definitions.hex_70.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_RepNewformOf
import Definitions.hex_7e.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_HolVec
import Definitions.hex_35.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_HolTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.Af UpperTheory.V.Br Complex

theorem UpperTheory.V.Af.Rn.holTwo :
    UpperTheory.V.Af.Rn.LowTwo → UpperTheory.V.Af.Rn.HolTwo := by sorry
