-- Prove2me | Theorems.hex_f6.hex_7d.Thm_UpperTheory_V_Af_Rn_satHerm
-- name    : UpperTheory.V.Af.Rn.satHerm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:55:27.479022+00:00
-- url     : https://prove2.me/theorems/f67d5a54-05bc-5492-bafb-0ee9c873f329
-- title:
--   Rn: sat Herm
-- statement:
--   The Rn construction uses the sat Herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/SatHerm.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/SatHerm.lean#L7-L38

import Definitions.hex_70.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_RepNewformOf
import Definitions.hex_a7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_SatConj
import Definitions.hex_8c.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_UOfSat
import Definitions.hex_6e.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_SatHerm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V UpperTheory.V.TR UpperTheory.V.Sd UpperTheory.V.Af.Gk GlobalTheory.LFun

theorem UpperTheory.V.Af.Rn.satHerm :
    UpperTheory.V.Af.Rn.SatHerm := by sorry
