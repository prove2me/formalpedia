-- Prove2me | Theorems.hex_dd.hex_98.Thm_UpperTheory_V_Sd_holLin
-- name    : UpperTheory.V.Sd.holLin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:50:20.469483+00:00
-- url     : https://prove2.me/theorems/dd98aa99-808e-5ae1-b289-b323e4493a51
-- title:
--   Sd: hol Lin
-- statement:
--   The Sd construction uses the hol Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/HolLin.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/HolLin.lean#L12-L14

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_44.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeckeOperatorsCommuteOnAutomorphicForms
import Definitions.hex_54.hex_2b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PrincipalCongruenceAntitone
import Definitions.hex_dc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolLin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_70.hex_ff.Thm_UpperTheory_Reformulated_B_Gr32_holLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory.V UpperTheory.V.Sd

theorem UpperTheory.V.Sd.holLin :
    UpperTheory.V.Sd.HolLin := by sorry
