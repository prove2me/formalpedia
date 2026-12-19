-- Prove2me | Theorems.hex_eb.hex_1b.Thm_UpperTheory_V_Br_holFin0
-- name    : UpperTheory.V.Br.holFin0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:28:19.99794+00:00
-- url     : https://prove2.me/theorems/eb1b07d7-6a15-55d0-aa9d-d146fd323259
-- title:
--   Br: hol Fin0
-- statement:
--   The Br construction uses the hol Fin0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/FinOfKer.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/FinOfKer.lean#L39-L57

import Definitions.hex_9e.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_HfStmt
import Definitions.hex_15.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CuspSet
import Definitions.hex_c4.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CtMoves
import Definitions.hex_63.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CoRatAff
import Definitions.hex_e0.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_HolCuspFin
import Definitions.hex_dc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolLin
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinSmoothContinuous
import Definitions.hex_66.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PeriodicIntegralFundamentalDomainInvariant
import Definitions.hex_81.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinConstantTermUpperBlock
import Definitions.hex_96.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinConstantTermOfPeriodMeanOfUpperBlock
import Definitions.hex_52.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_FinOfKer
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Eis

theorem UpperTheory.V.Br.holFin0 :
    UpperTheory.V.Sd.HolFin := by sorry
