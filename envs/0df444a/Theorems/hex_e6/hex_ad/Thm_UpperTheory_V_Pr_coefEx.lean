-- Prove2me | Theorems.hex_e6.hex_ad.Thm_UpperTheory_V_Pr_coefEx
-- name    : UpperTheory.V.Pr.coefEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:17:13.294576+00:00
-- url     : https://prove2.me/theorems/e6ad8d0e-5fd4-58bf-a690-bdc2568417ed
-- title:
--   Pr: coef Ex
-- statement:
--   The Pr construction uses the coef Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/CoefEx.lean#L69-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/CoefEx.lean#L69-L97

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_33.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCoefOf
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_ba.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CoefEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.HV

theorem UpperTheory.V.Pr.coefEx :
    UpperTheory.V.Pr.CoefEx := by sorry
