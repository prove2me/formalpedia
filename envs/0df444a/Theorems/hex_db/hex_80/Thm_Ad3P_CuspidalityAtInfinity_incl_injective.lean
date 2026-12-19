-- Prove2me | Theorems.hex_db.hex_80.Thm_Ad3P_CuspidalityAtInfinity_incl_injective
-- name    : Ad3P.CuspidalityAtInfinity.incl_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:29:54.997299+00:00
-- url     : https://prove2.me/theorems/db80cd55-555d-5823-bd3a-9a83af9ccfaf
-- title:
--   Cuspidality At Infinity: incl injective
-- statement:
--   The Cuspidality At Infinity construction uses the incl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L110-L112

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_f4.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_incl_injective
import Theorems.hex_7f.hex_cb.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_incl_injective
import Theorems.hex_d0.hex_9d.Thm_GlobalTheory_AdLat_UnitRoot_incl_injective
import Theorems.hex_b9.hex_55.Thm_GlobalTheory_BaseChangeComponents_incl_injective
import Theorems.hex_a8.hex_44.Thm_GlobalTheory_CrysExt_incl_injective
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FramedForms_incl_injective
import Theorems.hex_41.hex_9a.Thm_GlobalTheory_SmoothDescent_incl_injective
import Theorems.hex_1f.hex_19.Thm_PI_UnitaryDimensionFormula_StabB_incl_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)

theorem Ad3P.CuspidalityAtInfinity.incl_injective : Function.Injective (incl hV) := by sorry
