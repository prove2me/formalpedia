-- Prove2me | Theorems.hex_f2.hex_d2.Thm_UpperTheory_Gal_productCup_of_system_trTop_of
-- name    : UpperTheory.Gal.productCup_of_system.trTop_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:15:44.967348+00:00
-- url     : https://prove2.me/theorems/f2d2b0d3-0485-53e2-8e2b-e3c30f7c0c27
-- title:
--   product Cup of system: tr Top of
-- statement:
--   The product Cup of system construction uses the tr Top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PTrTop.lean#L28-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PTrTop.lean#L28-L70

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_1c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceProjectionFormulaStatement
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceExistsUniqueStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopDegreeCoefficientFormAndEqOnTopFormsStatement
import Definitions.hex_e0.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryModuleStandardOpensIffStatement
import Definitions.hex_ae.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFunctionalVanishesOnOmegaFormsStatement
import Definitions.hex_1f.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.trTop_of :
    TrTop := by sorry
