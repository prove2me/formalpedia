-- Prove2me | Theorems.hex_e6.hex_bf.Thm_UpperTheory_Lit_functionalsSeparate_of_howeUnram_of_siegelWeil
-- name    : UpperTheory.Lit.functionalsSeparate_of_howeUnram_of_siegelWeil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:58:24.042733+00:00
-- url     : https://prove2.me/theorems/e6bfbc31-4ee7-59b4-8a37-c803a8e25585
-- title:
--   Lit: functionals Separate of howe Unram of siegel Weil
-- statement:
--   The Lit construction uses the functionals Separate of howe Unram of siegel Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/FunctionalsSeparateOfHoweUnramOfSiegelWeil.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/FunctionalsSeparateOfHoweUnramOfSiegelWeil.lean#L17-L19

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_84.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_RealBranch
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_80.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RealFunctionalsSeparateOfHypothesis
import Definitions.hex_56.hex_d0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FunctionalsSeparateOfHoweUnramOfSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit

theorem UpperTheory.Lit.functionalsSeparate_of_howeUnram_of_siegelWeil (P : _root_.GlobalTheory.FunPr.ThetaLocalInputs) (hH : GlobalTheory.Hk3.HoweUnram)
    (hSW : GlobalTheory.Published.SiegelWeilUnitaryConvergent) : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate := by sorry
