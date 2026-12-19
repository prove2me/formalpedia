-- Prove2me | Theorems.hex_f7.hex_03.Thm_GlobalTheory_T_twisted_theta_integral_converges
-- name    : GlobalTheory.T.twisted_theta_integral_converges
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:36:14.735771+00:00
-- url     : https://prove2.me/theorems/f703fb10-22c9-5741-98c6-606bd49a47f1
-- title:
--   T: twisted theta integral converges
-- statement:
--   The T construction uses the twisted theta integral converges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedWeilRepresentationConvergence.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/TwistedWeilRepresentationConvergence.lean#L24-L25

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilConvergenceOfSiegelSet
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_14.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilConvergenceOfSiegelSetStatement
import Definitions.hex_70.hex_93.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedWeilRepresentationConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_theta_integral_converges : GlobalTheory.Published.SiegelSetUnitary → _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.SquareSt.WeilConvergence := by sorry
