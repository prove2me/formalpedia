-- Prove2me | Theorems.hex_f1.hex_f7.Thm_P2M_GlobalTheory_AlgStep_nsq_nonneg__3ae395b2d4e6
-- name    : P2M_GlobalTheory_AlgStep_nsq_nonneg__3ae395b2d4e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:05:11.548779+00:00
-- url     : https://prove2.me/theorems/f1f783d4-13a3-5ad9-bd21-1eda758c10f6
-- title:
--   P2 M Global Theory Alg Step nsq nonneg  3ae395b2d4e6: P2 M Global Theory Alg Step nsq nonneg  3ae395b2d4e6
-- statement:
--   The P2 M Global Theory Alg Step nsq nonneg  3ae395b2d4e6 construction uses the P2 M Global Theory Alg Step nsq nonneg  3ae395b2d4e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqrtNsqLeOfAbsLe.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqrtNsqLeOfAbsLe.lean#L24-L26

import Mathlib
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_e8.hex_00.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SumOfSquaresIdentityHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_41.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhoNNormLeAndCasimirArith
import Definitions.hex_15.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KtypesWithinSteps
import Definitions.hex_71.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqrtNsqLeOfAbsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.AlgStep

theorem P2M_GlobalTheory_AlgStep_nsq_nonneg__3ae395b2d4e6 {n : ℕ} (u : Fin n → ℝ) : 0 ≤ nsq u := by sorry

alias «GlobalTheory».«AlgStep».«nsq_nonneg'» := P2M_GlobalTheory_AlgStep_nsq_nonneg__3ae395b2d4e6
