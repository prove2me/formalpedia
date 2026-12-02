-- Prove2me | Theorems.hex_fd.hex_e7.Thm_GlobalTheory_T_exists_kronecker_cmLogPeriod_eq
-- name    : GlobalTheory.T.exists_kronecker_cmLogPeriod_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:12:00.92516+00:00
-- url     : https://prove2.me/theorems/fde78fb4-1abc-5581-b8c7-2f69b2387c8d
-- title:
--   T: exists kronecker cm Log Period eq
-- statement:
--   The T construction uses the exists kronecker cm Log Period eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsKroneckerCmLogPeriodEqParametersConstantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsKroneckerCmLogPeriodEqParametersConstantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_aa.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsKroneckerCmLogPeriodEqConst
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_6d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsKroneckerCmLogPeriodEqParametersConstantStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_kronecker_cmLogPeriod_eq : ∀ (D : D7) (Q : Par D), Q.PinHost → ∀ large₂ : SizeData₂ D, ∃ (_ : NeZero Q.H.d) (χ : DirichletCharacter ℂ Q.H.d), IsKroneckerChar χ ∧ (GlobalTheory.CM.logOm D.host.E χ).re = large₂.logOm := by sorry
