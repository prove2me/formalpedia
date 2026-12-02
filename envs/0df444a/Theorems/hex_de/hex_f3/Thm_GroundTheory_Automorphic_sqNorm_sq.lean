-- Prove2me | Theorems.hex_de.hex_f3.Thm_GroundTheory_Automorphic_sqNorm_sq
-- name    : GroundTheory.Automorphic.sqNorm_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:58.536794+00:00
-- url     : https://prove2.me/theorems/def36158-9fd2-5f25-ad79-091861d74f58
-- title:
--   Automorphic: sq Norm sq
-- statement:
--   The Automorphic construction uses the sq Norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L18-L18

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.LocalField ValuativeRel
variable {F : Type*} [Field F]

theorem GroundTheory.Automorphic.sqNorm_sq (s : F) (x : F) : SqNorm s (x ^ 2) := by sorry
