-- Prove2me | Theorems.hex_f1.hex_1d.Thm_GroundTheory_Automorphic_SqNorm_inv
-- name    : GroundTheory.Automorphic.SqNorm.inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:58.621237+00:00
-- url     : https://prove2.me/theorems/f11db80f-dc8f-58e5-9865-1f8248cd6cbf
-- title:
--   Sq Norm: inv
-- statement:
--   The Sq Norm construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L25-L30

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

theorem GroundTheory.Automorphic.SqNorm.inv {s a : F} (ha : SqNorm s a) : SqNorm s a⁻¹ := by sorry
