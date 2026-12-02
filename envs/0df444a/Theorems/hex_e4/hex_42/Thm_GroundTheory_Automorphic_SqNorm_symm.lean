-- Prove2me | Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
-- name    : GroundTheory.Automorphic.SqNorm.symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:57.659937+00:00
-- url     : https://prove2.me/theorems/e44291f4-5233-5136-8120-fc274f51064a
-- title:
--   Sq Norm: symm
-- statement:
--   The Sq Norm construction uses the symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L46-L58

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
variable (h2 : (2 : F) ≠ 0)
include h2

theorem GroundTheory.Automorphic.SqNorm.symm {s u : F} (hu : u ≠ 0) (h : SqNorm s u) : SqNorm u s := by sorry
