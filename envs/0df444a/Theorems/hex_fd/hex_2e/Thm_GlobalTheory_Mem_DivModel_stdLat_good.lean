-- Prove2me | Theorems.hex_fd.hex_2e.Thm_GlobalTheory_Mem_DivModel_stdLat_good
-- name    : GlobalTheory.Mem.DivModel.stdLat_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:50.825808+00:00
-- url     : https://prove2.me/theorems/fd2ebda0-b0e7-58bc-bd3d-56abd09e76ca
-- title:
--   Div Model: std Lat good
-- statement:
--   The Div Model construction uses the std Lat good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L212-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L212-L216

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.Mem.DivModel.stdLat_good (n : ℕ) : (stdLat K n).Good := by sorry
