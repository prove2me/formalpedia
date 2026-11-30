-- Prove2me | Theorems.hex_e5.hex_02.Thm_LateralTheory_DivDb_TangentFieldExtension_TanField_of
-- name    : LateralTheory.DivDb.TangentFieldExtension.TanField_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:02.238872+00:00
-- url     : https://prove2.me/theorems/e502bf69-7410-51a7-ab39-0cb486356430
-- title:
--   Tangent Field Extension: Tan Field of
-- statement:
--   The Tangent Field Extension construction uses the Tan Field of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentFieldExtension.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentFieldExtension.lean#L27-L42

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_13.hex_10.Def_Development_EtaleCohomology_DivisorCycles_TangentFieldExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentFieldExtension
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.TangentFieldExtension.TanField_of (hChain : Chain) : TanField := by sorry
