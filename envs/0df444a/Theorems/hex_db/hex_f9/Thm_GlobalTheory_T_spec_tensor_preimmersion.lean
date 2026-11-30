-- Prove2me | Theorems.hex_db.hex_f9.Thm_GlobalTheory_T_spec_tensor_preimmersion
-- name    : GlobalTheory.T.spec_tensor_preimmersion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:26.706981+00:00
-- url     : https://prove2.me/theorems/dbf96cb9-fca8-440b-a278-66a046f0f4d5
-- title:
--   T: spec tensor preimmersion
-- statement:
--   The T construction uses the spec tensor preimmersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecTensorPreimmersionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecTensorPreimmersionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_15.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecTensorPreimmersion
import Mathlib
import Definitions.hex_ec.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecTensorPreimmersionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.spec_tensor_preimmersion : ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (T : Scheme.Pullback.Triplet f g), IsPreimmersion T.SpecTensorTo := by sorry
