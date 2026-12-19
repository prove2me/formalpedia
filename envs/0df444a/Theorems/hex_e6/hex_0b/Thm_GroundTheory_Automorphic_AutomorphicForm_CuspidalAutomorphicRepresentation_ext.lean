-- Prove2me | Theorems.hex_e6.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_ext
-- name    : GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:28:21.859044+00:00
-- url     : https://prove2.me/theorems/e60bdd78-9909-51d1-8d8c-516c216eb930
-- title:
--   Cuspidal Automorphic Representation: ext
-- statement:
--   The Cuspidal Automorphic Representation construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CuspidalRepBasic.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CuspidalRepBasic.lean#L12-L16

import Mathlib
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.ext {π π' : CuspidalAutomorphicRepresentation K n} (h : π.carrier = π'.carrier) : π = π' := by sorry
