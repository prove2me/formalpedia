-- Prove2me | Theorems.hex_f2.hex_58.Thm_GlobalTheory_T_exists_twist_empty_local
-- name    : GlobalTheory.T.exists_twist_empty_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:38:29.453856+00:00
-- url     : https://prove2.me/theorems/f258cf5b-9b1f-57d0-a24f-66fcac995bef
-- title:
--   T: exists twist empty local
-- statement:
--   The T construction uses the exists twist empty local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistEmptyLocalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistEmptyLocalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocal
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_twist_empty_local : ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (nd : NData B.R B.host W.what₂), IsEmpty nd.Loc → ∃ tw : NTw B.R B.host W.what₂ B.LL0 nd, IsEmpty tw.Tw := by sorry
