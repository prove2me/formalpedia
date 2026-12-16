-- Prove2me | Theorems.hex_eb.hex_ff.Thm_GlobalTheory_T_exists_ringHom_cyclotomicAway_to_field_primitiveRoot
-- name    : GlobalTheory.T.exists_ringHom_cyclotomicAway_to_field_primitiveRoot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:56:34.91176+00:00
-- url     : https://prove2.me/theorems/ebff18b4-1749-51b1-a653-c4a27c3c1097
-- title:
--   T: exists ring Hom cyclotomic Away to field primitive Root
-- statement:
--   The T construction uses the exists ring Hom cyclotomic Away to field primitive Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomCyclotomicAwayToFieldPrimitiveRootStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomCyclotomicAwayToFieldPrimitiveRootStatement.lean#L8-L10

import Mathlib
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomCyclotomicAwayToFieldPrimitiveRoot
import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_1d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrLift
import Definitions.hex_92.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomCyclotomicAwayToFieldPrimitiveRootStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SiegelTor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ringHom_cyclotomicAway_to_field_primitiveRoot : ∀ (M : ℕ), M ≠ 0 → ∀ (K : Type) [Field K] (y : K), IsPrimitiveRoot y M → IsUnit (M : K) →
  ∃ β : cycAway M →+* K, β (zetaAway M) = y := by sorry
