-- Prove2me | Theorems.hex_e2.hex_b4.Thm_GlobalTheory_T_exists_finite_cosets_unitIdeles_completedOrder
-- name    : GlobalTheory.T.exists_finite_cosets_unitIdeles_completedOrder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:30:44.125121+00:00
-- url     : https://prove2.me/theorems/e2b40df0-96da-56ff-b628-5c68a8ad535a
-- title:
--   T: exists finite cosets unit Ideles completed Order
-- statement:
--   The T construction uses the exists finite cosets unit Ideles completed Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteCosetsUnitIdelesCompletedOrderStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteCosetsUnitIdelesCompletedOrderStatement.lean#L8-L9

import Mathlib
import Definitions.hex_04.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCosetsUnitIdelesCompletedOrder
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValIotaLeOfMem
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCosetsUnitIdelesCompletedOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_cosets_unitIdeles_completedOrder : ∀ (E : Type) [Field E] [NumberField E] (c : Ideal (OF E)), c ≠ ⊥ → ∃ R : Finset (Af E)ˣ, ∀ y : (Af E)ˣ, (∀ w, Valued.v ((y : Af E) w) = 1) → ∃ r ∈ R, r⁻¹ * y ∈ hatOUnits c := by sorry
