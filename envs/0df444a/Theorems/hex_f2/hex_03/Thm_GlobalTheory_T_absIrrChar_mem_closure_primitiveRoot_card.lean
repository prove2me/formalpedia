-- Prove2me | Theorems.hex_f2.hex_03.Thm_GlobalTheory_T_absIrrChar_mem_closure_primitiveRoot_card
-- name    : GlobalTheory.T.absIrrChar_mem_closure_primitiveRoot_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:29.886313+00:00
-- url     : https://prove2.me/theorems/f203d8a2-b47a-5fd6-bec2-fd6bbc0f8cad
-- title:
--   T: abs Irr Char mem closure primitive Root card
-- statement:
--   The T construction uses the abs Irr Char mem closure primitive Root card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharMemClosurePrimitiveRootCardStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharMemClosurePrimitiveRootCardStatement.lean#L7-L8

import Mathlib
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharMemClosurePrimitiveRootCard
import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharMemClosurePrimitiveRootCardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absIrrChar_mem_closure_primitiveRoot_card : ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G] {K : Type} [inst_2 : Field K] [inst_3 : CharZero K] (z : K), IsPrimitiveRoot z (Fintype.card G) → ∀ (χ : G → K), IsAbsIrrChar χ → ∀ g : G, χ g ∈ Subring.closure ({z} : Set K) := by sorry
