-- Prove2me | Theorems.hex_f4.hex_2d.Thm_GlobalTheory_T_local_character_unitary
-- name    : GlobalTheory.T.local_character_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:30:46.707711+00:00
-- url     : https://prove2.me/theorems/f42dfd4b-f5e9-586d-82a2-cf2dca558d50
-- title:
--   T: local character unitary
-- statement:
--   The T construction uses the local character unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterUnitaryStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterUnitaryStatement.lean#L10-L12

import Mathlib
import Definitions.hex_03.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterUnitary
import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_33.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_character_unitary : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (ψ0 : AddChar k ℂ), Continuous ψ0 → ∀ x : k, ‖ψ0 x‖ = 1 := by sorry
