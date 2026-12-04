-- Prove2me | Theorems.hex_fe.hex_34.Thm_GlobalTheory_PMon_Ram_jumpSum_le_add
-- name    : GlobalTheory.PMon.Ram.jumpSum_le_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:23.619971+00:00
-- url     : https://prove2.me/theorems/fe34191e-762e-59b2-b6a6-8de455ed2ef9
-- title:
--   Ram: jump Sum le add
-- statement:
--   The Ram construction uses the jump Sum le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumLeAdd.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumLeAdd.lean#L21-L39

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumLeAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.jumpSum_le_add : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B C : Subgroup G), Antitone R →
    (∃ m, R m = ⊥) → B ≤ A → jumpSum R A C ≤ jumpSum R A B + jumpSum R B C := by sorry
