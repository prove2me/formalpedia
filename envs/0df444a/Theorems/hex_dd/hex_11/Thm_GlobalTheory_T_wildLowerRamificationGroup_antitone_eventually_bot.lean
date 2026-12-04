-- Prove2me | Theorems.hex_dd.hex_11.Thm_GlobalTheory_T_wildLowerRamificationGroup_antitone_eventually_bot
-- name    : GlobalTheory.T.wildLowerRamificationGroup_antitone_eventually_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:50:23.254595+00:00
-- url     : https://prove2.me/theorems/dd11d480-f1cd-567a-a693-775572ce2f61
-- title:
--   T: wild Lower Ramification Group antitone eventually bot
-- statement:
--   The T construction uses the wild Lower Ramification Group antitone eventually bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildLowerRamificationGroupAntitoneEventuallyBotStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildLowerRamificationGroupAntitoneEventuallyBotStatement.lean#L6-L7

import Mathlib
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildLowerRamificationGroupAntitoneEventuallyBot
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildLowerRamificationGroupAntitoneEventuallyBotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wildLowerRamificationGroup_antitone_eventually_bot : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L], Antitone (wild K L) ∧ ∃ m, wild K L m = ⊥ := by sorry
