-- Prove2me | Theorems.hex_e9.hex_52.Thm_CompanionTheory_Zuck_n1_eZ_eq_card_finset
-- name    : CompanionTheory.Zuck.n1_eZ_eq_card_finset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:15:45.936351+00:00
-- url     : https://prove2.me/theorems/e952398c-525a-590e-8274-0685a439e959
-- title:
--   Zuck: n1 e Z eq card finset
-- statement:
--   The Zuck construction uses the n1 e Z eq card finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/Bridge.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/Bridge.lean#L24-L28

import Definitions.hex_5e.hex_05.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ShiftApply
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_7f.hex_34.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData

theorem CompanionTheory.Zuck.n1_eZ_eq_card_finset {n : ℕ} (I : Finset (Fin n)) : n1 (eZ I) = I.card := by sorry
