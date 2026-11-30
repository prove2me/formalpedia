-- Prove2me | Theorems.hex_e9.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_RootsP_root_one
-- name    : Formalism.L2.FormalSeriesBounds.RootsP.root_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:21:27.006859+00:00
-- url     : https://prove2.me/theorems/e99ac670-09f1-54f0-8a4d-0b93b6a39e66
-- title:
--   Roots P: root one
-- statement:
--   The Roots P construction uses the root one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MmMulSeries.lean#L80-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MmMulSeries.lean#L80-L140

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_2a.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RootsP
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RootsP.root_one {ζ : C} (hζ : ζ ^ V.l = 1) : V.MM (ζ - 1) := by sorry
