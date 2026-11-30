-- Prove2me | Theorems.hex_de.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_CharacteristicFromRanks_alt_step
-- name    : Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks.alt_step
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:12:51.429186+00:00
-- url     : https://prove2.me/theorems/de4ee72d-a6b3-447d-9c15-c3f753186172
-- title:
--   Characteristic From Ranks: alt step
-- statement:
--   The Characteristic From Ranks construction uses the alt step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CharacteristicFromRanks.lean#L155-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CharacteristicFromRanks.lean#L155-L166

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_CharacterGerms_Interface
import Definitions.hex_96.hex_2d.Def_Formalism_LocalToGlobal_CharacterGerms_ExistsStrictMonoMinor
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_CharacteristicFromRanks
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
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks.alt_step {d : ℕ} [NeZero d] (big : Fin 2 → ZMod d → Prop)
    (big_compl : ∀ g a, big (1 - g) a ↔ ¬ big g a)
    (hA : Even d ∧ ∀ a : ZMod d, (big 0 a ↔ Even a.val)) (g : Fin 2) :
    ∀ b, big g (b + 1) ↔ ¬ big g b := by sorry
