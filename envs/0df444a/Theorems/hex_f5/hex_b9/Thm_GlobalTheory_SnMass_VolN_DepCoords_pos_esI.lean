-- Prove2me | Theorems.hex_f5.hex_b9.Thm_GlobalTheory_SnMass_VolN_DepCoords_pos_esI
-- name    : GlobalTheory.SnMass.VolN.DepCoords.pos_esI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:11:26.315983+00:00
-- url     : https://prove2.me/theorems/f5b98b7d-9bfc-5373-814f-528f2ef2d45a
-- title:
--   Dep Coords: pos es I
-- statement:
--   The Dep Coords construction uses the pos es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L165-L169

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}

theorem GlobalTheory.SnMass.VolN.DepCoords.pos_esI (a : Fin r) : pos k r (esI k r a) = 2 * r - a.val := by sorry
