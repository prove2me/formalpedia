-- Prove2me | Theorems.hex_f0.hex_76.Thm_GlobalTheory_SnMass_VolN_DepCoords_Hpk_apply
-- name    : GlobalTheory.SnMass.VolN.DepCoords.Hpk_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:11:22.670332+00:00
-- url     : https://prove2.me/theorems/f076791e-9af3-57bb-95ea-e23ba2bf60d0
-- title:
--   Dep Coords: Hpk apply
-- statement:
--   The Dep Coords construction uses the Hpk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L89-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L89-L111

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

theorem GlobalTheory.SnMass.VolN.DepCoords.Hpk_apply (i l : Fin (2 * r + k + 1)) :
    Hpk k r i l = if l = mir k r i then sg k r i else 0 := by sorry
