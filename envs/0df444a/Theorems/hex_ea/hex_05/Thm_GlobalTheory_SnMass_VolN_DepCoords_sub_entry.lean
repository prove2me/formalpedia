-- Prove2me | Theorems.hex_ea.hex_05.Thm_GlobalTheory_SnMass_VolN_DepCoords_sub_entry
-- name    : GlobalTheory.SnMass.VolN.DepCoords.sub_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:00:48.227127+00:00
-- url     : https://prove2.me/theorems/ea05688e-0587-595a-9e41-48aaf0ef653b
-- title:
--   Dep Coords: sub entry
-- statement:
--   The Dep Coords construction uses the sub entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L139-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L139-L153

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

theorem GlobalTheory.SnMass.VolN.DepCoords.sub_entry {x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hx : x ∈ UH (Hpk k r))
    (i j : Fin (2 * r + k + 1)) :
    star ((x - 1) (mir k r j) i) * sg k r j + sg k r i * (x - 1) (mir k r i) j +
      ∑ l, star ((x - 1) (mir k r l) i) * sg k r l * (x - 1) l j = 0 := by sorry
