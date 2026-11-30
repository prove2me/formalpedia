-- Prove2me | Theorems.hex_fb.hex_aa.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kummer_muMap_equiv
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Kummer.muMap_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:53:00.966986+00:00
-- url     : https://prove2.me/theorems/fbaa0b87-28fa-55b8-bdde-b3ca5d85ef8f
-- title:
--   Kummer: mu Map equiv
-- statement:
--   The Kummer construction uses the mu Map equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/KummerA.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/KummerA.lean#L108-L116

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_54.hex_52.Def_ReciprocityTheory_GroupCohomology_LowLES
import Definitions.hex_65.hex_ba.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KummerA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.Kummer
open _root_.Neutral.B1
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ) [NeZero n]
variable {p n}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Kummer.muMap_equiv (ζ : (PadicAlgCl p)ˣ) (hζ : ζ ^ n = 1) (g : GK p K) (k : ZMod n) :
    muMap ζ hζ (muRep p K n g k) = kbarRep p K g (muMap ζ hζ k) := by sorry
