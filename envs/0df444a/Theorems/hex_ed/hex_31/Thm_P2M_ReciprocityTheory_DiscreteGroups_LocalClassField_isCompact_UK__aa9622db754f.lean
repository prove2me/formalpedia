-- Prove2me | Theorems.hex_ed.hex_31.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_isCompact_UK__aa9622db754f
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_isCompact_UK__aa9622db754f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:18:06.601343+00:00
-- url     : https://prove2.me/theorems/ed310461-59f1-4d52-affc-a931fa5dc188
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field is Compact UK  aa9622db754f: P2 M Reciprocity Theory Discrete Groups Local Class Field is Compact UK  aa9622db754f
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field is Compact UK  aa9622db754f construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field is Compact UK  aa9622db754f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpenB.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpenB.lean#L27-L30

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_isCompact_UK__aa9622db754f (hK : FiniteDimensional ℚ_[p] K) : IsCompact (UK p K : Set Kˣ) := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«isCompact_UK'» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_isCompact_UK__aa9622db754f
