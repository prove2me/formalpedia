-- Prove2me | Theorems.hex_e1.hex_31.Thm_GlobalTheory_HeightCounting_Up_ListModel_listPin_iff_of_untwisted
-- name    : GlobalTheory.HeightCounting.Up.ListModel.listPin_iff_of_untwisted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:21:41.879031+00:00
-- url     : https://prove2.me/theorems/e1316bbb-91e3-529e-9dae-6dcaac6e5a0d
-- title:
--   List Model: list Pin iff of untwisted
-- statement:
--   The List Model construction uses the list Pin iff of untwisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyGrid.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyGrid.lean#L48-L50

import Mathlib
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Definitions.hex_4b.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyGrid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.ListModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem GlobalTheory.HeightCounting.Up.ListModel.listPin_iff_of_untwisted {D : D7} {I : Type} (Lc : LevCh D I) (CF b : ℝ) (h : ∀ i, ¬ D.ntw.NonzeroIndexPlace i) :
    ListPin D Lc CF b ↔ ∃ G : GridData Lc ⟨1, CF, b⟩, FieldHas G (embLL0 D) := by sorry
