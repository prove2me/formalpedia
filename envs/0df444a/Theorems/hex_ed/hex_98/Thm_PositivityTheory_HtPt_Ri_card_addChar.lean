-- Prove2me | Theorems.hex_ed.hex_98.Thm_PositivityTheory_HtPt_Ri_card_addChar
-- name    : PositivityTheory.HtPt.Ri.card_addChar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:52:47.136182+00:00
-- url     : https://prove2.me/theorems/ed98a3b5-d4ac-4211-a2b3-6bdf06cb4b97
-- title:
--   Ri: card add Char
-- statement:
--   The Ri construction uses the card add Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RiEasy.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RiEasy.lean#L60-L67

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_48.hex_40.Def_ReciprocityTheory_DualLattices_ImportsAlt
import Definitions.hex_15.hex_d1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiEasy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri

theorem PositivityTheory.HtPt.Ri.card_addChar (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (N : Type)
    [AddCommGroup N] [Fintype N] : Nat.card (AddChar N C) = Fintype.card N := by sorry
