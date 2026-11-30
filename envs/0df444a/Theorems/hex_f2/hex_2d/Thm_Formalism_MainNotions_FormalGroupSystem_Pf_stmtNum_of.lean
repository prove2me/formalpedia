-- Prove2me | Theorems.hex_f2.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_stmtNum_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.stmtNum_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:55:23.72905+00:00
-- url     : https://prove2.me/theorems/f22d98aa-f4c9-5038-a7f6-5ef446b36b7e
-- title:
--   Pf: stmt Num of
-- statement:
--   The Pf construction uses the stmt Num of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StmtNumEOf.lean#L239-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StmtNumEOf.lean#L239-L242

import Definitions.hex_d3.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSummableMin
import Definitions.hex_36.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumEOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.stmtNum_of (C₀ : ℝ) (h : nc_Need C₀) (D : Formalism.BasicNotions.D7) (L : SizeData₂ D) (X : Formalism.MainNotions.G.Inst D L)
    (Y : Formalism.MainNotions.G.LatInst D) : Formalism.MainNotions.FormalGroupSystem.NumericalComparison D L X Y := by sorry
