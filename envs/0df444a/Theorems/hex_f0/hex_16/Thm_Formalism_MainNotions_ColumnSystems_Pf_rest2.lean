-- Prove2me | Theorems.hex_f0.hex_16.Thm_Formalism_MainNotions_ColumnSystems_Pf_rest2
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rest2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:51:55.731879+00:00
-- url     : https://prove2.me/theorems/f0169b29-c1bc-583e-bf22-81d784632c8f
-- title:
--   Pf: rest2
-- statement:
--   The Pf construction uses the rest2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KapCore.lean#L97-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KapCore.lean#L97-L124

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_d0.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KapCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.rest2 (D : Formalism.BasicNotions.D7) : FamilyFourthBound D := by sorry
