-- Prove2me | Theorems.hex_e3.hex_df.Thm_Formalism_MainNotions_ColumnSystems_Pf_first_coefficient_facts
-- name    : Formalism.MainNotions.ColumnSystems.Pf.first_coefficient_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:11:21.847151+00:00
-- url     : https://prove2.me/theorems/e3df04da-9e3a-4b09-8b24-57e467250fe0
-- title:
--   Pf: first coefficient facts
-- statement:
--   The Pf construction uses the first coefficient facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L202-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L202-L243

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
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
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.first_coefficient_facts (h : Std C0 Cde CE1 CE2 1 X) (j : Fin (numSeg X.TT)) :
    (1 : ℝ) ≤ ((X.p ^ segG X.TT j : ℕ) : ℝ) ∧ ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.Q ∧
    (X.a : ℝ) - X.E0 C0 CE1 CE2 < ((X.p ^ segG X.TT j : ℕ) : ℝ) * (((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) + 1) ∧
    (X.a : ℝ) / (2 * X.Q) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by sorry
