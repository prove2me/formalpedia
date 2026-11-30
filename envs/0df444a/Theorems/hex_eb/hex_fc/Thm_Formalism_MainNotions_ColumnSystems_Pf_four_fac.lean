-- Prove2me | Theorems.hex_eb.hex_fc.Thm_Formalism_MainNotions_ColumnSystems_Pf_four_fac
-- name    : Formalism.MainNotions.ColumnSystems.Pf.four_fac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:11:32.063914+00:00
-- url     : https://prove2.me/theorems/ebfc5e9e-1eae-4ff7-90f5-99fd518fbe06
-- title:
--   Pf: four fac
-- statement:
--   The Pf construction uses the four fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L48-L60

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

theorem Formalism.MainNotions.ColumnSystems.Pf.four_fac {e1 e2 x z w : ℝ} (h1 : 0 ≤ e1) (h1' : e1 ≤ 1) (h2 : 0 ≤ e2) (h2' : e2 ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hz : 0 ≤ z) (hw : 1 - z ≤ w) : 1 - e1 - e2 - x - z ≤ (1 - e1) * (1 - e2) * (1 - x) * w := by sorry
