-- Prove2me | Theorems.hex_fc.hex_ce.Thm_Formalism_MainNotions_G_GramWindowAlt_eps_num
-- name    : Formalism.MainNotions.G.GramWindowAlt.eps_num
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:06:44.732391+00:00
-- url     : https://prove2.me/theorems/fccef78d-ae5b-5447-a80d-4f28aeead5ce
-- title:
--   Gram Window Alt: eps num
-- statement:
--   The Gram Window Alt construction uses the eps num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/FirstCoefficientLeDiv.lean#L162-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/FirstCoefficientLeDiv.lean#L162-L188

import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Theorems.hex_b9.hex_a5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_eps_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.GramWindowAlt.eps_num (Y D1 κ q h x0l fl E : ℝ) (hY : 1 ≤ Y) (hκ : 0 < κ) (hD : κ ≤ D1) (hq0 : 0 ≤ q) (hq : q ≤ 1 / (2 * Y))
    (hh0 : 0 ≤ h) (hh : h ≤ κ) (hx : x0l ≤ κ) (hfl : fl ≤ D1) (hE : Y * D1 ≤ E) :
    q + (x0l + fl + q * h) / E ≤ 5 / Y := by sorry
