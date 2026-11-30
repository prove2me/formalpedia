-- Prove2me | Theorems.hex_ee.hex_af.Thm_UpperTheory_Top_pairRows
-- name    : UpperTheory.Top.pairRows
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:17:24.384139+00:00
-- url     : https://prove2.me/theorems/eeafc89f-aaf9-52c5-90f8-f0e7ff9b183a
-- title:
--   Top: pair Rows
-- statement:
--   The Top construction uses the pair Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/PairRows.lean#L334-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/PairRows.lean#L334-L387

import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
import Definitions.hex_d1.hex_01.Def_Development_AutomorphicArithmetic_CharacterBoxes_EventuallyRankLeRpowOfLtOneDivFiftytwo
import Definitions.hex_3e.hex_d9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_IndUnique
import Definitions.hex_a2.hex_6e.Def_Development_AutomorphicArithmetic_MeanSquareBounds_TwistPrim
import Definitions.hex_28.hex_94.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top

theorem UpperTheory.Top.pairRows :
    ∀ eps C0 : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks) (H : Host R) (M : ℕ) (Y : ℝ), s.eps = eps → x0 ≤ s.x →
      RankVal s R → HostConst s C0 H → 0 < M → PairWin s Y → PairGood M eps Y s.x H.q H.d →
      PairRow Y eps H ∧ QDq s.x eps 4 H.q H.d ∧ Boxq Y eps H.q H.d ∧ (4 * R.t * R.r + 1 < H.q ∧ 4 * R.t * R.r + 1 < H.d) := by sorry
