-- Prove2me | Theorems.hex_dd.hex_0a.Thm_Formalism_L2_NExpTied_uCard
-- name    : Formalism.L2.NExpTied.uCard
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:03.414081+00:00
-- url     : https://prove2.me/theorems/dd0a1396-9ef1-5d99-8bbb-d8a4d32e0924
-- title:
--   NExp Tied: u Card
-- statement:
--   The NExp Tied construction uses the u Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/UCardChoose.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/UCardChoose.lean#L90-L94

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_0c.hex_bd.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism Formalism.L2
open Formalism.BasicNotions NX

theorem Formalism.L2.NExpTied.uCard {D : D7} (T : NExpTied D) :
    Nat.card D.nexp.U = (D.host.g 0 * D.host.g 1) ^ (D.R.f * (D.R.r * (D.R.r - 1) / 2)) := by sorry
