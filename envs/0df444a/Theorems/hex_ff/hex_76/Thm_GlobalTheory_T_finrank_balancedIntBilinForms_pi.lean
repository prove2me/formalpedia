-- Prove2me | Theorems.hex_ff.hex_76.Thm_GlobalTheory_T_finrank_balancedIntBilinForms_pi
-- name    : GlobalTheory.T.finrank_balancedIntBilinForms_pi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:09:10.945489+00:00
-- url     : https://prove2.me/theorems/ff76b545-46fb-5021-98a2-3628ec6d45c9
-- title:
--   T: finrank balanced Int Bilin Forms pi
-- statement:
--   The T construction uses the finrank balanced Int Bilin Forms pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedIntBilinFormsPiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedIntBilinFormsPiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsPi
import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_6b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsPiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_balancedIntBilinForms_pi : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (J : Type) [Fintype J] [DecidableEq J], Module.finrank ℤ (GlobalTheory.BalRank.balBil H.bar (J → 𝓞 E)) = Module.finrank ℚ E * Fintype.card J * Fintype.card J := by sorry
