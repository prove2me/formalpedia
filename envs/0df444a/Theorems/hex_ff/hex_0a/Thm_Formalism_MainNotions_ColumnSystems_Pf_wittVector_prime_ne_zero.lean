-- Prove2me | Theorems.hex_ff.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_wittVector_prime_ne_zero
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wittVector_prime_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:17:43.352065+00:00
-- url     : https://prove2.me/theorems/ff0aa1e8-0429-5c46-b3e3-9bd58d9c0b08
-- title:
--   Pf: witt Vector prime ne zero
-- statement:
--   The Pf construction uses the witt Vector prime ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WittPNe.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WittPNe.lean#L10-L14

import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_14.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WittPNe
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
open Formalism.MainNotions.G Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.ColumnSystems.Pf.wittVector_prime_ne_zero (p n' : ℕ) [Fact p.Prime] : ((p : ℕ) : WF p n') ≠ 0 := by sorry
