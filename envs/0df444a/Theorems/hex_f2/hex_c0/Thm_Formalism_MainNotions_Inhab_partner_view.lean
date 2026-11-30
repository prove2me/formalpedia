-- Prove2me | Theorems.hex_f2.hex_c0.Thm_Formalism_MainNotions_Inhab_partner_view
-- name    : Formalism.MainNotions.Inhab.partner_view
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:18:22.490141+00:00
-- url     : https://prove2.me/theorems/f2c099b6-57a3-4a31-a1ef-aec71bb2211e
-- title:
--   Inhab: partner view
-- statement:
--   The Inhab construction uses the partner view property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L29-L29

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ)

theorem Formalism.MainNotions.Inhab.partner_view (p : ℕ) (t : G.HH D) (e : ℕ) : G.partner D p t e = GC.partner (viewD D) p t e := by sorry
