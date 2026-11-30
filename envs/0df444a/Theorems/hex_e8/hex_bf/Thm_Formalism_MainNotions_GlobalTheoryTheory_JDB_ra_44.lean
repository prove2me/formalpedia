-- Prove2me | Theorems.hex_e8.hex_bf.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_44
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_44
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:01:41.64018+00:00
-- url     : https://prove2.me/theorems/e8bfdb68-4e6a-58cc-a82e-54ccbe6774a7
-- title:
--   JDB: ra 44
-- statement:
--   The JDB construction uses the ra 44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L108-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L108-L129

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_44 {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : (44 : ℝ) ^ 4 ≤ L.sc.x) : 44 ≤ D.R.m := by sorry
