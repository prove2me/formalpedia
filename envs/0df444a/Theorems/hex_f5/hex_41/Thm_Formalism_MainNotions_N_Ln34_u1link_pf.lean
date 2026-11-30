-- Prove2me | Theorems.hex_f5.hex_41.Thm_Formalism_MainNotions_N_Ln34_u1link_pf
-- name    : Formalism.MainNotions.N.Ln34.u1link_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:31.080178+00:00
-- url     : https://prove2.me/theorems/f541b190-26d0-421d-9e16-b78330f0b9b4
-- title:
--   Ln34: u1link pf
-- statement:
--   The Ln34 construction uses the u1link pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U1linkPf.lean#L16-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U1linkPf.lean#L16-L67

import Definitions.hex_26.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftFrame
import Definitions.hex_47.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftRingMembership
import Definitions.hex_be.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftValuationPoints
import Definitions.hex_bf.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftFiltration
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_72.hex_39.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U1linkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.N.Ln34.u1link_pf : FirstFrameOfModels := by sorry
