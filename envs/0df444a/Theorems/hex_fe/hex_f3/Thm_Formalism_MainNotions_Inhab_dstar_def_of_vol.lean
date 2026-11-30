-- Prove2me | Theorems.hex_fe.hex_f3.Thm_Formalism_MainNotions_Inhab_dstar_def_of_vol
-- name    : Formalism.MainNotions.Inhab.dstar_def_of_vol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:12:17.697974+00:00
-- url     : https://prove2.me/theorems/fef3b928-2553-4c45-a8c2-b84ea6f6edda
-- title:
--   Inhab: dstar def of vol
-- statement:
--   The Inhab construction uses the dstar def of vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L147-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L147-L155

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset

theorem Formalism.MainNotions.Inhab.dstar_def_of_vol (D : D7)
    (h : letI := D.host.cmStar; D.vol (D.sp.Y 0) = volFor D.R D.host.g D.dsig D.what₂.Dstar) :
    D.what₂.Dstar = DstarD D := by sorry
