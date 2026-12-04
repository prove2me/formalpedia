-- Prove2me | Theorems.hex_db.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_r_pos
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.r_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:35:45.308355+00:00
-- url     : https://prove2.me/theorems/db9d10ca-0f31-5c6a-90cc-da885c2691c6
-- title:
--   Num: r pos
-- statement:
--   The Num construction uses the r pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L108-L111

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.r_pos (D : D7) : 0 < D.R.r := by sorry
