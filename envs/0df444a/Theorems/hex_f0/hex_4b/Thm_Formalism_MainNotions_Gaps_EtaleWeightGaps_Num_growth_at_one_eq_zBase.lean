-- Prove2me | Theorems.hex_f0.hex_4b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_growth_at_one_eq_zBase
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.growth_at_one_eq_zBase
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:45:09.982588+00:00
-- url     : https://prove2.me/theorems/f04b5275-b41f-52e0-aea9-46e6f693ccdb
-- title:
--   Num: growth at one eq z Base
-- statement:
--   The Num construction uses the growth at one eq z Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/NonvanishingSectionCondition.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/NonvanishingSectionCondition.lean#L145-L147

import Definitions.hex_e1.hex_ce.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_DiscriminantPowEightLeSqrt
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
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
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.growth_at_one_eq_zBase : WeightFamilies.PPv D L 1 1 = zBase L := by sorry
