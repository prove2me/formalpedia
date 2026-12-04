-- Prove2me | Theorems.hex_e0.hex_2d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sA_le
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sA_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:35:50.261444+00:00
-- url     : https://prove2.me/theorems/e02d9942-8ea0-57fd-ba4e-1fab76a80d34
-- title:
--   Num: s A le
-- statement:
--   The Num construction uses the s A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/BaseDegreeAtLiftIndex.lean#L16-L26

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sA_le (p l g : ℕ) : sA p l g ≤ p * ((l : ℝ) + p * g) := by sorry
