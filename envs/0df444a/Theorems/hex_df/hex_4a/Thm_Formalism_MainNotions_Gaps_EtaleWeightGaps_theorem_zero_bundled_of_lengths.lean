-- Prove2me | Theorems.hex_df.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_bundled_of_lengths
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_bundled_of_lengths
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:24.714959+00:00
-- url     : https://prove2.me/theorems/df4ada3d-bfb4-5577-a946-f908060eb00c
-- title:
--   Etale Weight Gaps: theorem zero bundled of lengths
-- statement:
--   The Etale Weight Gaps construction uses the theorem zero bundled of lengths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroBundledOfLengths.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroBundledOfLengths.lean#L21-L22

import Definitions.hex_1f.hex_d5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocal
import Definitions.hex_a3.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalCOfLen
import Definitions.hex_a8.hex_60.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLengths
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_bundled_of_lengths (hLf : LiftAll D B P) (hLB : LenBaseAll D B P) (hLP : LenPoleLAll D B P) :
    Conclusion1Of2 (D := D) (B := B) (P := P) := by sorry
