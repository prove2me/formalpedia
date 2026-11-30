-- Prove2me | Theorems.hex_e0.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_modulus_pos_of_third_hypothesis
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.modulus_pos_of_third_hypothesis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:27:15.65506+00:00
-- url     : https://prove2.me/theorems/e06bb493-da50-5af8-acf3-db040e2ba8a1
-- title:
--   Etale Weight Gaps: modulus pos of third hypothesis
-- statement:
--   The Etale Weight Gaps construction uses the modulus pos of third hypothesis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L191-L196

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.modulus_pos_of_third_hypothesis {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR Bx : ℝ} {wL : WeightFamilies.Wt D j} {T : ℕ}
    (h : H3 large₂ H C2 A2 CR Bx wL T) : (0 : ℝ) < qq D := by sorry
