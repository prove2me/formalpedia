-- Prove2me | Theorems.hex_e6.hex_fa.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sW_sizes__9f314b42d667
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sW_sizes__9f314b42d667
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:22.123739+00:00
-- url     : https://prove2.me/theorems/e6fa3824-9ad0-523b-b2f2-0b3483253176
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh s W sizes  9f314b42d667: P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh s W sizes  9f314b42d667
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh s W sizes  9f314b42d667 construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh s W sizes  9f314b42d667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L726-L736
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L726-L736

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sW_sizes__9f314b42d667 {j : ℕ} (w : WeightFamilies.Wt D j) :
    0 ≤ (DF w : ℝ) * Real.log (qq D) ∧ (DF w : ℝ) / 2 * Real.log (qq D) ≤ (DF w : ℝ) * Real.log (qq D) ∧
      (DF w : ℝ) * Real.log (qq D) ≤ (lamStar D + 2 * Real.log D.host.pde) * w.size := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«Inh».«sW_sizes'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sW_sizes__9f314b42d667
