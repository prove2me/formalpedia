-- Prove2me | Theorems.hex_ea.hex_f3.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_pN_nonneg__d2053bbc4fb2
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_pN_nonneg__d2053bbc4fb2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:12.107856+00:00
-- url     : https://prove2.me/theorems/eaf3f367-4257-58e9-8701-95c8e151a96b
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh p N nonneg  d2053bbc4fb2: P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh p N nonneg  d2053bbc4fb2
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh p N nonneg  d2053bbc4fb2 construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh p N nonneg  d2053bbc4fb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L738-L741
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L738-L741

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

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_pN_nonneg__d2053bbc4fb2 (large₂ : SizeData₂ D) {j : ℕ} (wL : WeightFamilies.Wt D j) : 0 ≤ PN D large₂ * wL.size := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«Inh».«pN_nonneg'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_pN_nonneg__d2053bbc4fb2
