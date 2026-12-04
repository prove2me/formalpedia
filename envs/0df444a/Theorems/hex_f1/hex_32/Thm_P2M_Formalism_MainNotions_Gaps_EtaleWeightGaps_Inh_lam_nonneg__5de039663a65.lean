-- Prove2me | Theorems.hex_f1.hex_32.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_lam_nonneg__5de039663a65
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_lam_nonneg__5de039663a65
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:48:48.069167+00:00
-- url     : https://prove2.me/theorems/f13266c6-bc6c-56fa-9e4d-7c6de00fde01
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh lam nonneg  5de039663a65: P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh lam nonneg  5de039663a65
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh lam nonneg  5de039663a65 construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps Inh lam nonneg  5de039663a65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L692-L696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L692-L696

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

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_lam_nonneg__5de039663a65 (D : D7) : 0 ≤ lamStar D + 2 * Real.log D.host.pde := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«Inh».«lam_nonneg'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_lam_nonneg__5de039663a65
