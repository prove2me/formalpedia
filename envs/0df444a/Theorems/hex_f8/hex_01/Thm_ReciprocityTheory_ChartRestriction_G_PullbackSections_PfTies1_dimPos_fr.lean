-- Prove2me | Theorems.hex_f8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTies1_dimPos_fr
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTies1.dimPos_fr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:30:26.817935+00:00
-- url     : https://prove2.me/theorems/f8019c57-b373-5d9e-8ba2-9f8bcecc5961
-- title:
--   Pf Ties1: dim Pos fr
-- statement:
--   The Pf Ties1 construction uses the dim Pos fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/SumSingleEmbeddingExtendLe.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/SumSingleEmbeddingExtendLe.lean#L78-L85

import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTies1
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTies1.dimPos_fr (D : D7) : 1 ≤ D.R.f ∧ 1 ≤ D.R.r := by sorry
