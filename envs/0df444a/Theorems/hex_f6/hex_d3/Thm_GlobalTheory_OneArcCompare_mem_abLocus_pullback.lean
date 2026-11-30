-- Prove2me | Theorems.hex_f6.hex_d3.Thm_GlobalTheory_OneArcCompare_mem_abLocus_pullback
-- name    : GlobalTheory.OneArcCompare.mem_abLocus_pullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:58.902249+00:00
-- url     : https://prove2.me/theorems/f6d38450-bd21-51d2-b1a1-2947a462cbd6
-- title:
--   One Arc Compare: mem ab Locus pullback
-- statement:
--   The One Arc Compare construction uses the mem ab Locus pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OpenImmersionCompStructureEqGeneric.lean#L50-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OpenImmersionCompStructureEqGeneric.lean#L50-L71

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_44.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FractionGeneratorsArcs
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.FractionGeneratorsArcs

theorem GlobalTheory.OneArcCompare.mem_abLocus_pullback {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G]
    (hG : IsSemiAbelian G) {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (h : IsPullback φ G'.hom G.hom f) (x : S') :
    f x ∈ abLocus G ↔ x ∈ abLocus G' := by sorry
