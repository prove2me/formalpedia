-- Prove2me | Theorems.hex_fd.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ratBasis_apply_ca260be5feeb
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ratBasis_apply_ca260be5feeb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T03:24:21.7868+00:00
-- url     : https://prove2.me/theorems/fdec5107-a56a-52ec-9984-f9ebbaaeff39
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close rat Basis apply ca260be5feeb: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close rat Basis apply ca260be5
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close rat Basis apply ca260be5feeb construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close rat Basis apply ca260be5feeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/SectionInjectivityHypothesesProjectiveLine.lean#L740-L741
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/SectionInjectivityHypothesesProjectiveLine.lean#L740-L741

import Mathlib
import Definitions.hex_9a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Points
import Definitions.hex_19.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Slopes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ mCoordIdeal chartLat chartLatNm secM mcPts IsArithVar)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open AddBlockData
open NumberField Matrix TensorProduct ComplexAt
open scoped ComplexOrder

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ratBasis_apply_ca260be5feeb (m : Fin 1) : ratBasis m = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«ratBasis_apply» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ratBasis_apply_ca260be5feeb
