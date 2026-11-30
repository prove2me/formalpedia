-- Prove2me | Theorems.hex_f1.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_injective_4b3a97f758e9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_injective_4b3a97f758e9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:28:32.450941+00:00
-- url     : https://prove2.me/theorems/f1e4a148-ed33-4f9e-8a94-47782b38c9be
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal injective 4b3a97f758e9: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal injectiv
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal injective 4b3a97f758e9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal injective 4b3a97f758e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L29-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L29-L45

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
universe v
variable {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_injective_4b3a97f758e9 {W : Ideal R} (hW : W.IsPrime) (I : Ideal R) {f : R} (hf : f ∉ W) :
    Function.Injective (mulIdeal W I f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionOrderAtPoint».«mulIdeal_injective» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_injective_4b3a97f758e9
