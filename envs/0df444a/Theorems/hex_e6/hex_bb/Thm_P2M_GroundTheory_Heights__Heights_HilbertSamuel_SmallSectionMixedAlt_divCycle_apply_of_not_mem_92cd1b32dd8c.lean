-- Prove2me | Theorems.hex_e6.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_apply_of_not_mem_92cd1b32dd8c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_apply_of_not_mem_92cd1b32dd8c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:19:07.047795+00:00
-- url     : https://prove2.me/theorems/e6bb02fd-0a56-531b-9691-24442faea5f6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle apply of not mem 92cd1b32dd8c: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle apply of not mem 92cd1b32dd8c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle apply of not mem 92cd1b32dd8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L181-L185

import Mathlib
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_apply_of_not_mem_92cd1b32dd8c {P W : Ideal (MRing ι)} {s : MRing ι} (h : W ∉ divSupp P s) :
    divCycle P s W = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionMixedAlt».«divCycle_apply_of_not_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_apply_of_not_mem_92cd1b32dd8c
