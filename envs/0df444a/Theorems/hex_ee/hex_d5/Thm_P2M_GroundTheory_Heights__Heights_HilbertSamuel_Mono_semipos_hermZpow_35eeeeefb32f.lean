-- Prove2me | Theorems.hex_ee.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_hermZpow_35eeeeefb32f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_hermZpow_35eeeeefb32f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:15.237593+00:00
-- url     : https://prove2.me/theorems/eed59a4f-1474-5afe-bd23-e217a0057193
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono semipos herm Zpow 35eeeeefb32f: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono semipos herm Zpow 35eeeeefb32f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono semipos herm Zpow 35eeeeefb32f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono semipos herm Zpow 35eeeeefb32f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L180-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L180-L194

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_hermZpow_35eeeeefb32f {P0 P : Ideal (MRing ι)} {M : HermLine ι} (h : IsSemipositiveRel P0 P M) (a : ℕ) :
    IsSemipositiveRel P0 P (Inter.hermZpow M a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«semipos_hermZpow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_hermZpow_35eeeeefb32f
