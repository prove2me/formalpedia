-- Prove2me | Theorems.hex_ea.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChart_of_reg_7b901c0235bf
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChart_of_reg_7b901c0235bf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:05:52.13713+00:00
-- url     : https://prove2.me/theorems/ea39d382-e04c-5e58-885f-9661b7c9f9d5
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart of reg 7b901c0235bf: P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart of reg 7b901c0235bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart of reg 7b901c0235bf construction uses the P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart of reg 7b901c0235bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StNbarLeviChartReg.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StNbarLeviChartReg.lean#L37-L39

import Mathlib
import Definitions.hex_d3.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartFam
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChart_of_reg_7b901c0235bf (h : NbarLeviChartReg.Statement) : LowerBoundFree.NbarLeviChart.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«NbarLeviChart».«of_reg» := P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChart_of_reg_7b901c0235bf
