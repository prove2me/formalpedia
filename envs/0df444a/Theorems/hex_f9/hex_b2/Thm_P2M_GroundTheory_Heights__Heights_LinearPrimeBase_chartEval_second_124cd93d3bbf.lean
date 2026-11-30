-- Prove2me | Theorems.hex_f9.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_second_124cd93d3bbf
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_second_124cd93d3bbf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:18.892315+00:00
-- url     : https://prove2.me/theorems/f9b23f3d-47e8-5cdc-9588-ac8e5e6b541e
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval second 124cd93d3bbf: P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval second 124cd93d3bbf
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval second 124cd93d3bbf construction uses the P2 M Ground Theory Heights  Heights Linear Prime Base chart Eval second 124cd93d3bbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L39-L41

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_second_124cd93d3bbf (α : T → k) (M : T → Fin 1 → k) (a b : k) (t : T) :
    chartEval α M a b (graphSecond t) = M t 0 * b⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeBase».«chartEval_second» := P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_second_124cd93d3bbf
