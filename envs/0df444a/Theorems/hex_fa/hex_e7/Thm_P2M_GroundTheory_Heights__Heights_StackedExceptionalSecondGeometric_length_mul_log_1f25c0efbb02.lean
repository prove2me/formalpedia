-- Prove2me | Theorems.hex_fa.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_length_mul_log_1f25c0efbb02
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_length_mul_log_1f25c0efbb02
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:53.927643+00:00
-- url     : https://prove2.me/theorems/fae7e74e-471e-541b-8770-3a34bf28261d
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric length mul log 1f25c0efbb02: P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric length mul log 1f25c0efbb
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric length mul log 1f25c0efbb02 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric length mul log 1f25c0efbb02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L69-L79

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_length_mul_log_1f25c0efbb02 [Finite k] :
    ((Module.length ℤ k).toNat : ℝ) * Real.log (ringChar k) = Real.log (Nat.card k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalSecondGeometric».«length_mul_log» := P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_length_mul_log_1f25c0efbb02
