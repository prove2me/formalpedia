-- Prove2me | Theorems.hex_e3.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_le_lay_add_one
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.le_lay_add_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:28.711168+00:00
-- url     : https://prove2.me/theorems/e3cf50af-ed56-516a-b4d3-b842848fce7c
-- title:
--   Layer Cake: le lay add one
-- statement:
--   The Layer Cake construction uses the le lay add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L41-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L41-L60

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.le_lay_add_one (x : ℝ≥0∞) : x ≤ lay x + 1 := by sorry
