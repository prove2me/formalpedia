-- Prove2me | Theorems.hex_fe.hex_5d.Thm_GlobalTheory_CompanionTheory_ThetaBound_pow_mul_exp_le
-- name    : GlobalTheory.CompanionTheory.ThetaBound.pow_mul_exp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:12.637028+00:00
-- url     : https://prove2.me/theorems/fe5d5ebf-666a-5ad3-8f8d-42b326d667e7
-- title:
--   Theta Bound: pow mul exp le
-- statement:
--   The Theta Bound construction uses the pow mul exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L94-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L94-L123

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound

theorem GlobalTheory.CompanionTheory.ThetaBound.pow_mul_exp_le {ν : ℕ} (hν : ν ≤ 1) {y : ℝ} (hy : 0 < y) {m : ℝ} (hm : 0 ≤ m) (hm2 : 1 ≤ m ^ 2) :
    m ^ ν * Real.exp (-(2 * π * m ^ 2 * y)) ≤
      y ^ (-(ν : ℝ) / 2) * Real.exp (-(π * y) * m ^ 2) := by sorry
