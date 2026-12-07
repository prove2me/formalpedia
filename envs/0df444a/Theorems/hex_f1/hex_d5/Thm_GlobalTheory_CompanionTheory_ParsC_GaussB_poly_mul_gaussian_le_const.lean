-- Prove2me | Theorems.hex_f1.hex_d5.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_poly_mul_gaussian_le_const
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.poly_mul_gaussian_le_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:21.392083+00:00
-- url     : https://prove2.me/theorems/f1d5eaa4-5a0d-57a3-970f-cc33437751df
-- title:
--   Gauss B: poly mul gaussian le const
-- statement:
--   The Gauss B construction uses the poly mul gaussian le const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L13-L48

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.poly_mul_gaussian_le_const (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ 3 * ((1 + t ^ 2) * Real.exp (-Real.pi * t ^ 2)) ≤ 216 := by sorry
