-- Prove2me | Theorems.hex_f3.hex_9f.Thm_GlobalTheory_CompanionTheory_AdelicHeis_temperate_exp_I
-- name    : GlobalTheory.CompanionTheory.AdelicHeis.temperate_exp_I
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:59:06.939819+00:00
-- url     : https://prove2.me/theorems/f39fb0b0-4f0c-4cfa-b5fd-17fbb6ff6ecb
-- title:
--   Adelic Heis: temperate exp I
-- statement:
--   The Adelic Heis construction uses the temperate exp I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L25-L30

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis
open Complex

theorem GlobalTheory.CompanionTheory.AdelicHeis.temperate_exp_I : (fun t : ℝ => exp (I * t)).HasTemperateGrowth := by sorry
