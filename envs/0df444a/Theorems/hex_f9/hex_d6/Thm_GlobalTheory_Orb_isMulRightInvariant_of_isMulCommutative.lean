-- Prove2me | Theorems.hex_f9.hex_d6.Thm_GlobalTheory_Orb_isMulRightInvariant_of_isMulCommutative
-- name    : GlobalTheory.Orb.isMulRightInvariant_of_isMulCommutative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:36:40.191409+00:00
-- url     : https://prove2.me/theorems/f9d638d1-d7f7-53df-93c1-a948b46bdaa9
-- title:
--   Orb: is Mul Right Invariant of is Mul Commutative
-- statement:
--   The Orb construction uses the is Mul Right Invariant of is Mul Commutative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientIntegralEqZeroOfNormalisedCosetIntegrals.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientIntegralEqZeroOfNormalisedCosetIntegrals.lean#L11-L16

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_a6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegrals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Orb

theorem GlobalTheory.Orb.isMulRightInvariant_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] : μ.IsMulRightInvariant := by sorry
