-- Prove2me | Theorems.hex_ee.hex_8a.Thm_GlobalTheory_RationalOfReal_rat_of_real
-- name    : GlobalTheory.RationalOfReal.rat_of_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:38.805776+00:00
-- url     : https://prove2.me/theorems/ee8a54ac-b4f3-517b-a69a-c5c2a2b4f435
-- title:
--   Rational Of Real: rat of real
-- statement:
--   The Rational Of Real construction uses the rat of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RatOfImEqZero.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RatOfImEqZero.lean#L56-L60

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_c0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RatOfImEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RationalOfReal
open IntermediateField

theorem GlobalTheory.RationalOfReal.rat_of_real (D : Formalism.BasicNotions.D7) (x : D.host.K)
    (hx : (D.host.φ₀ (x : D.host.E)).im = 0) : ∃ a : ℚ, x = (a : D.host.K) := by sorry
