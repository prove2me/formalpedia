-- Prove2me | Theorems.hex_fe.hex_2d.Thm_Formalism_L2_DIV_NumDatum_prime_of_mem_primeSupport
-- name    : Formalism.L2.DIV.NumDatum.prime_of_mem_primeSupport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:13:43.4792+00:00
-- url     : https://prove2.me/theorems/fe2d02f2-51e9-59b0-ba83-d326cefd6b7f
-- title:
--   Num Datum: prime of mem prime Support
-- statement:
--   The Num Datum construction uses the prime of mem prime Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L304-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L304-L311

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators

theorem Formalism.L2.DIV.NumDatum.prime_of_mem_primeSupport (N : NumDatum) {p : ℕ} (h : p ∈ N.suppP) : p.Prime := by sorry
