-- Prove2me | Theorems.hex_f6.hex_34.Thm_Formalism_L2_DIV_NumDatum_two_le_ordP
-- name    : Formalism.L2.DIV.NumDatum.two_le_ordP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:13:58.476838+00:00
-- url     : https://prove2.me/theorems/f6341301-d636-5381-9a45-e576862fcbbf
-- title:
--   Num Datum: two le ord P
-- statement:
--   The Num Datum construction uses the two le ord P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L219-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L219-L230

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)

theorem Formalism.L2.DIV.NumDatum.two_le_ordP {p : ℕ} (hc : N.cls p = PrimeClass.inertClass ∨ N.cls p = PrimeClass.signal)
    (h : ¬ (N.cls p = PrimeClass.inertClass ∧ N.hP p = 0)) : 2 ≤ N.ordP p := by sorry
