-- Prove2me | Theorems.hex_f8.hex_9e.Thm_Formalism_L2_DIV_NumDatum_sum_orbit_total
-- name    : Formalism.L2.DIV.NumDatum.sum_orbit_total
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:52:39.274073+00:00
-- url     : https://prove2.me/theorems/f89ed45d-9a8a-5164-a3f8-8c11baa6fe39
-- title:
--   Num Datum: sum orbit total
-- statement:
--   The Num Datum construction uses the sum orbit total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L208-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean#L208-L212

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

theorem Formalism.L2.DIV.NumDatum.sum_orbit_total (p : ℕ) (g : RPl N.R → ℝ) :
    ∑ z, ∑ s : ZMod (N.ordP p), g (N.pos p z s.val) = (N.ordP p : ℝ) * ∑ z, g z := by sorry
