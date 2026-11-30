-- Prove2me | Theorems.hex_e1.hex_ba.Thm_Formalism_DivisionValues_place_log_sum_vw_nat_nonneg
-- name    : Formalism.DivisionValues.place_log_sum.vw_nat_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:23:29.71481+00:00
-- url     : https://prove2.me/theorems/e1babb0a-a42d-4b37-bad3-c17393308361
-- title:
--   place log sum: vw nat nonneg
-- statement:
--   The place log sum construction uses the vw nat nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/WeightedPlaceLogSum.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/WeightedPlaceLogSum.lean#L63-L68

import Mathlib
import Definitions.hex_19.hex_9a.Def_Formalism_QuotientMetricDivisors_ScalarLiftLowerBoundRows
import Definitions.hex_13.hex_c6.Def_Formalism_LogFactorialBounds_LogFactorialProofs_PrimeSum
import Definitions.hex_ec.hex_c3.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_LogProductFormula
import Definitions.hex_67.hex_5c.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_WeightedPlaceLogSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.DivisionValues.place_log_sum

theorem Formalism.DivisionValues.place_log_sum.vw_nat_nonneg {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    0 ≤ vw w (n : K) := by sorry
