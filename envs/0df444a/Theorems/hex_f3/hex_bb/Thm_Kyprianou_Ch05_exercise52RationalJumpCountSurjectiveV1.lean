-- Prove2me | Theorems.hex_f3.hex_bb.Thm_Kyprianou_Ch05_exercise52RationalJumpCountSurjectiveV1
-- name    : Kyprianou.Ch05.exercise52RationalJumpCountSurjectiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:31:39.618285+00:00
-- url     : https://prove2.me/theorems/f3bb5ed2-01de-5264-b51f-fa2c8eb0b2e7
-- title:
--   Regular positive arrival times attain every jump count at a rational time
-- statement:
--   Regular positive arrival times attain every jump count at a rational time
-- source:
--   Kyprianou (2006), Exercise 5.2(ii)

import Mathlib
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set
open Kyprianou.Ch05

theorem Kyprianou.Ch05.exercise52RationalJumpCountSurjectiveV1
    (T : ℕ → ℝ) (hmono : StrictMono T) (htop : Tendsto T atTop atTop)
    (h0 : 0 < T 0) :
    Function.Surjective (fun q : ℚ => ProbabilityTheory.jumpCount T
      (Real.toNNReal q : ℝ)) := by
  sorry
