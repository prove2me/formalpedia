-- Prove2me | Theorems.hex_e0.hex_6a.Thm_Kyprianou_Ch07_undefinedMeanEricksonLevyTrichotomyV2
-- name    : Kyprianou.Ch07.undefinedMeanEricksonLevyTrichotomyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:46:27.072102+00:00
-- url     : https://prove2.me/theorems/e06a0ea7-4e77-437d-a788-520fc0272096
-- title:
--   Erickson trichotomy for a Lévy process with undefined mean
-- statement:
--   When both mean parts of a real Lévy increment are infinite, the corrected positive-jump and negative-jump ratio integrals determine the drift or oscillation, using large jumps only.
-- source:
--   Sato, Basic results on Lévy processes (2001), Theorem 5.8, https://ksato.jp/pdf/th5-8.pdf; Kyprianou (2006), Theorem 7.2.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

theorem undefinedMeanEricksonLevyTrichotomyV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUndefined : HasUndefinedLevyMean P X) :
    (negativeDriftTailTestV2 Pi < ⊤ → DriftsToNegInfinity P X) ∧
    (positiveDriftTailTestV2 Pi < ⊤ → DriftsToPosInfinity P X) ∧
    (negativeDriftTailTestV2 Pi = ⊤ → positiveDriftTailTestV2 Pi = ⊤ →
      OscillatesAtInfinity P X) := by
  sorry

end Kyprianou.Ch07
