-- Prove2me | Theorems.hex_f5.hex_4a.Thm_Kyprianou_Ch06_Bridges_shiftedCanonicalTailIdentityV3
-- name    : Kyprianou.Ch06.Bridges.shiftedCanonicalTailIdentityV3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T18:32:26.120156+00:00
-- url     : https://prove2.me/theorems/f54a6bb6-64b6-56e6-b2cf-0f26dbb553b7
-- title:
--   Kyprianou.Ch06.Bridges.shiftedCanonicalTailIdentityV3
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.shiftedCanonicalTailIdentityV3 from oversized parent candidate 62bc95d2128256129b99e5e155416a8c85c55129c67afbc0e6bebb3b54b2b5d2.
-- source:
--   candidate-decomposition:53637ae3-33ea-5f68-b245-d4e17f9b8749:62bc95d2128256129b99e5e155416a8c85c55129c67afbc0e6bebb3b54b2b5d2

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

namespace Kyprianou.Ch06.Bridges
theorem shiftedCanonicalTailIdentityV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P,
      Tendsto (fun n : Nat => excursionInverseClockV2 L
        (s + 1 / ((n : NNReal) + 1)) w) atTop
        (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) :
    ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
      canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w) =
      (if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal),
        terminalExcursionV2 X L w,
        (preterminalExcursionConfigurationV2 X L w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1} |>.map
            (fun a => (a.1 - s, a.2))) := by sorry
end Kyprianou.Ch06.Bridges
