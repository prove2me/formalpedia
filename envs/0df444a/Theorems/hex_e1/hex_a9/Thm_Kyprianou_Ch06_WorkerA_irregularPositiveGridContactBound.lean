-- Prove2me | Theorems.hex_e1.hex_a9.Thm_Kyprianou_Ch06_WorkerA_irregularPositiveGridContactBound
-- name    : Kyprianou.Ch06.WorkerA.irregularPositiveGridContactBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T01:02:23.702911+00:00
-- url     : https://prove2.me/theorems/e1a98387-0e99-5e7e-a40d-066d78459c12
-- title:
--   Positive irregularity gives a uniform bounded grid-minimum contact probability
-- statement:
--   Positive irregularity gives a uniform bounded grid-minimum contact probability
-- source:
--   Kyprianou (2006), Theorem 6.5, alternative finite-grid proof.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open ProbabilityTheory Topology Set

theorem Kyprianou.Ch06.WorkerA.irregularPositiveGridContactBound
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hirr : ¬ Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0)) :
    ∃ (T : NNReal) (R p : Real), 0 < T ∧ 0 ≤ R ∧ 0 < p ∧
      ∀ (h : NNReal) (i : Nat), (i : NNReal) * h ≤ T →
        p ≤ (P {w | (∀ j : Nat, j ≤ i → X ((i : NNReal)*h) w ≤ X ((j : NNReal)*h) w) ∧
          -R ≤ X ((i : NNReal)*h) w}).toReal := by
  sorry
