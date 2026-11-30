-- Prove2me | Theorems.hex_f0.hex_01.Thm_Kyprianou_Ch06_WorkerC_continuousLadderIncrementRegeneration
-- name    : Kyprianou.Ch06.WorkerC.continuousLadderIncrementRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:35:21.615929+00:00
-- url     : https://prove2.me/theorems/f001ad73-6fbd-5070-a37b-584bcf6288ce
-- title:
--   Joint continuous ladder increment regeneration at inverse local time
-- statement:
--   For a continuous admissible local-time clock with finite inverse levels, the joint time-height ladder increment is independent of every event in the information at the initial inverse time and has its original joint marginal law.
-- source:
--   Kyprianou (2006), Theorem 6.10, regular continuous-clock branch.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousLadderIncrementRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hf : ∀ᵐ w ∂P, ∀ r, inverseLocalTime L r w ≠ ⊤)
    (s t : NNReal) (D : Set Omega)
    (hD : @MeasurableSet Omega (InformationAtStop F (fun w => inverseLocalTime L s w)) D)
    (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
    let ladder : NNReal → Omega → NNReal × NNReal := fun r w =>
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    P {w | w ∈ D ∧ ladder (s+t) w - ladder s w ∈ B} =
      P D * P {w | ladder t w ∈ B} := by
  sorry
