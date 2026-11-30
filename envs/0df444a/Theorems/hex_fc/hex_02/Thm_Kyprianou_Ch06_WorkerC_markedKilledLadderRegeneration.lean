-- Prove2me | Theorems.hex_fc.hex_02.Thm_Kyprianou_Ch06_WorkerC_markedKilledLadderRegeneration
-- name    : Kyprianou.Ch06.WorkerC.markedKilledLadderRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:18:02.04987+00:00
-- url     : https://prove2.me/theorems/fc02780d-c438-569e-82cf-722dd086f14e
-- title:
--   Actual marked ladder regeneration via chronological contacts
-- statement:
--   For an independently marked maximum clock, the inverse clock and ladder height admit almost surely equal regenerative adapted versions, with the killed regeneration law.
-- source:
--   Kyprianou Chapter 6, Theorem 6.10 marked maximum clock

import Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
import Theorems.hex_4f.hex_ca.Thm_Kyprianou_Ch06_WorkerC_exponentialMarkedRenewalCount
import Theorems.hex_4a.hex_3c.Thm_Kyprianou_Ch06_WorkerC_scaledRenewalCountPastFactor
import Theorems.hex_35.hex_d5.Thm_Kyprianou_Ch06_WorkerC_markedContactPrefixRegeneration
import Theorems.hex_44.hex_22.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegenerationFiltration
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.markedKilledLadderRegeneration {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let A (r : NNReal) (w : Omega) :=
      ((inverseLocalTime L r w).untopD 0,
       (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    let S (r : NNReal) := {w | inverseLocalTime L r w ≠ ⊤}
    ∃ (G : NNReal → MeasurableSpace Omega) (Z : NNReal → Omega → NNReal × NNReal)
      (R : NNReal → Set Omega),
      Monotone G ∧ (∀ r, G r ≤ m) ∧
      (∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r)) ∧
      (∀ r, MeasurableSet[G r] (R r)) ∧
      (∀ r, Z r =ᵐ[P] A r) ∧ (∀ r, R r =ᵐ[P] S r) ∧
      (∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
          P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
            P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by
  sorry
