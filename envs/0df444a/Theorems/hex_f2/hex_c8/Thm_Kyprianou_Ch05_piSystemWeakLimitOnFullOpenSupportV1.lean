-- Prove2me | Theorems.hex_f2.hex_c8.Thm_Kyprianou_Ch05_piSystemWeakLimitOnFullOpenSupportV1
-- name    : Kyprianou.Ch05.piSystemWeakLimitOnFullOpenSupportV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:35:28.820588+00:00
-- url     : https://prove2.me/theorems/f2c85715-6357-5b23-b769-a01159359926
-- title:
--   A local pi-system on full open support determines weak convergence
-- statement:
--   A local pi-system on full open support determines weak convergence
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.piSystemWeakLimitOnFullOpenSupportV1 {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    (l : Filter I) [l.IsCountablyGenerated] (M : I → ProbabilityMeasure X)
    (R : ProbabilityMeasure X) (D : Set X) (hD : IsOpen D)
    (hfull : (R : Measure X) Dᶜ = 0) (S : Set (Set X))
    (hS : IsPiSystem S) (hmeas : ∀ s ∈ S, MeasurableSet s)
    (hsmall : ∀ (G : Set X), IsOpen G → ∀ x ∈ G ∩ D,
      ∃ s ∈ S, s ∈ nhds x ∧ s ⊆ G ∩ D)
    (hlim : ∀ s ∈ S, Tendsto (fun i => M i s) l (nhds (R s))) :
    Tendsto M l (nhds R) := by sorry
