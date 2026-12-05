-- Prove2me | Theorems.hex_e0.hex_a8.Thm_Kyprianou_Ch08_StorageV2_storage_minimal_exists_v1
-- name    : Kyprianou.Ch08.StorageV2.storage_minimal_exists_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:21:18.768063+00:00
-- url     : https://prove2.me/theorems/e0a8264c-638f-5679-81fb-61878bcff6d5
-- title:
--   Existence of the two-sided minimally regulated capped store
-- statement:
--   For the original spectrally negative driver, construct one minimally regulated capped store from the input equal to minus the driver, at every strictly interior initial level. The workload and its two regulators have measurable time coordinates, càdlàg paths on a common good event, and the Stieltjes regulators are supported by their post-state boundaries. Uniqueness is already a separate proved theorem.
-- source:
--   Kyprianou (2006), Exercise 8.11(iii); Kruk, Lehoczky, Ramanan and Shreve (2007), Theorem 1.4.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
set_option autoImplicit false
open MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StorageV2
open scoped NNReal

theorem Kyprianou.Ch08.StorageV2.storage_minimal_exists_v1 :
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x c : ℝ), 0 < x → x < c →
    Nonempty (MinimalCappedStorage P (fun t w => -D.X t w) x c) := by sorry
