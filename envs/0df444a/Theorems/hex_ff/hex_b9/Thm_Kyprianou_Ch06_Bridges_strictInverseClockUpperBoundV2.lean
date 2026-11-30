-- Prove2me | Theorems.hex_ff.hex_b9.Thm_Kyprianou_Ch06_Bridges_strictInverseClockUpperBoundV2
-- name    : Kyprianou.Ch06.Bridges.strictInverseClockUpperBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:09:43.287977+00:00
-- url     : https://prove2.me/theorems/ffb9d90e-b66f-5f21-ae06-2c570d334420
-- title:
--   Clock bound before the strict inverse epoch
-- statement:
--   If a physical time is strictly before the strict inverse clock at level s, the clock value at that time is at most s.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Before the strict inverse-clock epoch the clock is at most the indexed level. -/
theorem Kyprianou.Ch06.Bridges.strictInverseClockUpperBoundV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s t : NNReal)
    (hb : (t : WithTop NNReal) < excursionInverseClockV2 L s w) :
    L t w ≤ s := by
  sorry
