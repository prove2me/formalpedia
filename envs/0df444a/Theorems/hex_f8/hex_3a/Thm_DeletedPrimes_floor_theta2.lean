-- Prove2me | Theorems.hex_f8.hex_3a.Thm_DeletedPrimes_floor_theta2
-- name    : DeletedPrimes.floor_theta2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T21:47:45.02613+00:00
-- url     : https://prove2.me/theorems/f83afadb-7ee8-4a8a-9b48-c3b85e3f3b74
-- title:
--   Deleted Primes: floor theta2
-- statement:
--   **Theorem 6(3)**, mean square: `θ₂(S) ≥ (α/2) min(1/2, 1−α)`.
--
--   Source: https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/CompositeFloor.lean#L363-L365
-- source:
--   https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/CompositeFloor.lean#L363-L365

import Definitions.hex_4e.hex_97.Def_DeletedPrimes_Legendre
import Definitions.hex_e6.hex_5d.Def_DeletedPrimes_Exponents
import Definitions.hex_7a.hex_a0.Def_DeletedPrimes_GoodScales
import Definitions.hex_91.hex_47.Def_DeletedPrimes_CompositeFloor
set_option autoImplicit false
open Real Filter Topology
open DeletedPrimes
noncomputable section

theorem DeletedPrimes.floor_theta2 {S : Set ℕ} (hα0 : 0 < dim S) (hα1 : dim S < 1)
    (F : Frame S) (Q : Quantization S) : dim S / 2 * min (1 / 2) (1 - dim S) ≤ theta2 S := by sorry
