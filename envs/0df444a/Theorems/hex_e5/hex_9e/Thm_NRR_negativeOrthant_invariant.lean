-- Prove2me | Theorems.hex_e5.hex_9e.Thm_NRR_negativeOrthant_invariant
-- name    : NRR.negativeOrthant_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:28:18.250189+00:00
-- url     : https://prove2.me/theorems/e59e6f2c-26a3-571e-9505-326215b8c9e1
-- title:
--   NRR: negative Orthant invariant
-- statement:
--   The NRR construction uses the negative Orthant invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L38-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L38-L41

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}

theorem NRR.negativeOrthant_invariant (hp : Nat.Prime p) :
    IsPrimeInvariant (hp := hp) (negativeOrthant p) := by sorry
