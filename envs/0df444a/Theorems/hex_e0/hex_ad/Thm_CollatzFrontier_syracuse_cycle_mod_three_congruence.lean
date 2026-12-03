-- Prove2me | Theorems.hex_e0.hex_ad.Thm_CollatzFrontier_syracuse_cycle_mod_three_congruence
-- name    : CollatzFrontier.syracuse_cycle_mod_three_congruence
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:33:03.386318+00:00
-- url     : https://prove2.me/theorems/e0ad581b-ef5f-5d12-b36d-c6d6a6f4b861
-- title:
--   A Syracuse cycle product is 1 mod 3 and contains no multiple of 3
-- statement:
--   For a Syracuse cycle of period p, the exact product identity gives 2^K ∏x_i ≡ 1 (mod 3), since every factor 3x_i+1 is 1 mod 3. Hence no cycle element can be divisible by 3: any such element would make the product 0 mod 3.
-- source:
--   Corollary of the exact Syracuse cycle product identity.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- Over one period of a Syracuse cycle, `2^K · ∏ x_i ≡ 1 (mod 3)`, where `K = Σ v₂(3x_i+1)`. Consequently no state in the cycle is divisible by 3. Derived from the exact product identity; no enumeration. -/
theorem syracuse_cycle_mod_three_congruence (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
      (∏ i ∈ Finset.range p, syracuseStep^[i] m)) % 3 = 1 ∧
    ∀ i ∈ Finset.range p, syracuseStep^[i] m % 3 ≠ 0 := by sorry
end CollatzFrontier
