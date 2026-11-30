-- Prove2me | Theorems.hex_ed.hex_48.Thm_Scott1980_Neighborhood_subsystemU_element_computable_iff
-- name    : Scott1980.Neighborhood.subsystemU_element_computable_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:53.457136+00:00
-- url     : https://prove2.me/theorems/ed48c109-90f3-46b4-b161-93727a87a5fd
-- title:
--   Neighborhood: subsystem U element computable iff
-- statement:
--   **Subgoals 6b–6d, combined.** `x` is a computable element of `SubD P` iff the index set of
--   `D'x := toSubsystemSys P x` (relative to `P`'s own enumeration) is the range of a primitive
--   recursive function — Scott's "index set r.e." reduced (Exercise 7.14) to an explicit enumerator.
--   `→` (6b): `Exercise714.repred_exists_primrec_range`, seeded by the witness `P.masterIdx`
--   (`D'x.mem (P.X P.masterIdx) = D'x.mem D.master`, always true). `←` (6c):
--   `Exercise714.repred_range_primrec`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L738-L749
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L738-L749

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}
variable (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.subsystemU_element_computable_iff (x : (SubD P).Element) :
    IsComputableElement (SubDPresentation P) x ↔
      ∃ r : ℕ → ℕ, Nat.Primrec r ∧
        ∀ i, (toSubsystemSys P x).mem (P.X i) ↔ ∃ n, r n = i := by sorry
