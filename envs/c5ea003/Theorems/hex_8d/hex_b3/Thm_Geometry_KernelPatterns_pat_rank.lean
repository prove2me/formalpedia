-- Prove2me | Theorems.hex_8d.hex_b3.Thm_Geometry_KernelPatterns_pat_rank
-- name    : Geometry.KernelPatterns.pat_rank
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:20:47.718367+00:00
-- url     : https://prove2.me/theorems/8db31e56-dc1f-4859-adad-20b49449e238
-- title:
--   The ordered pattern refines the kernel pattern.
-- statement:
--   The ordered pattern refines the kernel pattern.
--
--   ```lean
--   theorem Geometry.KernelPatterns.pat_rank(v : Fin n → X) : pat (rank v) = pat v := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/KernelPatterns/Faces.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/KernelPatterns/Faces.lean#L119

-- Thm stub generated from Geometry/KernelPatterns/Faces.lean
import Mathlib
import Definitions.hex_7b.hex_55.Def_Geometry_KernelPatterns_Chambers
import Definitions.hex_e4.hex_9c.Def_Geometry_KernelPatterns_Core
import Definitions.hex_49.hex_09.Def_Geometry_KernelPatterns_Faces

/-!
# Cycle 2: ordered patterns and the faces of the braid arrangement

A kernel pattern remembers which coordinates of a tuple agree; an *ordered*
pattern also remembers how the resulting blocks are ordered.  Geometrically,
kernel patterns index the flats of the braid arrangement while ordered patterns
index its **faces** (relatively open cones): the face containing `v` is cut out
by the full system of comparisons `v i ≤ v j`.

* `rank v i` — the number of blocks of `v` whose value is `< v i`; this is the
  canonical form of an ordered pattern.
* `rank_lt_iff`, `rank_eq_iff` — `rank` records the weak order faithfully.
* `rank_congr`, `rank_comp_strictMono` — ordered patterns are invariant under
  strictly monotone reparametrisation of the values, i.e. they are the
  invariants of the action of the order-automorphisms of the value line.
* `face_eq_iff` — two tuples span the same face iff they have the same ordered
  pattern; `face_convex`; a chamber is the face of an injective tuple
  (`face_eq_chamber`).
* `card_ordPatterns_le_four` — the face counts `1, 1, 3, 13, 75`, the
  ordered Bell (Fubini) numbers OEIS A000670.
-/

open Geometry.KernelPatterns

open Finset

variable {n : ℕ} {X : Type*} [LinearOrder X]

/-! ### The ordered pattern (rank function) -/








@[simp]

theorem Geometry.KernelPatterns.pat_rank(v : Fin n → X) : pat (rank v) = pat v := by sorry
