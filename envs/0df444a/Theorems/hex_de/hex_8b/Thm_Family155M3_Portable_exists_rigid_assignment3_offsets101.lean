-- Prove2me | Theorems.hex_de.hex_8b.Thm_Family155M3_Portable_exists_rigid_assignment3_offsets101
-- name    : Family155M3.Portable.exists_rigid_assignment3_offsets101
-- status  : Open
-- author  : @queelius
-- created : 2026-12-05T10:28:47.229148+00:00
-- url     : https://prove2.me/theorems/de8b0c06-e60b-5d50-aac4-da86dfd1f626
-- title:
--   Offsets in $\{-1,0,1\}^3$
-- statement:
--   Allow offset coordinates from $-1$ through $1$. A proof settles the headline positively. A disproof excludes this alphabet and $\{0,1\}^3$.
-- source:
--   https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/PeriodicTiling/ResidueTransversal.lean#L158 (bound at m=3 adapted from the m=64 Lean statement).

import Definitions.hex_24.hex_85.Def_Family155M3_ResidueTransversal

namespace Family155M3.Portable

theorem exists_rigid_assignment3_offsets101 :
    ∃ ω : LiftAssignment 3, (∀ v i, -1 ≤ signed (ω v) i ∧ signed (ω v) i ≤ 1) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧
          representative 3 ω v - representative 3 ω u = d := by
  sorry

end Family155M3.Portable
