-- Prove2me | Theorems.hex_eb.hex_e5.Thm_Romaniv2026ClearRings_schur_idempotent
-- name    : Romaniv2026ClearRings.schur_idempotent
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:37:41.10398+00:00
-- url     : https://prove2.me/theorems/ebe5868f-90df-5490-9fa9-1f1e3c9c2cd9
-- title:
--   Theorem 3.1 (reverse direction): the idempotent G
-- statement:
--   For an idempotent E and any w, G = (1 + E w)(1 - E) is idempotent; G is nonzero when E is not 1 and G is not 1 when E is nonzero.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 3, proof of Theorem thm:bezout-no-J

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem schur_idempotent {R : Type} [Ring R] {E : R} (hE : IsIdempotentElem E) (w : R) :
    IsIdempotentElem ((1 + E * w) * (1 - E)) ∧
      (E ≠ 1 → (1 + E * w) * (1 - E) ≠ 0) ∧ (E ≠ 0 → (1 + E * w) * (1 - E) ≠ 1) := by sorry

end Romaniv2026ClearRings
